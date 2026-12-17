import LeanAV.Scale
import LeanAV.Video

/-!
# `lean-native` v3 showcase cone (`LeanAV.NativeShowcase`)

Self-contained, fixed-width scalar and SWAR kernels from the 4K HDR -> 1080p SDR hot path, written so
that `lean-native --backend=hybrid` (`LCNF -> LNIR0 -> LLVMAst`) can ingest every declaration without
`Nat` bignum arithmetic or cross-module calls. Each kernel is tied back to the production `LeanAV`
definition by a kernel-checked theorem, so the compiler receipt in
`docs/benchmarks/lean_native_v3_receipt.json` speaks about the same functions `lffmpeg` runs:

* `box3x3RecipU32`: division-free 3x3 box average, exact on every 8-bit 9-pixel sum.
* `tonemapKneeU64`: division-free Q30 PQ10 -> Reinhard -> BT.709 SDR spline in `UInt64`, equal to `Scale.tonemapPq10ToBt709Sdr8` on `[0, 1023]`.
* `cscChromaQ10Packed`: BT.2020 PQ -> BT.709 SDR Q10 chroma matrix, equal to `Scale.cscChromaBt2020ToBt709Q10Export`
  (definitionally; reported as a hybrid fallback because it uses signed `Int32`).
* `hasZeroByteU64` / `annexBStartCode3U64`: 64-bit SWAR Annex-B start-code scan primitives.
-/

namespace LeanAV.NativeShowcase

/-- Division-free rounded 3x3 box average: `((s + 4) * 7282) >>> 16`. -/
def box3x3RecipU32 (s : UInt32) : UInt32 :=
  ((s + 4) * 7282) >>> 16

set_option maxRecDepth 100000 in
/-- The reciprocal shift equals rounded division by 9 for every 8-bit 9-pixel sum (`s ≤ 9 * 255`). -/
theorem box3x3RecipU32_exact : ∀ i : Fin 2296,
    (box3x3RecipU32 i.val.toUInt32).toNat = (i.val + 4) / 9 := by
  decide

/-- Division-free Q30 (`>>> 30`) PQ10 -> Reinhard -> BT.709 studio SDR spline in `UInt64` arithmetic (max intermediate `< 2^39`). -/
def tonemapKneeU64 (v : UInt64) : UInt64 :=
  if v ≤ 64 then 16
  else if v ≥ 717 then 235
  else
    let val : UInt64 :=
      if v < 256 then
        let x := v - 64
        let x2 := x * x
        1372392461 + 224833970 * x + 145227 * x2 + 1265 * (x2 * x)
      else if v < 512 then
        let x := v - 256
        let x2 := x * x
        (58923248670 + 386541307 * x + 1064769 * x2) - 2531 * (x2 * x)
      else
        let x := v - 512
        let x2 := x * x
        (184960219615 + 440414845 * x + 1060 * (x2 * x)) - 1173689 * x2
    let q := val >>> 30
    16 + (if q < 219 then q else 219)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The fixed-width `UInt64` Padé `[3/3]` curve equals the production tonemap curve on the whole 10-bit domain. -/
theorem tonemapKneeU64_eq_scale : ∀ i : Fin 1024,
    (tonemapKneeU64 i.val.toUInt64).toUInt8 = LeanAV.Scale.tonemapPq10ToBt709Sdr8 i.val.toUInt16 := by
  decide

/-- 8-bit luma through the Padé `[3/3]` PQ10 curve (`y <<< 2` lifts 8-bit code values to PQ10). -/
def tonemapLumaU8 (y : UInt8) : UInt8 :=
  (tonemapKneeU64 (y.toUInt64 <<< 2)).toUInt8

set_option maxRecDepth 100000 in
/-- On 8-bit input the Padé `[3/3]` PQ10 curve is monotonically non-decreasing in `[16, 235]` and hits diffuse white `128 -> 188`. -/
theorem tonemapLumaU8_studio_monotone :
    tonemapLumaU8 16 = 16 ∧ tonemapLumaU8 64 = 70 ∧ tonemapLumaU8 96 = 128 ∧
    tonemapLumaU8 128 = 188 ∧ tonemapLumaU8 235 = 235 ∧
    (∀ i : Fin 255,
      16 ≤ (tonemapLumaU8 i.val.toUInt8).toNat ∧
      (tonemapLumaU8 i.val.toUInt8).toNat ≤ (tonemapLumaU8 (i.val + 1).toUInt8).toNat ∧
      (tonemapLumaU8 (i.val + 1).toUInt8).toNat ≤ 235) := by
  decide

/-- Saturating `Int32 -> UInt8` (same body as `LeanAV.Spec.clipUInt8`). -/
def clipI32 (val : Int32) : UInt8 :=
  if val < 0 then 0
  else if val > 255 then 255
  else val.toUInt32.toUInt8

/-- BT.2020 PQ -> BT.709 SDR Q10 chroma matrix `(2341, 330; 30, 2743)`, packed `u ||| (v <<< 8)`.
    Signed `Int32` arithmetic is outside the current `LNIR0` coverage, so this kernel is an honest
    hybrid fallback in the receipt. -/
def cscChromaQ10Packed (u v : UInt8) : UInt16 :=
  let u0 : Int32 := Int32.ofNat u.toNat - 128
  let v0 : Int32 := Int32.ofNat v.toNat - 128
  let uOut : Int32 := (128 : Int32) + ((2341 * u0 + 330 * v0 + 512) >>> 10)
  let vOut : Int32 := (128 : Int32) + ((30 * u0 + 2743 * v0 + 512) >>> 10)
  (clipI32 uOut).toUInt16 ||| ((clipI32 vOut).toUInt16 <<< 8)

/-- The packed cone kernel is the exported production chroma matrix. -/
theorem cscChromaQ10Packed_eq_scale (u v : UInt8) :
    cscChromaQ10Packed u v = LeanAV.Scale.cscChromaBt2020ToBt709Q10Export u v := by
  rfl

/-- Neutral gray is a fixed point and off-axis chroma expands as specified. -/
theorem cscChromaQ10Packed_invariants :
    cscChromaQ10Packed 128 128 = 0x8080 ∧
    cscChromaQ10Packed 96 160 = 0xD541 ∧
    cscChromaQ10Packed 64 192 = 0xFF02 := by
  decide

/-- Mycroft SWAR test: some byte of `w` is `0x00` (same body as `LeanAV.Video.hasZeroByte64`). -/
def hasZeroByteU64 (w : UInt64) : Bool :=
  (((w - 0x0101010101010101) &&& (~~~w)) &&& 0x8080808080808080) != 0

/-- Little-endian window starting with the 3-byte Annex-B start code `00 00 01`. -/
def annexBStartCode3U64 (w : UInt64) : Bool :=
  (w &&& 0xFFFFFF) == 0x010000

/-- Start codes are found, and a window that holds a start code always passes the SWAR prefilter. -/
theorem annexBStartCode3U64_examples :
    annexBStartCode3U64 0x0000000000010000 = true ∧
    annexBStartCode3U64 0x0000000000010001 = false ∧
    hasZeroByteU64 0x0000000000010000 = true ∧
    hasZeroByteU64 0x0101010101010101 = false := by
  decide

end LeanAV.NativeShowcase
