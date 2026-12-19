<p align="center">
  <img src="logo.svg" width="140" alt="lean-ffmpeg" />
</p>

<h1 align="center">lean-ffmpeg</h1>

<p align="center">
  <strong>Experimental multimedia engine in Lean 4 that tests whether formal verification can buy native performance.</strong>
</p>

<p align="center">
  Built with <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <a href="https://github.com/Th0rgal/turbo-lean">turbo-lean</a> ·
  <a href="https://github.com/Th0rgal/lean-native">lean-native</a> ·
  <a href="https://github.com/lfglabs-dev/lean-sys">lean-sys</a> ·
  <a href="https://github.com/Th0rgal/lean-ui">lean-ui</a>
</p>

Most formal verification projects spend runtime budget to buy security. `lean-ffmpeg` (`lffmpeg`) explores the opposite direction: using proofs in **Lean 4** to remove defensive runtime work (float promotion, hardware division, intermediate frame passes, and heap copies) that unverified code keeps in case values overflow or drift.

`lffmpeg` is a standalone binary with an `ffmpeg`-compatible CLI. Every supported container, codec, and filter runs in-process: no child process, no `libav*` linkage, no bundled `ffmpeg`. Anything outside its scope fails closed with a structured diagnostic and writes no output file.

---

## 1. Why proofs help performance: 4K HDR to 1080p SDR

To downscale 4K BT.2020 HDR to 1080p BT.709 SDR, stock `ffmpeg` (`scale + zscale + tonemap=reinhard + zscale`) promotes `1.5 B/pixel` YUV420p into **`12 B/pixel` planar 32-bit float RGB (`gbrpf32le`)** across several full-frame passes, so chained transforms cannot overflow or lose precision.

`lean-ffmpeg` proves the overflow bounds, division-free reciprocal shifts, and color-matrix fixed points once, in the Lean kernel, then runs the whole chain in fixed-point integers at **`1.5 B/pixel`**: one LNIR scale pass, then one in-place filter pass on the freshly scaled buffer (`lean_is_exclusive`, Perceus reuse).

```lean
-- Division-free 3x3 downscale: reciprocal multiply-shift equals rounded division for every 8-bit 3x3 sum
theorem box3x3_recip_mul_exact_for_all_u8_sums (s : Nat) (h : s ≤ 2295) :
    ((s + 4) * 7282) / 65536 = (s + 4) / 9 := by omega

-- Division-free Q30 PQ10 -> Reinhard -> BT.709 spline: monotone in studio range [16, 235] across [0, 1023]
theorem tonemapPq10ToBt709Sdr8_studio_monotone : ∀ i : Fin 1023,
    16 ≤ (tonemapPq10ToBt709Sdr8 i.val.toUInt16).toNat ∧
    (tonemapPq10ToBt709Sdr8 i.val.toUInt16).toNat ≤ (tonemapPq10ToBt709Sdr8 (i.val + 1).toUInt16).toNat ∧
    (tonemapPq10ToBt709Sdr8 (i.val + 1).toUInt16).toNat ≤ 235 := by decide

-- Q10 BT.2020 PQ -> BT.709 SDR chroma matrix: neutral gray is an exact fixed point (plus off-axis expansion)
theorem cscBt2020ToBt709_and_tonemap_invariants :
    cscChromaBt2020ToBt709Q10 128 128 = (128, 128) ∧ cscChromaBt2020ToBt709Q10 96 160 = (65, 213) ∧ ...
```

### Paired benchmark (`3840x2160 -> 1920x1080`, 30 frames, `.y4m`, single-threaded)

`N = 11` interleaved A/B pairs after warmups, files in `/tmp`, whole-process wall time (read 373 MB, filter, write 93 MB). Both `lffmpeg` (Lean `v4.36.0`, `PATH=/nonexistent`) and official static `ffmpeg 7.0.2` run single-threaded (`-threads 1 -filter_threads 1 -filter_complex_threads 1`; default multi-threaded `ffmpeg` receipts are also checked in under [`docs/benchmarks/`](docs/benchmarks/)):

- **Zen 5 VM ([1T receipt](docs/benchmarks/flagship_leanci_1t_receipt.json), [8T default receipt](docs/benchmarks/flagship_leanci_receipt.json)):** AMD Ryzen 9 9950X (Zen 5, 8 vCPU KVM slice, `AVX2` + `AVX-512` `f/bw/vl`), 31.3 GiB RAM, Ubuntu 26.04 LTS (`Linux 7.0.0-38-generic x86_64`).
- **Bare-metal Xeon host ([1T receipt](docs/benchmarks/local_xeon_1t_receipt.json), [8T default receipt](docs/benchmarks/local_xeon_receipt.json)):** Intel Xeon E3-1270 v6 @ 3.80 GHz (4C/8T, `AVX2` + `FMA`), 31.0 GiB RAM, Ubuntu 26.04.1 (`Linux 7.0.0-42-generic x86_64`).

| Host | Workload (1T vs. 1T) | `lffmpeg` median (min, CV) | `ffmpeg` median (min, CV) | Speedup (median / min) |
| :--- | :--- | ---: | ---: | ---: |
| **Zen 5 VM** (`Ryzen 9 9950X`, 8 vCPU, 31.3 GiB) | `scale=1920:1080,tonemap=reinhard,colorspace=bt709` vs. `scale + zscale + gbrpf32le + tonemap=reinhard + zscale` | **157.36 ms** (151.33 ms, 33.7%), **190.6 FPS** | 589.35 ms (569.56 ms, 2.2%), 50.9 FPS | **3.75x** / **3.76x** |
| **Zen 5 VM** (`Ryzen 9 9950X`, 8 vCPU, 31.3 GiB) | `scale=1920:1080` (2x2 box vs. `ffmpeg` default bicubic) | **87.18 ms** (78.88 ms, 4.9%), **344.1 FPS** | 172.34 ms (158.12 ms, 7.6%), 174.1 FPS | **1.98x** / **2.00x** |
| **Zen 5 VM** (`Ryzen 9 9950X`, 8 vCPU, 31.3 GiB) | `scale=1920:1080` vs. `ffmpeg scale=1920:1080:flags=area` (bit-exact `PSNR = inf`) | **87.01 ms** (83.54 ms, 12.3%), **344.8 FPS** | 127.86 ms (121.50 ms, 3.2%), 234.6 FPS | **1.47x** / **1.45x** |
| **Bare-metal** (`Xeon E3-1270 v6`, 4C/8T, 31.0 GiB) | `scale=1920:1080,tonemap=reinhard,colorspace=bt709` vs. `scale + zscale + gbrpf32le + tonemap=reinhard + zscale` | **301.07 ms** (297.27 ms, 1.9%), **99.6 FPS** | 1059.31 ms (1032.56 ms, 3.8%), 28.3 FPS | **3.52x** / **3.47x** |
| **Bare-metal** (`Xeon E3-1270 v6`, 4C/8T, 31.0 GiB) | `scale=1920:1080` (2x2 box vs. `ffmpeg` default bicubic) | **169.02 ms** (162.72 ms, 3.1%), **177.5 FPS** | 217.56 ms (188.29 ms, 10.8%), 137.9 FPS | **1.29x** / **1.16x** |

Even against multi-threaded `ffmpeg 7.0.2` (`--ffmpeg-threads 0`, 8 worker threads), single-threaded `lffmpeg` finishes the 4K HDR -> 1080p SDR pass **1.93x** faster on Zen 5 (`153.49 ms` / `195.5 FPS` vs. `296.60 ms` / `101.1 FPS`) and **2.08x** faster on Xeon (`303.73 ms` / `98.8 FPS` vs. `630.40 ms` / `47.6 FPS`). On luma (`U = V = 128`), `tonemapPq10ToBt709Sdr8` matches `ffmpeg`'s 32-bit float `zscale + tonemap=reinhard` curve bit-for-bit on `1,001 / 1,024` 10-bit PQ code values (`mean error = 0.022` bytes, max `1` byte; `~30 dB` Y and `~38-39 dB` U/V PSNR on real 4K HDR10 Blu-ray footage, differing mainly where `lffmpeg` tonemaps `Y'` directly while `zscale` tonemaps RGB channels after gamut projection). Reproduce with `python3 scripts/bench_vs_ffmpeg.py --runs 11 --ffmpeg-threads 1 --ffmpeg-bin /path/to/ffmpeg`; full sample arrays, methodology, and limits are in [`docs/BENCHMARK_EVIDENCE.md`](docs/BENCHMARK_EVIDENCE.md).

---

## 2. How it works

```mermaid
flowchart LR
  CLI["1. CLI and PlanIR gates"]:::verified --> PIPE["2. Pure Lean 4 demux, codecs, lavfi DAG"]:::verified
  PIPE --> LNIR["3. LNIR pixel kernels (lean-native)"]:::verified
  LNIR --> SHELL["4. Strided SIMD shells and C-ABI glue"]:::trusted

  classDef verified fill:#DCFCE7,stroke:#15803D,stroke-width:2px,color:#14532D
  classDef trusted fill:#F1F5F9,stroke:#64748B,stroke-width:1.5px,color:#1E293B
```

1. **Fail-closed admission and `PlanIR`:** parses `ffmpeg` flags, validates container bounds and filtergraph types (`LavfiGraph`), and rejects out-of-scope codecs, bit depths, or protocols before touching an output path.
2. **In-process codecs, containers, and filters:**
   - **Video and images:** H.264 (8-bit 4:2:0 Baseline/Main/High, CAVLC and CABAC, I/P/B), HEVC Main 8-bit 4:2:0, AV1 Main 8-bit 4:2:0, Apple ProRes 422, FFV1 v3, PNG.
   - **Audio:** AAC-LC, Opus (CELT silence packets), FLAC, PCM (`u8`/`s16le`/`s24le`/`s32le`).
   - **Containers and filters:** MP4/MOV, MPEG-TS, MKV/WebM (stream copy and FFV1), Ogg, IVF, WAV, FLAC, ADTS, raw I420 and YUV4MPEG2 (`.y4m`), plus a typed `lavfi` DAG (`scale`, `tonemap`, `colorspace=bt709`, `crop`, `pad`, `eq`, `boxblur`, `overlay`, `hstack`, `vstack`, `amix`, `amerge`, `md5`/`framemd5`).
   - `rawvideo`/`.y4m` input with `-vf scale=W:H[,tonemap][,colorspace=bt709]` takes a direct packed-buffer route (no per-frame `VideoFrame` boxing) that is tested byte-identical to the general graph route.
3. **LNIR kernels:** 46 pixel and DSP cores were lowered to LLVM 18 by the pinned October 2026 `lean-native-core`. Current [`lean-native`](https://github.com/Th0rgal/lean-native) v3 compiles the `LeanAV.NativeShowcase` hot cone offline (`--backend=hybrid`: 10 declarations proved and compiled, 4 signed `Int32` fallbacks; [receipt](docs/benchmarks/lean_native_v3_receipt.json)). The shipped binary still compiles its Lean modules with stock `lean -c`.
4. **Trusted computing base:** Lean 4 `v4.37.1` kernel and runtime, the [`lean-sys`](https://github.com/lfglabs-dev/lean-sys) POSIX declarations, `c/leanav_simd_kernels.c` (698 lines of zero-spawn FFI and `pread`/`pwrite` glue), 14 deterministic strided `u8`/`u16le` LLVM outer shells, and `clang`/LLVM. No `ffmpeg` code is in the TCB. Details: [`TRUSTED.md`](TRUSTED.md).

---

## 3. Quickstart

Requires Lean `v4.37.1` (via `elan`), a sibling checkout of [`lean-sys`](https://github.com/lfglabs-dev/lean-sys) at `549c0c6` with the same toolchain, and `clang`:

```bash
# 1. Build standalone lffmpeg (optionally hydrate prebuilt artifacts first)
turbo-lean cache pull || true
export LEAN_PATH='.lake/build/lib/lean:../lean-sys/.lake/build/lib/lean'
python3 scripts/build_turbo.py

# 2. Self-test waves, FFI and LNIR kernel checks, and the axiom audit (23,427 declarations)
./.lake/build/bin/lffmpeg self-test
./.lake/build/bin/lffmpeg verify-ffi
./.lake/build/bin/lffmpeg verify-kernels
lean scripts/check_axioms.lean

# 3. 4K -> 1080p downscale, tonemap, and BT.709 chroma conversion (no subprocesses)
./.lake/build/bin/lffmpeg -y -i input_4k.y4m -vf "scale=1920:1080,tonemap=reinhard,colorspace=bt709" output_1080p.y4m
```

---

## 4. Scope and honest limits

- **Experimental showcase, not a drop-in `ffmpeg` replacement.** Across 39 modules (`87,555` LOC) the Lean kernel checks `23,427` declarations with `0 sorryAx` (axioms `{propext, Quot.sound, Classical.choice}` only), and `turbo-lean audit-spec` reports `818/818` `non_vacuous_and_tight` specifications ([`docs/VERIFICATION_APPENDIX.md`](docs/VERIFICATION_APPENDIX.md)). Proofs cover specific kernels and gates, not end-to-end codec conformance.
- **Where it wins and where it loses.** On a single thread, the fused division-free fixed-point scale and PQ->Reinhard->BT.709 color path runs 3.5x-3.7x faster than `ffmpeg`'s float `zscale` chain (and ~2x faster even when `ffmpeg` uses 8 threads), while 1T plain scaling beats 1T `ffmpeg` on Zen 5 (`1.98x` vs. bicubic, `1.47x` vs. bit-exact `flags=area`). Multi-threaded plain scaling and the pure-Lean entropy and motion stages for H.264, HEVC, AV1, and FLAC remain slower than `libswscale`, `libx264`, `libx265`, and `libdav1d` assembly.
- **Fail-closed boundary.** 10-bit, 4:2:2, and 4:4:4 profiles (including `.y4m` `C420p10`, `C422`, `C444`, and interlaced streams), VP9/VVC, hardware acceleration (`-hwaccel`, CUDA, VAAPI, VideoToolbox), and network protocols exit non-zero by design rather than shelling out to another binary.

---

## The Verity Lean Stack

`lean-ffmpeg` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)**:

| Repository | Role |
| :--- | :--- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed incremental Lean 4 build engine, CAS cache sync, persistent Zygote MCP server, and sandboxed PR/spec gate |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | Formally verified optimizing compiler backend for Lean 4 (`LCNF -> LNIR0 -> LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, `lean-native optimize`) |
| [`lfglabs-dev/lean-sys`](https://github.com/lfglabs-dev/lean-sys) | `0 import Lean` verified systems runtime (WAL/CAS/LSM storage, POSIX I/O, HTTP/1.1, Landlock, C-ABI gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF, HarfBuzz/FreeType) |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 |
| [`Th0rgal/verity-signer`](https://github.com/Th0rgal/verity-signer) | Bare-metal post-quantum Ethereum hardware signer (`leanSPHINCS`) compiled to RISC-V via `lean-native` on open Baochip-1x silicon |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform backed by a formal Lean 4 decision kernel |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Local-first photo library and Fujifilm X-series camera bridge on `lean-sys` and `lean-ui` |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app on `lean-ui` |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain (`LSC-1` and Tiny Tapeout SKY130 `LSC-1u`) |

## Contributing

Pull requests are mechanically triaged with `turbo-lean cache pull && turbo-lean pr-verify` (see [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`ROADMAP.md`](ROADMAP.md)). Historical campaign benchmarks and FATE records are in [`docs/BENCHMARK_EVIDENCE.md`](docs/BENCHMARK_EVIDENCE.md) and [`docs/CAMPAIGN_CLOSURE_DOSSIER.md`](docs/CAMPAIGN_CLOSURE_DOSSIER.md).
