# lean-ffmpeg (`LeanAV`)

`lffmpeg` is a Lean 4 `v4.36.0` command-line tool with an `ffmpeg`-compatible interface. It builds and runs as a standalone binary: codec, container, and filter work that it accepts is done in-process. It does not bundle `ffmpeg` and it does not spawn one.

## Native, in-process

- H.264 High 8-bit 4:2:0 with AAC-LC or Opus in MP4/MOV/MPEG-TS (Baseline/Main/High, CAVLC and CABAC, I/P/B, 8x8 transform, frame crop, explicit and implicit weighted prediction, Q8 bilinear scale, mono/stereo AAC-LC)
- HEVC Main 8-bit 4:2:0 (`-i` / `-c:v hevc` and `hevc-probe`; Annex-B, `hvcC`, MP4/MOV, and MPEG-TS)
- AV1 Main 8-bit 4:2:0 (`-i` / `-c:v av1` and `av1-probe`; OBU, IVF, and MP4/MOV)
- Apple ProRes 422 (`-i` / `-c:v prores` in MP4/MOV)
- Opus audio (`-i` / `-c:a opus` in Ogg/Opus and MP4/MOV)
- MPEG-TS (`-i` / `-f mpegts` PAT/PMT/PES mux and demux) and Ogg (`-i` / `-f ogg` mux and demux)
- FFV1 version 3
- PNG (Zlib/DEFLATE)
- FLAC
- Stream copy for MP4, MOV, MKV, WebM, WAV, FLAC, and IVF
- lavfi sources and filters: `color`, `testsrc`, `nullsrc`, `overlay`, `split`, `hstack`, `vstack`, `sine`, `anullsrc`, `amix`, `amerge`, `asplit`, and `md5` / `framemd5`
- Scale and the `colorspace=bt709` / tonemap path

## Fail-closed

Unsupported input is rejected. It is not silently delegated to another binary. That includes codecs outside the native set (`aac_fixed`, VP9, VVC, and the rest), H.264 / HEVC / AV1 10-bit, 4:4:4, 4:2:2, High-10, RExt, and professional profiles, GPU acceleration (`-hwaccel`, CUDA, VAAPI, VideoToolbox), network and unsafe protocols, and `-filter_complex` graphs the lavfi typechecker rejects. The process exits non-zero, prints a structured diagnostic, and writes no output file.

## What the proofs cover

The Lean kernel check reports `0 sorryAx`; the only axioms are `{propext, Quot.sound, Classical.choice}`. `turbo-lean audit-spec` marks every audited specification `non_vacuous_and_tight` (no vacuous, trivial, or shadowed specs). `SymbolicTV` checks the 46 LNIR kernels for undefined behavior, domain, poison, return, and memory. Differential tests compare byte-exact or bounded-LSB output against a reference `ffmpeg` oracle that is not part of the binary. Counts, per-module tables, and the FATE record are in [`docs/VERIFICATION_APPENDIX.md`](docs/VERIFICATION_APPENDIX.md).

## TCB

The trusted computing base is the Lean 4 runtime, the `lean-sys` POSIX shim, `c/leanav_simd_kernels.c` (FFI and OS glue only; it no longer spawns a child), the 14 unproved LLVM outer shells, and the LLVM 18 backend. There is no `ffmpeg` in the TCB.

## Benchmarks

Published timings are historical and are not a speed claim for this commit. On a Ryzen 9 9950X the archived campaign measured 443.78 ms vs 486.39 ms FFmpeg for 1080p to 540p (1.10×) and 500.16 ms vs 946.64 ms for 540p plus tonemap plus BT.709 (1.89×); other rows in that table were slower. The accepted paired baseline `ae6ed0b` (1080p120 YUV420p to 960×540 lossless H.264) was 10.5057 s vs 10.2235 s FFmpeg 6.1.1, 2.86% slower, with `timing_valid: true`. A later noisy run was rejected because CV exceeded 3%. Methodology and the full table are in [`docs/BENCHMARK_EVIDENCE.md`](docs/BENCHMARK_EVIDENCE.md), [`docs/BOUNDED_BASELINE_20261028.md`](docs/BOUNDED_BASELINE_20261028.md), and [`docs/benchmark-campaign-excerpt.json`](docs/benchmark-campaign-excerpt.json).

## Build

Requires Lean `v4.36.0`, a sibling checkout of [`lean-sys`](https://github.com/Th0rgal/lean-sys) at `077775ba387f1eeb2976cb8763b4633b8d5ce313`, and `clang`. A system `ffmpeg` is used only as an external oracle for `tests/differential`.

```bash
# Optional: pre-warm local CAS from rolling release cache if available
turbo-lean cache pull || true

export LEAN_PATH='.lake/build/lib/lean:../lean-sys/.lake/build/lib/lean'
python3 scripts/build_turbo.py
./scripts/regen_lnir_c_kernels.sh --check-ir
./.lake/build/bin/lffmpeg self-test
./.lake/build/bin/lffmpeg verify-ffi
./.lake/build/bin/lffmpeg verify-kernels
lean scripts/check_axioms.lean
```

## The Verity Lean Stack

`lean-ffmpeg` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)** — an open-source Lean 4 toolchain, runtime, compiler, and verified application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed incremental Lean 4 build DAG engine, rolling GitHub Release CAS sync (`turbo-lean cache pull` / `push`), shared-RAM CoW Zygote MCP workers, sandboxed `pr-verify` / `ci-verify` with `[verify] protected_paths`, and `audit-spec --proved-runs` / `spec-card` / CPU `fast-check` |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | Standalone formally verified optimizing compiler backend (`Lean.Compiler.LCNF` → `LNIR0` → `LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, offline `lean-native optimize` with `@[csimp]` certs, plus opt-in Metal/CUDA/TPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & wire runtime (crash-atomic WAL/CAS/LSM storage, `ShmRing` IPC, zero-copy JSON/JSON-RPC 2.0, HTTP/1.1 Keep-Alive, Landlock sandboxing, and unboxed C-ABI safety gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType) with `233/233` kernel-checked layout, damage, focus, glyph-atlas, and Shared Verified Widget Kit specifications |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform (`OrbCore`, `OrbNode`, `OrbLocald`) backed by a formal Lean 4 decision kernel (`Orb/Kernel.lean`), native desktop shell, and Jetpack Compose Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential validation |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) *(this repo)* | Standalone in-process Lean 4 multimedia engine (`lffmpeg` / `LeanAV`) with formally verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X-series camera bridge built on `lean-sys`, `lean-ui` desktop shells, and Jetpack Compose Android clients |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald`, and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor for `leanVM-b` (`LSC-1` and Tiny Tapeout SKY130 `LSC-1µ`) |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are mechanically triaged into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (30-second Spec Brief + `CODEOWNERS` review):

```bash
turbo-lean cache pull && turbo-lean pr-verify
```

See [**`CONTRIBUTING.md`**](CONTRIBUTING.md) for the PR lanes & rules, and [**`ROADMAP.md`**](ROADMAP.md) for active tracks to avoid overlapping and self-contained targets ready to grab.

