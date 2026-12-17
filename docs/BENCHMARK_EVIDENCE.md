# Benchmark evidence and limits

## Paired CLI benchmark: 4K to 1080p YUV4MPEG2 (2026-12-16)

Reproduce with:

```bash
python3 scripts/bench_vs_ffmpeg.py --runs 11 --frames 30 --ffmpeg-bin /path/to/ffmpeg-7.0.2-static/ffmpeg
```

Receipts:
- [`benchmarks/flagship_leanci_receipt.json`](benchmarks/flagship_leanci_receipt.json): **`lean.ci` `large` VM** (AMD Ryzen 9 9950X3D 16-Core Processor, Zen 5, 8 vCPU KVM slice @ ~4292 MHz, L1d 192 KiB / L1i 128 KiB / L2 4 MiB / L3 96 MiB 3D V-Cache, `sse4_2`, `avx`, `avx2`, `fma`, `avx512f`, `avx512dq`, `avx512bw`, `avx512vl`, `avx512bf16`, `avx512vbmi`, `avx512vbmi2`, `avx512vnni`, `vpopcntdq`; 31.3 GiB RAM, 0 swap; Ubuntu 26.04 LTS, Linux `7.0.0-38-generic` x86_64).
- [`benchmarks/local_xeon_receipt.json`](benchmarks/local_xeon_receipt.json): **Bare-metal Xeon host** (Intel Xeon E3-1270 v6 @ 3.80 GHz, 4 cores / 8 threads, `avx2` + `fma`, no AVX-512; 31.2 GiB RAM; Ubuntu 26.04.1, Linux `7.0.0` x86_64).

**Tools:** official static `ffmpeg 7.0.2` (johnvansickle build, `libzimg`), `lffmpeg` built natively on each host from this branch with Lean `v4.36.0`, run single-threaded with `PATH=/nonexistent`.

**Method:** a deterministic 30-frame 3840x2160 4:2:0 `.y4m` clip (PQ-like luma ramp, specular bands,
checker edges, BT.2020-style chroma gradients, 373 MB) is generated under `/tmp`. Warmup pairs (3 on
`lean.ci`, 2 on Xeon), then 11 measured pairs, interleaved: even pairs run `lffmpeg` first, odd pairs
run `ffmpeg` first. Each output is checked for a `YUV4MPEG2 W1920 H1080` header, exactly 30 frames,
non-trivial luma variance, and an `ffprobe` geometry and frame count match. Wall time covers the whole
process (read 373 MB, filter, write 93 MB). Files are staged in `/tmp`, never `/dev/shm`, because the
`lffmpeg` path guard rejects `/dev/*`.

| Host | Suite | `lffmpeg` median (min, CV) | `ffmpeg` median (min, CV) | `lffmpeg` FPS | `ffmpeg` FPS | Speedup (median / min) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `lean.ci` `large` VM (`Ryzen 9 9950X3D`, 8 vCPU, 31.3 GiB) | `4k_hdr_to_1080p_sdr_y4m` | 95.31 ms (87.69 ms, 18.2%) | 412.39 ms (263.18 ms, 42.6%) | 314.8 | 72.7 | **4.33x** / **3.00x** |
| `lean.ci` `large` VM (`Ryzen 9 9950X3D`, 8 vCPU, 31.3 GiB) | `4k_to_1080p_scale_y4m` | 83.71 ms (77.95 ms, 10.0%) | 89.17 ms (66.81 ms, 109.6%) | 358.4 | 336.4 | **1.06x** / 0.86x |
| Bare-metal Xeon (`Xeon E3-1270 v6`, 4C/8T, 31.2 GiB) | `4k_hdr_to_1080p_sdr_y4m` | 175.80 ms (172.07 ms, 5.6%) | 622.23 ms (588.61 ms, 4.8%) | 170.6 | 48.2 | **3.54x** / **3.42x** |
| Bare-metal Xeon (`Xeon E3-1270 v6`, 4C/8T, 31.2 GiB) | `4k_to_1080p_scale_y4m` | 157.52 ms (156.10 ms, 1.1%) | 140.22 ms (134.81 ms, 17.4%) | 190.5 | 214.0 | 0.89x / 0.86x |

Command lines:

- `lffmpeg -y -i in_4k.y4m -vf scale=1920:1080,tonemap=reinhard,colorspace=bt709 out.y4m`
- `ffmpeg ... -vf scale=1920:1080,setparams=color_primaries=bt2020:color_trc=smpte2084:colorspace=bt2020nc:range=tv,zscale=t=linear:npl=100,format=gbrpf32le,zscale=p=bt709,tonemap=tonemap=reinhard:desat=0,zscale=t=bt709:m=bt709:r=tv,format=yuv420p out.y4m`
  (`setparams` only tags the frames as BT.2020 PQ, because YUV4MPEG2 carries no colorimetry and `zscale`
  refuses untagged input.)
- Scale suite: `-vf scale=1920:1080` on both sides (`ffmpeg` default bicubic, `lffmpeg` 2x2 box).

How to read these numbers:

- **The HDR suite compares different work, not matched image quality.** `lffmpeg` runs the proved
  fixed-point path: a 2x2 box downscale, the PQ10 knee on luma, and the Q10 BT.2020 to BT.709 chroma
  matrix, all at 1.5 B/px. On 8-bit input that knee is exactly a clamp to studio range `[16, 235]`
  (theorem `tonemapPq10ToBt709Sdr8_shl2_eq_clamp`). `ffmpeg` linearizes PQ in 32-bit float RGB
  (`gbrpf32le`, 12 B/px), applies Reinhard, and re-encodes BT.709. The outputs differ substantially:
  frame 0 luma PSNR between them is 8.5 dB (mean luma 144.6 vs. 79.0). The speedup shows the cost of
  the float multi-pass chain, not that `lffmpeg` reproduces it.
- **Plain scaling (`4k_to_1080p_scale_y4m`) is roughly a tie to slight loss (`1.06x` median / `0.86x` min on `lean.ci`, `0.89x` median on Xeon)**, even though `lffmpeg` uses the simpler 2x2 box filter (frame 0 luma PSNR vs. `ffmpeg` bicubic: 40.6 dB) on 1 thread against `ffmpeg`'s 8 threads. On Xeon, the same `lffmpeg` command with `-f null` still takes about 130 ms, so most of the time is reading the 373 MB input into one `ByteArray` and slicing frames, not the scale kernel.
- **KVM scheduler variance on `lean.ci`:** On the shared-host KVM `lean.ci` VM (`Ryzen 9 9950X3D`), single-threaded `lffmpeg` stayed within `87.7-99.6 ms` on 10 of 11 HDR pairs (`152.2 ms` on one preempted sample), whereas 8-thread `ffmpeg` (`263.2-925.7 ms`) barrier-stalls whenever a neighbor CI VM preempts one of its 8 vCPUs. Both median (`4.33x`) and fastest-sample (`263.18 / 87.69 = 3.00x`) speedups are reported so KVM preemption spikes cannot overstate the gain.
- The packed route writes its output atomically (`.tmp` then `rename`) without `fsync`, the same
  durability as stock `ffmpeg`. Before this change the `fsync` alone cost about 200 ms per run.

The earlier README figure (`174.49 ms` vs. `653.68 ms`, 3.74x) was a kernel-level measurement on `/dev/shm`,
not this end-to-end CLI run.

## Historical campaign evidence

The retained cross-hardware figures are campaign measurements recorded in
the mission journal `maxwell_overnight_campaign_log.md` (Wave 9, W9-B4).
The exact relevant journal row is preserved in
[benchmark-campaign-excerpt.json](benchmark-campaign-excerpt.json). Native-kernel
figures were already recorded in the pre-update README; their individual raw
trial samples were not recovered. The older Wave 7 receipt at
`artifacts/traces/wave7_benchmark_receipt.json` describes a different workload
and is not the source of the paired CLI table. They cover nippur/x86, a Zen 5
Boat VM, and DGX Spark ARM64. No retained receipt contains a MacBook Air M2
benchmark, so the README marks that column as unmeasured.

The CLI comparison table uses paired measurements reported by the campaign. The
native-kernel table measures in-memory routines and is not an end-to-end FFmpeg
comparison. PTX assembly on DGX Spark does not prove live CUDA dispatch.

Compatibility claims are scoped carefully:

- current CI at commit `68936da` is green on Linux and macOS;
- local project tests reported 30 unit plus 53 differential passes;
- historical matrices report 119/120, 79/79, and 129/129 of the specified subsets;
- none of these is a claim that the complete upstream FFmpeg/FATE suite passes.

The 129/129 historical FATE claim comes from
[CAMPAIGN_CLOSURE_DOSSIER.md](CAMPAIGN_CLOSURE_DOSSIER.md), section 4. The external
`bench.py` and `test_diff.py` harnesses and complete paired FATE reports were not
recovered in the current workspace inspection. A remaining `shortest.rep` in the
sibling FFmpeg tree is an isolated failed test record, not the full campaign
result. It cannot establish either full coverage or the cause of the 120th
compatibility mismatch. The README therefore labels these totals historical and
does not claim their fresh reproduction.

Current CI evidence:
[Linux and macOS run 40462499784](https://github.com/Th0rgal/lean-ffmpeg/actions/runs/40462499784),
commit `68936da3998bdc943a5bc9dd0ddb56fa5d571be6`:

| Runner | Unit tests counted / skipped | Differential counted / skipped | Passed |
| :--- | ---: | ---: | ---: |
| Linux | 30 / 0 | 34 / 4 | 60 |
| macOS | 15 / 2 | 34 / 4 | 43 |

Both runners pass build, self-test, FFI, kernels and axiom audit. The local
83-test result was obtained with additional media dependencies and Lean 4.35.0;
the CI uses Lean 4.31.0. Skips and unavailable test classes are not passing tests.
