# Benchmark evidence and limits

## Paired CLI benchmark: 4K to 1080p YUV4MPEG2 (2026-12-17)

Reproduce with:

```bash
# Single-threaded apples-to-apples (1T vs. 1T, default):
python3 scripts/bench_vs_ffmpeg.py --runs 11 --frames 30 --ffmpeg-threads 1 --ffmpeg-bin /path/to/ffmpeg-7.0.2-static/ffmpeg

# Multi-threaded default ffmpeg (1T lffmpeg vs. auto-threaded ffmpeg):
python3 scripts/bench_vs_ffmpeg.py --runs 11 --frames 30 --ffmpeg-threads 0 --suites 4k_hdr_to_1080p_sdr_y4m,4k_to_1080p_scale_y4m --ffmpeg-bin /path/to/ffmpeg-7.0.2-static/ffmpeg
```

Receipts:
- [`benchmarks/flagship_leanci_1t_receipt.json`](benchmarks/flagship_leanci_1t_receipt.json) and [`benchmarks/flagship_leanci_receipt.json`](benchmarks/flagship_leanci_receipt.json): **`lean.ci` `large` VM** (AMD Ryzen 9 9950X 16-Core Processor, Zen 5, 8 vCPU KVM slice, `sse4_2`, `avx`, `avx2`, `fma`, `avx512f`, `avx512bw`, `avx512vl`; 31.3 GiB RAM; Ubuntu 26.04 LTS, Linux `7.0.0-38-generic` x86_64).
- [`benchmarks/local_xeon_1t_receipt.json`](benchmarks/local_xeon_1t_receipt.json) and [`benchmarks/local_xeon_receipt.json`](benchmarks/local_xeon_receipt.json): **Bare-metal Xeon host** (Intel Xeon E3-1270 v6 @ 3.80 GHz, 4 cores / 8 threads, `avx2` + `fma`, no AVX-512; 31.0 GiB RAM; Ubuntu 26.04.1, Linux `7.0.0-42-generic` x86_64).

**Tools:** official static `ffmpeg 7.0.2` (johnvansickle build, `libzimg`), `lffmpeg` built natively on each host from this branch with Lean `v4.36.0`, run single-threaded with `PATH=/nonexistent`.

**Method:** a deterministic 30-frame 3840x2160 4:2:0 `.y4m` clip (PQ-like luma ramp, specular bands,
checker edges, BT.2020-style chroma gradients, 373 MB) is generated under `/tmp`. Warmup pairs (3 on
Zen 5, 2 on Xeon), then 11 measured pairs, interleaved: even pairs run `lffmpeg` first, odd pairs
run `ffmpeg` first. Each output is checked for a `YUV4MPEG2 W1920 H1080` header, exactly 30 frames,
non-trivial luma variance, and an `ffprobe` geometry and frame count match. Wall time covers the whole
process (read 373 MB, filter, write 93 MB). Files are staged in `/tmp`, never `/dev/shm`, because the
`lffmpeg` path guard rejects `/dev/*`.

### 1. Single-threaded (`1 thread vs. 1 thread`)

| Host | Suite | `lffmpeg` median (min, CV) | `ffmpeg` median (min, CV) | `lffmpeg` FPS | `ffmpeg` FPS | Speedup (median / min) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `lean.ci` `large` VM (`Ryzen 9 9950X`, 8 vCPU, 31.3 GiB) | `4k_hdr_to_1080p_sdr_y4m` | 157.36 ms (151.33 ms, 33.7%) | 589.35 ms (569.56 ms, 2.2%) | 190.6 | 50.9 | **3.75x** / **3.76x** |
| `lean.ci` `large` VM (`Ryzen 9 9950X`, 8 vCPU, 31.3 GiB) | `4k_to_1080p_scale_y4m` | 87.18 ms (78.88 ms, 4.9%) | 172.34 ms (158.12 ms, 7.6%) | 344.1 | 174.1 | **1.98x** / **2.00x** |
| `lean.ci` `large` VM (`Ryzen 9 9950X`, 8 vCPU, 31.3 GiB) | `4k_to_1080p_scale_area_y4m` | 87.01 ms (83.54 ms, 12.3%) | 127.86 ms (121.50 ms, 3.2%) | 344.8 | 234.6 | **1.47x** / **1.45x** |
| Bare-metal Xeon (`Xeon E3-1270 v6`, 4C/8T, 31.0 GiB) | `4k_hdr_to_1080p_sdr_y4m` | 301.07 ms (297.27 ms, 1.9%) | 1059.31 ms (1032.56 ms, 3.8%) | 99.6 | 28.3 | **3.52x** / **3.47x** |
| Bare-metal Xeon (`Xeon E3-1270 v6`, 4C/8T, 31.0 GiB) | `4k_to_1080p_scale_y4m` | 169.02 ms (162.72 ms, 3.1%) | 217.56 ms (188.29 ms, 10.8%) | 177.5 | 137.9 | **1.29x** / **1.16x** |
| Bare-metal Xeon (`Xeon E3-1270 v6`, 4C/8T, 31.0 GiB) | `4k_to_1080p_scale_area_y4m` | 169.06 ms (161.96 ms, 2.8%) | 142.55 ms (120.41 ms, 14.7%) | 177.5 | 210.4 | 0.84x / 0.74x |

### 2. Multi-threaded default (`1 thread lffmpeg vs. 8-thread default ffmpeg`)

| Host | Suite | `lffmpeg` median (min, CV) | `ffmpeg` median (min, CV) | `lffmpeg` FPS | `ffmpeg` FPS | Speedup (median / min) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `lean.ci` `large` VM (`Ryzen 9 9950X`, 8 vCPU, 31.3 GiB) | `4k_hdr_to_1080p_sdr_y4m` | 153.49 ms (148.87 ms, 55.4%) | 296.60 ms (278.04 ms, 11.6%) | 195.5 | 101.1 | **1.93x** / **1.87x** |
| `lean.ci` `large` VM (`Ryzen 9 9950X`, 8 vCPU, 31.3 GiB) | `4k_to_1080p_scale_y4m` | 89.56 ms (85.60 ms, 4.0%) | 83.07 ms (76.40 ms, 47.6%) | 335.0 | 361.2 | 0.93x / 0.89x |
| Bare-metal Xeon (`Xeon E3-1270 v6`, 4C/8T, 31.0 GiB) | `4k_hdr_to_1080p_sdr_y4m` | 303.73 ms (296.98 ms, 2.9%) | 630.40 ms (608.68 ms, 4.8%) | 98.8 | 47.6 | **2.08x** / **2.05x** |
| Bare-metal Xeon (`Xeon E3-1270 v6`, 4C/8T, 31.0 GiB) | `4k_to_1080p_scale_y4m` | 171.50 ms (165.87 ms, 3.4%) | 144.14 ms (117.01 ms, 17.8%) | 174.9 | 208.1 | 0.84x / 0.71x |

Command lines:

- `lffmpeg -y -i in_4k.y4m -vf scale=1920:1080,tonemap=reinhard,colorspace=bt709 out.y4m`
- `ffmpeg ... -vf scale=1920:1080,setparams=color_primaries=bt2020:color_trc=smpte2084:colorspace=bt2020nc:range=tv,zscale=t=linear:npl=100,format=gbrpf32le,zscale=p=bt709,tonemap=tonemap=reinhard:desat=0,zscale=t=bt709:m=bt709:r=tv,format=yuv420p out.y4m`
  (`setparams` only tags the frames as BT.2020 PQ, because YUV4MPEG2 carries no colorimetry and `zscale`
  refuses untagged input.)
- Scale suites: `-vf scale=1920:1080` (`ffmpeg` default bicubic vs. `lffmpeg` 2x2 box) and `-vf scale=1920:1080:flags=area` (`ffmpeg` exact 2x2 box vs. `lffmpeg` 2x2 box, bit-exact `PSNR = Infinity`).

How to read these numbers:

- **Transfer curve and color-domain fidelity:** `lffmpeg` runs a 2x2 box downscale, a division-free Q30 (`>>> 30`) 3-segment cubic spline for SMPTE ST 2084 PQ EOTF -> Reinhard (`npl=100`, `param=0.5`) -> BT.709 OETF (`tonemapPq10ToBt709Sdr8`, proved monotone in `[16, 235]` across all 1,024 10-bit inputs), and a Q10 BT.2020 PQ -> BT.709 SDR chroma matrix (`(2341, 330; 30, 2743) >> 10`), all in-place at `1.5 B/px` with zero hardware division. On neutral-chroma PQ ramps (`U = V = 128`), `tonemapPq10ToBt709Sdr8` matches `ffmpeg`'s 32-bit float `zscale + tonemap=reinhard` curve bit-for-bit on `1,001 / 1,024` 10-bit code values (`mean error = 0.022` bytes, max `1` byte; `35.19 dB` Y PSNR on the benchmark ramp with neutral chroma), and on real 4K HDR10 camera footage (`Passengers` UHD Blu-ray) produces `~30.0 dB` Y PSNR and `~38.0-39.1 dB` U/V PSNR against `ffmpeg`'s `gbrpf32le` chain. The synthetic stress fixture intentionally sweeps raw `U/V` across `[64..192]`, which exceeds physical BT.2020 PQ gamut limits at dark/bright luma and clips negative linear RGB channels inside `zscale`'s RGB tonemapper (yielding a low synthetic-fixture `Y` PSNR between YCbCr-domain and RGB-domain tonemapping).
- **Single-thread vs. multi-thread scaling:** On 1 thread, `lffmpeg` beats `ffmpeg 7.0.2` on Zen 5 across all three suites (`3.75x` on HDR->SDR, `1.98x` vs. default bicubic scale, and `1.47x` vs. bit-exact `flags=area` box scale, where `lffmpeg` avoids `AVFrame` filtergraph allocation overhead). When `ffmpeg` uses 8 threads, `libswscale` overtakes single-threaded `lffmpeg` on plain scaling (`0.93x` on Zen 5, `0.84x` on Xeon), while `lffmpeg` still leads on 4K HDR -> 1080p SDR (`1.93x` on Zen 5, `2.08x` on Xeon) because `1.5 B/px` integer reuse avoids `12 B/px` `gbrpf32le` memory traffic.
- **KVM scheduler variance on `lean.ci`:** On the shared-host KVM `lean.ci` VM (`Ryzen 9 9950X`), 10 of 11 `lffmpeg` HDR runs clustered around `151-162 ms` (with occasional host preemption outliers at `354-505 ms` inflating CV), so both median and fastest-sample (`min`) speedups are reported (`3.75x` median / `3.76x` min single-threaded; `1.93x` median / `1.87x` min against 8-thread `ffmpeg`).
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
