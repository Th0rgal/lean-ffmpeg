#!/usr/bin/env python3
"""Paired CLI benchmark: lffmpeg vs. official ffmpeg on 4K -> 1080p YUV4MPEG2 workloads.

Methodology
-----------
* A deterministic synthetic 4K (3840x2160, 25 fps) 8-bit 4:2:0 `.y4m` fixture is generated in a
  private directory under `--tmpdir` (default `/tmp`). `/dev/*` paths are refused because the
  `lffmpeg` path guard rejects device nodes (including `/dev/shm`).
* Each suite runs `--warmups` unmeasured pairs, then `--runs` measured pairs. Pair `i` runs
  `(lffmpeg, ffmpeg)` when `i` is even and `(ffmpeg, lffmpeg)` when `i` is odd, so drift in page
  cache or thermal state is spread across both sides.
* `lffmpeg` always runs with `PATH=/nonexistent`, so any attempt to delegate to another binary fails.
* Every measured output is validated: `YUV4MPEG2 W1920 H1080` header, exact frame count, and
  non-trivial luma variance. When `ffprobe` is available it must report the same geometry and count.
* Results are written as a JSON receipt (`--json-out`) and a Markdown table on stdout.

Only the Python 3 standard library is used.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import json
import math
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_LFFMPEG = ROOT / ".lake" / "build" / "bin" / "lffmpeg"
DEFAULT_JSON = ROOT / "docs" / "benchmarks" / "local_xeon_receipt.json"

SRC_W, SRC_H, FPS = 3840, 2160, 25
DST_W, DST_H = 1920, 1080

LFFMPEG_HDR_VF = "scale=1920:1080,tonemap=reinhard,colorspace=bt709"
LFFMPEG_SCALE_VF = "scale=1920:1080"
FFMPEG_SCALE_AREA_VF = "scale=1920:1080:flags=area"
# YUV4MPEG2 carries no transfer or primaries, so `setparams` tags the decoded frames as
# BT.2020 PQ (metadata only, no pixel pass) before the standard zimg HDR-to-SDR chain.
FFMPEG_HDR_VF = (
    "scale=1920:1080,"
    "setparams=color_primaries=bt2020:color_trc=smpte2084:colorspace=bt2020nc:range=tv,"
    "zscale=t=linear:npl=100,format=gbrpf32le,zscale=p=bt709,"
    "tonemap=tonemap=reinhard:desat=0,"
    "zscale=t=bt709:m=bt709:r=tv,format=yuv420p"
)
FFMPEG_SCALE_VF = "scale=1920:1080"
FFMPEG_SCALE_AREA_VF = "scale=1920:1080:flags=area"


# ---------------------------------------------------------------------------
# Fixture
# ---------------------------------------------------------------------------

def _clamp(v: int) -> int:
    return 0 if v < 0 else 255 if v > 255 else v


def generate_fixture(path: Path, frames: int, width: int = SRC_W, height: int = SRC_H) -> int:
    """Write a deterministic HDR-like 4:2:0 `.y4m` clip and return its size in bytes.

    Luma: a horizontal PQ-like ramp with bright specular bands near the top of the 10-bit-in-8-bit
    range, 1-pixel checkerboard edges every 64 rows, and a per-frame horizontal pan.
    Chroma: wide-gamut BT.2020-style diagonal U/V gradients that move per frame.
    """
    cw, ch = width // 2, height // 2
    # Precompute row templates once; each frame is built from bytes.translate and slicing.
    ramp = bytes(_clamp(16 + (x * 219) // (width - 1)) for x in range(width))
    hi = bytes(_clamp(200 + ((x * 7) % 56)) for x in range(width))
    checker = bytes(235 if (x & 1) else 16 for x in range(width))
    band_tables = [bytes(_clamp(int(16 + (i - 16) * (0.85 + 0.03 * b))) for i in range(256)) for b in range(8)]
    with path.open("wb") as f:
        f.write(f"YUV4MPEG2 W{width} H{height} F{FPS}:1 Ip A1:1 C420mpeg2 XYSCSS=420MPEG2\n".encode())
        for k in range(frames):
            f.write(b"FRAME\n")
            shift = (k * 16) % width
            ramp_k = ramp[shift:] + ramp[:shift]
            hi_k = hi[shift:] + hi[:shift]
            rows = []
            for r in range(height):
                if r % 64 == 0:
                    rows.append(checker)
                elif (r // 135) % 4 == 3:
                    rows.append(hi_k)
                else:
                    rows.append(ramp_k.translate(band_tables[(r // 270) % 8]))
            f.write(b"".join(rows))
            u_row = bytes(_clamp(64 + (((x + k * 8) * 128) // cw) % 128) for x in range(cw))
            v_row = bytes(_clamp(192 - (((x + k * 4) * 96) // cw) % 96) for x in range(cw))
            u_rows = [u_row[(r % 32):] + u_row[:(r % 32)] for r in range(32)]
            v_rows = [v_row[(r % 16):] + v_row[:(r % 16)] for r in range(16)]
            f.write(b"".join(u_rows[r % 32] for r in range(ch)))
            f.write(b"".join(v_rows[r % 16] for r in range(ch)))
    return path.stat().st_size


# ---------------------------------------------------------------------------
# Output validation
# ---------------------------------------------------------------------------

def parse_y4m(path: Path) -> dict:
    data = path.read_bytes()
    nl = data.find(b"\n")
    if nl < 0:
        raise ValueError("missing YUV4MPEG2 header")
    header = data[:nl].decode("ascii", "replace")
    tokens = header.split()
    if not tokens or tokens[0] != "YUV4MPEG2":
        raise ValueError(f"bad magic: {header[:40]!r}")
    w = h = 0
    chroma = "420jpeg"
    for t in tokens[1:]:
        if t[0] == "W":
            w = int(t[1:])
        elif t[0] == "H":
            h = int(t[1:])
        elif t[0] == "C":
            chroma = t[1:]
    if not chroma.startswith("420") or chroma == "420p10":
        raise ValueError(f"unexpected chroma tag C{chroma}")
    frame_bytes = w * h * 3 // 2
    pos = nl + 1
    offsets = []
    while pos < len(data):
        if data[pos:pos + 5] != b"FRAME":
            raise ValueError(f"missing FRAME marker at byte {pos}")
        end = data.find(b"\n", pos)
        if end < 0 or end + 1 + frame_bytes > len(data):
            raise ValueError("truncated frame")
        offsets.append(end + 1)
        pos = end + 1 + frame_bytes
    luma = data[offsets[0]:offsets[0] + w * h] if offsets else b""
    sample = luma[::97]
    mean = statistics.fmean(sample) if sample else 0.0
    var = statistics.pvariance(sample) if len(sample) > 1 else 0.0
    return {
        "header": header,
        "width": w,
        "height": h,
        "frames": len(offsets),
        "bytes": len(data),
        "luma_mean_f0": round(mean, 3),
        "luma_variance_f0": round(var, 3),
        "sha256_16": hashlib.sha256(data).hexdigest()[:16],
        "_offsets": offsets,
        "_data": data,
    }


def y_psnr(a: dict, b: dict) -> float | str | None:
    """Luma PSNR of frame 0 between two equal-geometry parsed outputs (sampled every 7th pixel)."""
    if a["width"] != b["width"] or a["height"] != b["height"] or not a["_offsets"] or not b["_offsets"]:
        return None
    n = a["width"] * a["height"]
    ya = a["_data"][a["_offsets"][0]:a["_offsets"][0] + n:7]
    yb = b["_data"][b["_offsets"][0]:b["_offsets"][0] + n:7]
    mse = sum((x - y) * (x - y) for x, y in zip(ya, yb)) / max(1, len(ya))
    return round(10 * math.log10(255 * 255 / mse), 2) if mse > 0 else "Infinity"


def ffprobe_check(ffprobe: str | None, path: Path) -> dict | None:
    if not ffprobe:
        return None
    res = subprocess.run(
        [ffprobe, "-v", "error", "-count_frames", "-select_streams", "v:0",
         "-show_entries", "stream=width,height,pix_fmt,nb_read_frames", "-of", "json", str(path)],
        capture_output=True, text=True, timeout=600,
    )
    if res.returncode != 0:
        return {"ok": False, "error": res.stderr.strip()[:300]}
    stream = (json.loads(res.stdout).get("streams") or [{}])[0]
    return {
        "ok": True,
        "width": stream.get("width"),
        "height": stream.get("height"),
        "pix_fmt": stream.get("pix_fmt"),
        "frames": int(stream.get("nb_read_frames", 0) or 0),
    }


def validate(path: Path, frames: int, ffprobe: str | None) -> dict:
    info = parse_y4m(path)
    if (info["width"], info["height"]) != (DST_W, DST_H):
        raise AssertionError(f"{path.name}: geometry {info['width']}x{info['height']} != {DST_W}x{DST_H}")
    if not info["header"].startswith(f"YUV4MPEG2 W{DST_W} H{DST_H}"):
        raise AssertionError(f"{path.name}: header {info['header']!r}")
    if info["frames"] != frames:
        raise AssertionError(f"{path.name}: {info['frames']} frames != {frames}")
    if info["luma_variance_f0"] < 25.0:
        raise AssertionError(f"{path.name}: luma variance {info['luma_variance_f0']} looks blank")
    probe = ffprobe_check(ffprobe, path)
    if probe is not None:
        if not probe["ok"] or probe["width"] != DST_W or probe["height"] != DST_H or probe["frames"] != frames:
            raise AssertionError(f"{path.name}: ffprobe disagrees: {probe}")
    info["ffprobe"] = probe
    return info


# ---------------------------------------------------------------------------
# Environment metadata
# ---------------------------------------------------------------------------

def _read(path: str) -> str:
    try:
        return Path(path).read_text(errors="replace")
    except OSError:
        return ""


def hardware_metadata() -> dict:
    cpuinfo = _read("/proc/cpuinfo")
    model = ""
    flags: set[str] = set()
    physical = set()
    logical = 0
    phys_id = core_id = None
    for line in cpuinfo.splitlines():
        key, _, val = line.partition(":")
        key, val = key.strip(), val.strip()
        if key == "processor":
            logical += 1
        elif key in ("model name", "Model") and not model:
            model = val
        elif key in ("flags", "Features"):
            flags.update(val.split())
        elif key == "physical id":
            phys_id = val
        elif key == "core id":
            core_id = val
            physical.add((phys_id, core_id))
    if not model and shutil.which("lscpu"):
        out = subprocess.run(["lscpu"], capture_output=True, text=True).stdout
        for line in out.splitlines():
            if line.startswith("Model name:"):
                model = line.split(":", 1)[1].strip()
    mem_kib = 0
    for line in _read("/proc/meminfo").splitlines():
        if line.startswith("MemTotal:"):
            mem_kib = int(line.split()[1])
    os_release = {}
    for line in _read("/etc/os-release").splitlines():
        k, _, v = line.partition("=")
        if k in ("PRETTY_NAME", "ID", "VERSION_ID"):
            os_release[k] = v.strip('"')
    uname = platform.uname()
    simd = [f for f in ("sse4_2", "avx", "avx2", "fma", "avx512f", "avx512bw", "avx512vl", "neon", "asimd", "sve")
            if f in flags]
    return {
        "cpu_model": model or platform.processor(),
        "physical_cores": len(physical) or None,
        "logical_cpus": logical or os.cpu_count(),
        "simd_flags": simd,
        "ram_gib": round(mem_kib / (1024 * 1024), 1) if mem_kib else None,
        "kernel": f"{uname.system} {uname.release} {uname.machine}",
        "os": os_release.get("PRETTY_NAME", uname.system),
    }


def tool_versions(ffmpeg: str, lffmpeg: Path) -> dict:
    def first_line(cmd: list[str], env=None) -> str:
        try:
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=30, env=env)
            return (res.stdout or res.stderr).strip().splitlines()[0]
        except (OSError, IndexError, subprocess.SubprocessError):
            return "unavailable"

    toolchain = _read(str(ROOT / "lean-toolchain")).strip()
    commit = "unknown"
    try:
        commit = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "--short", "HEAD"],
                                capture_output=True, text=True, timeout=10).stdout.strip() or "unknown"
        dirty = subprocess.run(["git", "-C", str(ROOT), "status", "--porcelain", "--untracked-files=no"],
                               capture_output=True, text=True, timeout=10).stdout.strip()
        if dirty:
            commit += "-dirty"
    except OSError:
        pass
    return {
        "ffmpeg": first_line([ffmpeg, "-hide_banner", "-version"]) if Path(ffmpeg).name else "unavailable",
        "lffmpeg": first_line([str(lffmpeg), "-version"], env={"PATH": "/nonexistent"}),
        "lean_toolchain": toolchain,
        "lean_ffmpeg_commit": commit,
        "python": platform.python_version(),
    }


# ---------------------------------------------------------------------------
# Runner
# ---------------------------------------------------------------------------

def timed(cmd: list[str], env: dict | None) -> float:
    t0 = time.perf_counter()
    res = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, env=env, timeout=1800)
    dt = (time.perf_counter() - t0) * 1000.0
    if res.returncode != 0:
        raise RuntimeError(f"command failed ({res.returncode}): {' '.join(cmd)}\n{res.stderr.decode(errors='replace')[-800:]}")
    return dt


def summarize(samples: list[float], frames: int) -> dict:
    med = statistics.median(samples)
    mean = statistics.fmean(samples)
    sd = statistics.stdev(samples) if len(samples) > 1 else 0.0
    return {
        "median_ms": round(med, 2),
        "mean_ms": round(mean, 2),
        "min_ms": round(min(samples), 2),
        "max_ms": round(max(samples), 2),
        "stdev_ms": round(sd, 2),
        "cv_pct": round(100.0 * sd / mean, 2) if mean else 0.0,
        "fps": round(frames * 1000.0 / med, 1) if med else 0.0,
        "samples_ms": [round(s, 2) for s in samples],
    }


def ffmpeg_has_zscale(ffmpeg: str) -> bool:
    res = subprocess.run([ffmpeg, "-hide_banner", "-filters"], capture_output=True, text=True, timeout=60)
    names = {line.split()[1] for line in res.stdout.splitlines() if len(line.split()) > 2}
    return "zscale" in names and "tonemap" in names


def run_suite(name: str, a_cmd: list[str], b_cmd: list[str], a_out: Path, b_out: Path,
              args, ffprobe: str | None) -> dict:
    lenv = {"PATH": "/nonexistent"}
    sides = {"lffmpeg": (a_cmd, lenv, a_out), "ffmpeg": (b_cmd, None, b_out)}
    print(f"[{name}] warmup x{args.warmups}", file=sys.stderr)
    for _ in range(args.warmups):
        for key in ("lffmpeg", "ffmpeg"):
            cmd, env, _ = sides[key]
            timed(cmd, env)
    samples = {"lffmpeg": [], "ffmpeg": []}
    for i in range(args.runs):
        order = ("lffmpeg", "ffmpeg") if i % 2 == 0 else ("ffmpeg", "lffmpeg")
        for key in order:
            cmd, env, _ = sides[key]
            samples[key].append(timed(cmd, env))
        print(f"[{name}] pair {i + 1}/{args.runs}: lffmpeg {samples['lffmpeg'][-1]:.1f} ms, "
              f"ffmpeg {samples['ffmpeg'][-1]:.1f} ms", file=sys.stderr)
    va = validate(a_out, args.frames, ffprobe)
    vb = validate(b_out, args.frames, ffprobe)
    psnr = y_psnr(va, vb)
    for v in (va, vb):
        v.pop("_data", None)
        v.pop("_offsets", None)
    la = summarize(samples["lffmpeg"], args.frames)
    fb = summarize(samples["ffmpeg"], args.frames)
    return {
        "suite": name,
        "lffmpeg_cmd": " ".join(a_cmd),
        "ffmpeg_cmd": " ".join(b_cmd),
        "lffmpeg": la,
        "ffmpeg": fb,
        "speedup_median": round(fb["median_ms"] / la["median_ms"], 3) if la["median_ms"] else None,
        "cv_gate_3pct_ok": la["cv_pct"] < 3.0 and fb["cv_pct"] < 3.0,
        "lffmpeg_output": va,
        "ffmpeg_output": vb,
        "y_psnr_frame0_lffmpeg_vs_ffmpeg_db": psnr,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lffmpeg-bin", default=os.environ.get("LFFMPEG_BINARY", str(DEFAULT_LFFMPEG)))
    ap.add_argument("--ffmpeg-bin", default=shutil.which("ffmpeg") or "")
    ap.add_argument("--ffprobe-bin", default=None,
                    help="defaults to an ffprobe next to --ffmpeg-bin, then ffprobe on PATH")
    ap.add_argument("--frames", type=int, default=30)
    ap.add_argument("--runs", type=int, default=11)
    ap.add_argument("--warmups", type=int, default=2)
    ap.add_argument("--tmpdir", default=os.environ.get("TMPDIR", "/tmp"))
    ap.add_argument("--json-out", default=str(DEFAULT_JSON))
    ap.add_argument("--suites", default="4k_hdr_to_1080p_sdr_y4m,4k_to_1080p_scale_y4m,4k_to_1080p_scale_area_y4m")
    ap.add_argument("--ffmpeg-threads", type=int, default=1,
                    help="thread cap passed to ffmpeg (-threads/-filter_threads/-filter_complex_threads); 0 for ffmpeg default")
    ap.add_argument("--label", default="local", help="free-form host label stored in the receipt")
    args = ap.parse_args()

    if args.runs < 11:
        print("warning: fewer than 11 measured pairs; the receipt is marked exploratory", file=sys.stderr)
    tmp_root = Path(args.tmpdir).resolve()
    if str(tmp_root).startswith("/dev/"):
        ap.error("--tmpdir must not be under /dev (lffmpeg rejects device-node paths, including /dev/shm)")
    lffmpeg = Path(args.lffmpeg_bin)
    if not lffmpeg.is_file():
        ap.error(f"lffmpeg binary not found: {lffmpeg} (build with python3 scripts/build_turbo.py)")
    ffmpeg = args.ffmpeg_bin
    if not ffmpeg or not Path(shutil.which(ffmpeg) or ffmpeg).is_file():
        ap.error("official ffmpeg not found; pass --ffmpeg-bin /path/to/ffmpeg")
    ffmpeg = str(Path(shutil.which(ffmpeg) or ffmpeg).resolve())
    ffprobe = args.ffprobe_bin
    if ffprobe is None:
        sibling = Path(ffmpeg).with_name("ffprobe")
        ffprobe = str(sibling) if sibling.is_file() else shutil.which("ffprobe")
    suites = [s.strip() for s in args.suites.split(",") if s.strip()]
    if "4k_hdr_to_1080p_sdr_y4m" in suites and not ffmpeg_has_zscale(ffmpeg):
        print("error: the HDR-to-SDR suite needs an ffmpeg built with libzimg (zscale) and tonemap; "
              "pass --ffmpeg-bin pointing at the official static build", file=sys.stderr)
        return 2

    results = []
    with tempfile.TemporaryDirectory(prefix="lffmpeg-bench-", dir=str(tmp_root)) as td:
        work = Path(td)
        src = work / "in_4k.y4m"
        try:
            t0 = time.perf_counter()
            size = generate_fixture(src, args.frames)
            print(f"fixture: {src} ({size / 1e6:.1f} MB, {args.frames} frames, "
                  f"{time.perf_counter() - t0:.1f} s)", file=sys.stderr)
            for suite in suites:
                if suite == "4k_hdr_to_1080p_sdr_y4m":
                    lvf, fvf = LFFMPEG_HDR_VF, FFMPEG_HDR_VF
                elif suite == "4k_to_1080p_scale_y4m":
                    lvf, fvf = LFFMPEG_SCALE_VF, FFMPEG_SCALE_VF
                elif suite == "4k_to_1080p_scale_area_y4m":
                    lvf, fvf = LFFMPEG_SCALE_VF, FFMPEG_SCALE_AREA_VF
                else:
                    ap.error(f"unknown suite {suite}")
                a_out = work / f"{suite}_lffmpeg.y4m"
                b_out = work / f"{suite}_ffmpeg.y4m"
                a_cmd = [str(lffmpeg), "-y", "-i", str(src), "-vf", lvf, str(a_out)]
                t_flags = (["-threads", str(args.ffmpeg_threads),
                            "-filter_threads", str(args.ffmpeg_threads),
                            "-filter_complex_threads", str(args.ffmpeg_threads)]
                           if args.ffmpeg_threads > 0 else [])
                b_cmd = [ffmpeg, "-hide_banner", "-loglevel", "error", "-nostdin", "-y",
                         *t_flags, "-i", str(src), *t_flags, "-vf", fvf, str(b_out)]
                results.append(run_suite(suite, a_cmd, b_cmd, a_out, b_out, args, ffprobe))
        finally:
            for p in work.glob("*.y4m*"):
                p.unlink(missing_ok=True)

    receipt = {
        "schema": "lean-ffmpeg/bench_vs_ffmpeg/v1",
        "label": args.label,
        "generated_utc": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "methodology": {
            "pairs": args.runs,
            "warmups": args.warmups,
            "interleave": "even pairs run lffmpeg then ffmpeg; odd pairs run ffmpeg then lffmpeg",
            "ffmpeg_threads": args.ffmpeg_threads if args.ffmpeg_threads > 0 else "auto",
            "lffmpeg_threads": 1,
            "lffmpeg_env": {"PATH": "/nonexistent"},
            "staging_dir": str(tmp_root),
            "fixture": {
                "width": SRC_W, "height": SRC_H, "fps": FPS, "frames": args.frames,
                "pix_fmt": "yuv420p", "container": "yuv4mpegpipe",
                "bytes": (SRC_W * SRC_H * 3 // 2 + 6) * args.frames,
                "content": "deterministic PQ-like luma ramp, specular bands, checker edges, BT.2020-style chroma gradients",
            },
            "exploratory": args.runs < 11,
        },
        "hardware": hardware_metadata(),
        "versions": tool_versions(ffmpeg, lffmpeg),
        "results": results,
    }
    out = Path(args.json_out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(receipt, indent=2) + "\n")

    hw = receipt["hardware"]
    print(f"\n**Host:** {hw['cpu_model']} ({hw['physical_cores']}C/{hw['logical_cpus']}T, "
          f"{', '.join(hw['simd_flags'])}), {hw['ram_gib']} GiB RAM, {hw['kernel']}  ")
    print(f"**Tools:** {receipt['versions']['ffmpeg']}; lffmpeg {receipt['versions']['lean_ffmpeg_commit']} "
          f"({receipt['versions']['lean_toolchain']})  ")
    print(f"**Method:** {args.runs} interleaved A/B pairs after {args.warmups} warmups, "
          f"{args.frames} frames of {SRC_W}x{SRC_H} .y4m in {tmp_root}\n")
    print("| Suite | lffmpeg median (CV) | ffmpeg median (CV) | lffmpeg FPS | ffmpeg FPS | Speedup |")
    print("| :--- | ---: | ---: | ---: | ---: | ---: |")
    for r in results:
        la, fb = r["lffmpeg"], r["ffmpeg"]
        print(f"| `{r['suite']}` | {la['median_ms']:.2f} ms ({la['cv_pct']:.1f}%) | "
              f"{fb['median_ms']:.2f} ms ({fb['cv_pct']:.1f}%) | {la['fps']:.1f} | {fb['fps']:.1f} | "
              f"{r['speedup_median']:.2f}x |")
    print(f"\nReceipt: {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
