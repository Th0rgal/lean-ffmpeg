#!/usr/bin/env python3
"""Compile the `LeanAV.NativeShowcase` cone with standalone lean-native v3 and write a receipt.

Steps (run from the lean-ffmpeg root after `python3 scripts/build_turbo.py`):
  1. `lean-native backend-plan LeanAV/NativeShowcase.lean --backend=hybrid --module LeanAV.NativeShowcase`
     classifies every declaration exactly as `build-exe --backend=hybrid` would
     (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`).
  2. `lean-native emit-llvm LeanAV/NativeShowcase.lean` lowers the native cone through the verified
     `LCNF -> LNIR0 -> LLVMAst` pipeline to LLVM IR, checked in next to the receipt.
  3. Optionally `lean-native self-test` (`--self-test`) to record that the compiler binary passes.

The receipt goes to `docs/benchmarks/lean_native_v3_receipt.json`. Telemetry is disabled for every
lean-native invocation. Only the Python 3 standard library is used.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = "LeanAV/NativeShowcase.lean"
MODULE = "LeanAV.NativeShowcase"
DEFAULT_RECEIPT = ROOT / "docs" / "benchmarks" / "lean_native_v3_receipt.json"
DEFAULT_LL = ROOT / "docs" / "benchmarks" / "lean_native_v3_showcase_x86_64.ll"


def default_bin() -> str:
    env = os.environ.get("LEAN_NATIVE_BIN")
    if env:
        return env
    sibling = ROOT.parent / "lean-native" / ".lake" / "build" / "bin" / "lean-native"
    if sibling.is_file():
        return str(sibling)
    return shutil.which("lean-native") or str(sibling)


def run(cmd: list[str], env: dict) -> subprocess.CompletedProcess:
    res = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=3600)
    if res.returncode != 0:
        sys.stderr.write(res.stdout[-2000:] + res.stderr[-2000:])
        raise SystemExit(f"command failed ({res.returncode}): {' '.join(cmd)}")
    return res


def git_rev(path: Path) -> str:
    try:
        return subprocess.run(["git", "-C", str(path), "rev-parse", "--short", "HEAD"],
                              capture_output=True, text=True, timeout=10).stdout.strip() or "unknown"
    except OSError:
        return "unknown"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean-native-bin", default=default_bin())
    ap.add_argument("--receipt", default=str(DEFAULT_RECEIPT))
    ap.add_argument("--ll-out", default=str(DEFAULT_LL))
    ap.add_argument("--self-test", action="store_true", help="also run `lean-native self-test`")
    args = ap.parse_args()

    ln = Path(args.lean_native_bin)
    if not ln.is_file():
        ap.error(f"lean-native binary not found: {ln} (set LEAN_NATIVE_BIN or build ../lean-native)")
    if not (ROOT / ".lake" / "build" / "lib" / "lean" / "LeanAV" / "Scale.olean").is_file():
        ap.error("LeanAV is not built; run python3 scripts/build_turbo.py first")

    env = dict(os.environ)
    env["LEAN_NATIVE_TELEMETRY"] = "off"
    env["SANDBOXED_TELEMETRY_MODE"] = "off"
    lean_sys = ROOT / ".lake/packages/lean-sys" / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = os.pathsep.join([str(ROOT / ".lake" / "build" / "lib" / "lean"), str(lean_sys)])

    version = run([str(ln), "--version"], env).stdout.strip()
    plan = json.loads(run([str(ln), "backend-plan", SRC, "--backend=hybrid", "--module", MODULE],
                          env).stdout.strip().splitlines()[-1])
    ll_path = Path(args.ll_out)
    ll_path.parent.mkdir(parents=True, exist_ok=True)
    run([str(ln), "emit-llvm", SRC, "-o", str(ll_path)], env)
    ll_text = ll_path.read_text()
    self_test = None
    if args.self_test:
        self_test = run([str(ln), "self-test"], env).stdout.strip().splitlines()[-1]

    def short(names: list[str]) -> list[str]:
        out = []
        for n in names:
            n = n.removeprefix("l_LeanAV_NativeShowcase_")
            out.append(n.replace("___boxed", " (boxed)"))
        return sorted(out)

    receipt = {
        "schema": "lean-ffmpeg/lean_native_v3_receipt/v1",
        "generated_utc": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "lean_native": {
            "version": version,
            "binary": str(ln),
            "git_rev": git_rev(ln.parents[3]) if len(ln.parents) > 3 else "unknown",
            "self_test": self_test,
        },
        "lean_ffmpeg_git_rev": git_rev(ROOT),
        "source": SRC,
        "module": MODULE,
        "commands": [
            f"lean-native backend-plan {SRC} --backend=hybrid --module {MODULE}",
            f"lean-native emit-llvm {SRC} -o {ll_path.relative_to(ROOT) if ll_path.is_relative_to(ROOT) else ll_path}",
        ],
        "summary": {
            "proved_count": plan.get("proved_count"),
            "compiled_count": plan.get("compiled_count"),
            "fallback_count": plan.get("fallback_count"),
            "fully_proved_closure": plan.get("fully_proved_closure"),
            "proved": short(plan.get("proved_decls", [])),
            "fallback": short(plan.get("fallback_decls", [])),
            "fallback_note": "cscChromaQ10Packed and clipI32 use signed Int32 arithmetic, which the current "
                             "LNIR0 ingest leaves to the stock Lean backend in hybrid mode.",
        },
        "llvm_artifact": {
            "path": str(ll_path.relative_to(ROOT)) if ll_path.is_relative_to(ROOT) else str(ll_path),
            "sha256": hashlib.sha256(ll_text.encode()).hexdigest(),
            "lines": ll_text.count("\n"),
            "defines": sorted(line.split("@", 1)[1].split("(", 1)[0]
                              for line in ll_text.splitlines() if line.startswith("define ")),
        },
        "backend_plan": plan,
    }
    out = Path(args.receipt)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(receipt, indent=2) + "\n")
    s = receipt["summary"]
    print(f"{version}: proved {s['proved_count']}, compiled {s['compiled_count']}, fallback {s['fallback_count']}, "
          f"fully_proved_closure={s['fully_proved_closure']}")
    print(f"receipt: {out}\nllvm: {ll_path} ({receipt['llvm_artifact']['lines']} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
