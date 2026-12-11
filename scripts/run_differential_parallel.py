#!/usr/bin/env python3
"""Run lean-ffmpeg differential oracle test modules in parallel without losing fail-closed checks."""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


WORKER_SNIPPET = """
import json, sys, time, unittest

mod_name = sys.argv[1]
t0 = time.monotonic()
suite = unittest.defaultTestLoader.loadTestsFromName(mod_name)
res = unittest.TextTestRunner(stream=sys.stderr, verbosity=2).run(suite)
summary = {
    "module": mod_name,
    "tests_run": res.testsRun,
    "ok": res.wasSuccessful(),
    "skipped": len(res.skipped),
    "failures": len(res.failures),
    "errors": len(res.errors),
    "elapsed_s": round(time.monotonic() - t0, 2),
}
print(json.dumps(summary), flush=True)
sys.exit(0 if (res.wasSuccessful() and not res.skipped and res.testsRun > 0) else 1)
"""


# Measured wall-clock heavy suites (seconds) so they always launch at t=0 on dedicated workers
# instead of trailing at the end because their source file size is small (e.g. test_hevc_main is 10 KB
# but runs 433s of HEVC reference/candidate transcodes).
LONG_POLE_PRIORITY = {
    "test_hevc_main": 500_000_000,
    "test_h264_entropy": 200_000_000,
    "test_inproc_transcode": 200_000_000,
    "test_lossless_codecs": 100_000_000,
    "test_av1_main": 80_000_000,
    "test_native_ffv1": 60_000_000,
    "test_phase3_to_7": 40_000_000,
    "test_h264_intra_transform": 30_000_000,
    "test_native_remux": 20_000_000,
}


def discover_modules(suite_dir: Path, package_prefix: str) -> list[tuple[str, Path]]:
    files = [p for p in suite_dir.glob("test_*.py") if p.is_file()]
    files.sort(key=lambda p: (-(LONG_POLE_PRIORITY.get(p.stem, 0) + p.stat().st_size), p.name))
    return [(f"{package_prefix}.{p.stem}" if package_prefix else p.stem, p) for p in files]


def run_one_module(mod_name: str, repo_root: str, suite_rel: str) -> dict:
    t0 = time.monotonic()
    suite_abs = str(Path(repo_root) / suite_rel)
    with tempfile.TemporaryDirectory(prefix=f"leanav-diff-{mod_name.rsplit('.', 1)[-1]}-") as tmpdir:
        env = os.environ.copy()
        existing_py = env.get("PYTHONPATH", "")
        py_parts = [suite_abs, repo_root] + ([existing_py] if existing_py else [])
        env["PYTHONPATH"] = os.pathsep.join(py_parts)
        env["TMPDIR"] = tmpdir
        proc = subprocess.run(
            [sys.executable, "-c", WORKER_SNIPPET, mod_name],
            cwd=repo_root,
            env=env,
            text=True,
            capture_output=True,
        )
    elapsed = round(time.monotonic() - t0, 2)
    summary = None
    for line in reversed(proc.stdout.splitlines()):
        line = line.strip()
        if line.startswith("{") and line.endswith("}"):
            try:
                summary = json.loads(line)
                break
            except json.JSONDecodeError:
                pass
    if summary is None:
        summary = {
            "module": mod_name,
            "tests_run": 0,
            "ok": False,
            "skipped": 0,
            "failures": 0,
            "errors": 1,
            "elapsed_s": elapsed,
        }
    summary["returncode"] = proc.returncode
    summary["stdout"] = proc.stdout
    summary["stderr"] = proc.stderr
    return summary


def run_suite(repo_root: Path, suite_rel: str, package_prefix: str, jobs: int) -> int:
    suite_dir = repo_root / suite_rel
    modules = discover_modules(suite_dir, package_prefix)
    if not modules:
        print(f"error: no test_*.py modules discovered in {suite_dir}", file=sys.stderr)
        return 1

    workers = max(1, min(jobs, len(modules)))
    print(
        f"Running {len(modules)} test modules across {workers} workers "
        f"(largest first: {', '.join(m for m, _ in modules[:4])}...)",
        flush=True,
    )
    t0 = time.monotonic()
    results: list[dict] = []
    failed: list[dict] = []

    with ProcessPoolExecutor(max_workers=workers) as pool:
        future_map = {
            pool.submit(run_one_module, mod_name, str(repo_root), suite_rel): mod_name
            for mod_name, _ in modules
        }
        for fut in as_completed(future_map):
            res = fut.result()
            results.append(res)
            ok = (
                res["returncode"] == 0
                and res.get("ok") is True
                and res.get("skipped", 0) == 0
                and res.get("tests_run", 0) > 0
            )
            status = "PASS" if ok else "FAIL"
            print(
                f"[{status}] {res['module']}: {res.get('tests_run', 0)} tests in {res.get('elapsed_s', 0):.2f}s "
                f"(skipped={res.get('skipped', 0)}, failures={res.get('failures', 0)}, errors={res.get('errors', 0)})",
                flush=True,
            )
            if not ok:
                failed.append(res)

    wall = round(time.monotonic() - t0, 2)
    total_tests = sum(int(r.get("tests_run", 0)) for r in results)
    total_skipped = sum(int(r.get("skipped", 0)) for r in results)
    print(
        f"Completed {len(results)} modules ({total_tests} tests, {total_skipped} skipped) in {wall:.2f}s wall clock.",
        flush=True,
    )

    if failed:
        for res in sorted(failed, key=lambda r: r["module"]):
            print(f"\n=== FAILURE OUTPUT: {res['module']} (rc={res['returncode']}) ===", file=sys.stderr)
            if res.get("stderr"):
                print(res["stderr"], file=sys.stderr)
            if res.get("stdout"):
                print(res["stdout"], file=sys.stderr)
        return 1
    return 0


def self_test() -> int:
    with tempfile.TemporaryDirectory(prefix="leanav-diff-selftest-") as tmp:
        root = Path(tmp)
        pkg = root / "tests" / "differential"
        pkg.mkdir(parents=True)
        (root / "tests" / "__init__.py").write_text("")
        (pkg / "__init__.py").write_text("")
        (pkg / "test_a.py").write_text(
            "import unittest\nSHARED_CONST = 42\nclass A(unittest.TestCase):\n    def test_ok(self):\n        self.assertEqual(2 + 2, 4)\n"
        )
        # Sibling bare import (`from test_a import ...`, used by test_stream_copy_fastpath.py) must work.
        (pkg / "test_b.py").write_text(
            "import unittest\nfrom test_a import SHARED_CONST\nclass B(unittest.TestCase):\n    def test_ok(self):\n        self.assertEqual(SHARED_CONST, 42)\n"
        )
        assert run_suite(root, "tests/differential", "tests.differential", 2) == 0

        # Skipped tests must fail closed (matching `not result.skipped`).
        (pkg / "test_skip.py").write_text(
            "import unittest\nclass S(unittest.TestCase):\n    @unittest.skip('nope')\n    def test_s(self):\n        pass\n"
        )
        assert run_suite(root, "tests/differential", "tests.differential", 2) == 1
        (pkg / "test_skip.py").unlink()

        # Empty test file (0 tests) must fail closed.
        (pkg / "test_empty.py").write_text("import unittest\n")
        assert run_suite(root, "tests/differential", "tests.differential", 2) == 1
    print("self-test ok")
    return 0


def main() -> int:
    default_jobs = int(os.environ.get("LEANAV_DIFF_JOBS") or os.cpu_count() or 4)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite-dir", default="tests/differential")
    parser.add_argument("--package", default="tests.differential")
    parser.add_argument("--jobs", type=int, default=default_jobs)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    repo_root = Path(__file__).resolve().parents[1]
    return run_suite(repo_root, args.suite_dir, args.package, args.jobs)


if __name__ == "__main__":
    sys.exit(main())
