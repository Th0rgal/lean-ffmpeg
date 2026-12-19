"""BSF name/token grammar and fail-closed zero-delegation checks."""
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BINARY = Path(os.environ.get("LFFMPEG_BINARY", str(ROOT / ".lake/build/bin/lffmpeg")))
VECTORS = json.loads((ROOT / "tests/vectors/bsf_routing.json").read_text())
FLAGS = ("-bsf", "-bsf:v", "-bsf:a", "-bsf:s", "-vbsf", "-absf", "-sbsf")


class BsfRoutingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not BINARY.is_file() or not os.access(BINARY, os.X_OK):
            raise AssertionError(f"reviewed executable required: {BINARY}")

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.source = self.root / "input with spaces.mp4"
        self.source.write_bytes(b"routing placeholder; not media")
        self.output = self.root / "output with spaces.nut"
        self.log = self.root / "argv.json"
        shim = self.root / "ffmpeg"
        shim.write_text(
            f"#!{sys.executable}\n"
            "import json, os, sys\n"
            "with open(os.environ['BSF_ROUTING_LOG'], 'w') as stream:\n"
            "    json.dump(sys.argv[1:], stream)\n"
            "sys.exit(0)\n"
        )
        shim.chmod(0o755)
        self.env = dict(os.environ, PATH="/nonexistent",
                        BSF_ROUTING_LOG=str(self.log))

    def arguments(self, value, flag="-bsf:v", before_input=False):
        option = [flag, value]
        tail = ["-c", "copy", str(self.output)]
        return (option + ["-i", str(self.source)] + tail if before_input else
                ["-i", str(self.source)] + option + tail)

    def plan(self, args):
        result = subprocess.run([str(BINARY), "plan", *args], capture_output=True,
                                text=True, timeout=10, env=self.env)
        return result, json.loads(result.stdout)

    def invoke(self, args):
        self.log.unlink(missing_ok=True)
        argv = ["-nostdin", "-y", "-v", "error", *args]
        result = subprocess.run([str(BINARY), *argv], capture_output=True,
                                text=True, timeout=10, env=self.env)
        return result, argv

    def assert_parsed_unsupported_fail_closed(self, args):
        result, plan = self.plan(args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertEqual(plan["error_count"], 0)
        self.assertFalse(plan["ok"])
        self.assertEqual(plan["backend"]["tier"], "unsupported")
        self.assertFalse(plan["backend"]["delegated_container"])
        self.assertFalse(plan["backend"]["fallback_allowed"])
        actual, _ = self.invoke(args)
        self.assertNotEqual(actual.returncode, 0)
        self.assertFalse(self.log.exists())
        self.assertFalse(self.output.exists())

    def assert_rejected(self, args, reason=None):
        result, plan = self.plan(args)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(plan["backend"]["tier"], "unsupported")
        self.assertFalse(plan["backend"]["delegated_container"])
        if reason:
            self.assertIn(reason, plan["backend"]["reasons"])
        else:
            self.assertGreater(plan["error_count"], 0)
        actual, _ = self.invoke(args)
        self.assertNotEqual(actual.returncode, 0)
        self.assertFalse(self.log.exists())
        self.assertFalse(self.output.exists())

    def test_pure_token_and_name_gate_regressions(self):
        child = subprocess.Popen(
            ["lean", "--run", "tests/bsf_chain.lean"],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, start_new_session=True,
            env={**os.environ, "LEAN_PATH": ".lake/build/lib/lean:.lake/packages/lean-sys/.lake/build/lib/lean"},
        )
        try:
            stdout, stderr = child.communicate(timeout=60)
        except BaseException:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.communicate()
            raise
        self.assertEqual(child.returncode, 0, stdout + stderr)

    def test_upstream_lexical_edge_vectors(self):
        self.assertEqual(len(VECTORS["gate_vectors"]), 32)
        for vector in VECTORS["gate_vectors"]:
            with self.subTest(value=vector["value"], accepted=vector["accepted"]):
                args = self.arguments(vector["value"])
                if vector["accepted"]:
                    self.assert_parsed_unsupported_fail_closed(args)
                else:
                    self.assert_rejected(args)

    def test_actual_escaped_setts_and_trim_values_parse_and_fail_closed(self):
        self.assertEqual(len(VECTORS["escaped_fate_values"]), 10)
        for vector in VECTORS["escaped_fate_values"]:
            for before_input in (True, False):
                with self.subTest(target=vector["target"], before_input=before_input):
                    self.assert_parsed_unsupported_fail_closed(
                        self.arguments(vector["value"], vector["flag"], before_input))

    def test_existing_bsf_flags_and_aliases_use_same_gate(self):
        value = r"setts=ts=if(eq(N\,0)\,PTS\,DTS),trim=end=5"
        for flag in FLAGS:
            for before_input in (True, False):
                with self.subTest(flag=flag, before_input=before_input):
                    self.assert_parsed_unsupported_fail_closed(
                        self.arguments(value, flag, before_input))
                    self.assert_rejected(self.arguments("null,,trim", flag, before_input))

    def test_five_evidenced_public_names_parse_and_fail_closed(self):
        for name in VECTORS["new_names"]:
            for value in (name, "'" + name + "'", "==" + name):
                with self.subTest(value=value):
                    self.assert_parsed_unsupported_fail_closed(self.arguments(value))
            with self.subTest(uppercase=name.upper()):
                self.assert_rejected(self.arguments(name.upper()))

    def test_unknown_names_do_not_bypass_gate_through_quotes_or_escapes(self):
        for value in ("unknown_bsf", "'unknown_bsf'", r"unknown\_bsf", "==unknown_bsf",
                      "null,unknown_bsf", "'source'", "sink", "null,,", "=", "==="):
            with self.subTest(value=value):
                self.assert_rejected(self.arguments(value))

    def test_repeated_options_parse_and_fail_closed(self):
        first = r"setts=ts=if(eq(N\,0)\,PTS\,DTS)"
        args = ["-bsf:v", first, "-i", str(self.source), "-bsf:a", "'trim'=end=5",
                "-bsf:v", "null,", "-c", "copy", str(self.output)]
        self.assert_parsed_unsupported_fail_closed(args)

    def test_malformed_option_parameters_parse_token_and_fail_closed(self):
        for value in ("setts=ts=(", "jpegapp=sidecar=not_hex", "trim=unknown_option=1"):
            with self.subTest(value=value):
                self.assert_parsed_unsupported_fail_closed(self.arguments(value))

    def test_option_values_are_not_evaluated_by_a_shell(self):
        marker = self.root / "shell-marker"
        for value in (f"setts=ts=$(touch {marker})", f"setts=ts=`touch {marker}`",
                      f"setts=ts=PTS;touch {marker}"):
            with self.subTest(value=value):
                self.assert_parsed_unsupported_fail_closed(self.arguments(value))
                self.assertFalse(marker.exists())

    def test_missing_value_and_unknown_flags_remain_rejected(self):
        self.assert_rejected(["-i", str(self.source), str(self.output), "-bsf:v"])
        for option in (["-bsf:v", "unknown_bsf"], ["-unknown_bsf_flag", "1"]):
            with self.subTest(option=option):
                self.assert_rejected(["-i", str(self.source), *option, str(self.output)])
        for option in (["-xerror"], ["-stream_loop", "2"], ["-c:v", "apv"], ["-f", "apv"]):
            with self.subTest(option=option):
                result, plan = self.plan(["-i", str(self.source), "-bsf:v", "trim=end=5",
                                          *option, str(self.output)])
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertEqual(plan["error_count"], 0)
                self.assertEqual(plan["backend"]["tier"], "unsupported")
                self.assertFalse(plan["backend"]["delegated_container"])

    def test_path_and_protocol_security_is_unchanged(self):
        self.assert_rejected(["-i", str(self.source), "-bsf:v", "'trim'=end=5",
                              "concat:first.mp4|second.mp4"],
                             "unsafe_protocol_or_path_traversal")
        for unsafe in ("concat:first.mp4|../second.mp4", "concat:single.mp4",
                       "concat:http://invalid.example/a.mp4|b.mp4",
                       "https://invalid.example/input.mp4",
                       "file:input.mp4", "pipe:0", "/proc/self/mem", "media/../outside.mp4"):
            for position in ("input", "output"):
                with self.subTest(unsafe=unsafe, position=position):
                    args = (["-i", unsafe, "-bsf:v", "'trim'=end=5", str(self.output)]
                            if position == "input" else
                            ["-i", str(self.source), "-bsf:v", "'trim'=end=5", unsafe])
                    self.assert_rejected(args, "unsafe_protocol_or_path_traversal")


if __name__ == "__main__":
    unittest.main()
