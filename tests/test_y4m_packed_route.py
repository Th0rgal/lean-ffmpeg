"""YUV4MPEG2 (`.y4m`) demux/mux and the packed LNIR scale + tonemap + BT.709 route.

Every invocation runs with PATH=/nonexistent, so no external ffmpeg can be reached.
The packed route (`-vf`) is checked byte-for-byte against the general `LavfiGraph`
route (`-filter_complex`), and malformed or out-of-scope `.y4m` inputs must fail closed
without leaving an output file.
"""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BINARY = Path(os.environ.get("LFFMPEG_BINARY", str(ROOT / ".lake/build/bin/lffmpeg")))
ISOLATED = {"PATH": "/nonexistent"}
HDR_VF = "scale={w}:{h},tonemap=reinhard,colorspace=bt709"


def frame_planes(w, h, k):
    y = bytes(((x * 7 + r * 3 + k * 11) ^ (x * r)) & 255 for r in range(h) for x in range(w))
    u = bytes((x * 5 + r + k) & 255 for r in range(h // 2) for x in range(w // 2))
    v = bytes((255 - x * 3 + r * 2 + k) & 255 for r in range(h // 2) for x in range(w // 2))
    return y + u + v


def write_y4m(path, w, h, frames, chroma="C420jpeg", extra=""):
    with open(path, "wb") as f:
        f.write(f"YUV4MPEG2 W{w} H{h} F30000:1001 Ip A1:1 {chroma}{extra}\n".encode())
        for k in range(frames):
            f.write(b"FRAME\n")
            f.write(frame_planes(w, h, k))


def parse_y4m(data):
    nl = data.index(b"\n")
    header = data[:nl].decode()
    w = int(next(t[1:] for t in header.split() if t.startswith("W")))
    h = int(next(t[1:] for t in header.split() if t.startswith("H")))
    fb = w * h * 3 // 2
    pos, frames = nl + 1, []
    while pos < len(data):
        assert data[pos:pos + 6] == b"FRAME\n", pos
        frames.append(data[pos + 6:pos + 6 + fb])
        pos += 6 + fb
    return header, frames


def run(args):
    return subprocess.run([str(BINARY), *args], capture_output=True, timeout=120, env=ISOLATED)


class Y4mPackedRoute(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not BINARY.is_file():
            raise unittest.SkipTest("lffmpeg binary is unavailable")
        cls.tmp = tempfile.TemporaryDirectory(prefix="lffmpeg-y4m-")
        cls.dir = Path(cls.tmp.name)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def ok(self, args):
        res = run(["-json", *args])
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        return json.loads(res.stdout.decode().strip().splitlines()[-1])

    def test_packed_route_matches_graph_route(self):
        src = self.dir / "in.y4m"
        write_y4m(src, 48, 36, 3)
        for dw, dh in ((24, 18), (16, 12), (32, 24)):
            for vf in (f"scale={dw}:{dh}", HDR_VF.format(w=dw, h=dh), f"scale={dw}:{dh},colorspace=bt709,tonemap"):
                with self.subTest(vf=vf):
                    fast, graph = self.dir / "fast.y4m", self.dir / "graph.y4m"
                    j1 = self.ok(["-y", "-i", str(src), "-vf", vf, str(fast)])
                    j2 = self.ok(["-y", "-i", str(src), "-filter_complex", f"[0:v]{vf}[o]", "-map", "[o]", str(graph)])
                    self.assertEqual(j1["route"], "packed_lnir")
                    self.assertEqual(j2["route"], "media_graph")
                    self.assertEqual(fast.read_bytes(), graph.read_bytes())
                    header, frames = parse_y4m(fast.read_bytes())
                    self.assertEqual(header, f"YUV4MPEG2 W{dw} H{dh} F30000:1001 Ip A0:0 C420mpeg2")
                    self.assertEqual(len(frames), 3)

    def test_hdr_route_luma_and_chroma_match_verified_pq_reinhard_kernels(self):
        def tonemap_pq_u8(b):
            v = b << 2
            if v <= 64:
                return 16
            if v >= 717:
                return 235
            if v < 256:
                x = v - 64
                val = 1372392461 + 224833970 * x + 145227 * x * x + 1265 * x * x * x
            elif v < 512:
                x = v - 256
                val = (58923248670 + 386541307 * x + 1064769 * x * x) - 2531 * x * x * x
            else:
                x = v - 512
                val = (184960219615 + 440414845 * x + 1060 * x * x * x) - 1173689 * x * x
            return 16 + min(219, val >> 30)

        def clip(n):
            return max(0, min(255, n))

        src, out = self.dir / "hdr.y4m", self.dir / "hdr_out.y4m"
        write_y4m(src, 32, 16, 2)
        self.ok(["-y", "-i", str(src), "-vf", HDR_VF.format(w=16, h=8), str(out)])
        _, frames = parse_y4m(out.read_bytes())
        for k, frame in enumerate(frames):
            raw = frame_planes(32, 16, k)
            y = raw[:32 * 16]
            u = raw[32 * 16:32 * 16 + 16 * 8]
            v = raw[32 * 16 + 16 * 8:]
            for r in range(8):
                for c in range(16):
                    s = y[(2 * r) * 32 + 2 * c] + y[(2 * r) * 32 + 2 * c + 1] + \
                        y[(2 * r + 1) * 32 + 2 * c] + y[(2 * r + 1) * 32 + 2 * c + 1]
                    self.assertEqual(frame[r * 16 + c], tonemap_pq_u8((s + 2) >> 2), (k, r, c))
            uv = frame[16 * 8:]
            self.assertEqual(len(uv), 2 * 8 * 4)
            out_u, out_v = uv[:32], uv[32:]
            for r in range(4):
                for c in range(8):
                    su = (u[(2 * r) * 16 + 2 * c] + u[(2 * r) * 16 + 2 * c + 1] +
                          u[(2 * r + 1) * 16 + 2 * c] + u[(2 * r + 1) * 16 + 2 * c + 1] + 2) >> 2
                    sv = (v[(2 * r) * 16 + 2 * c] + v[(2 * r) * 16 + 2 * c + 1] +
                          v[(2 * r + 1) * 16 + 2 * c] + v[(2 * r + 1) * 16 + 2 * c + 1] + 2) >> 2
                    eu = clip(128 + ((2341 * (su - 128) + 330 * (sv - 128) + 512) >> 10))
                    ev = clip(128 + ((30 * (su - 128) + 2743 * (sv - 128) + 512) >> 10))
                    self.assertEqual(out_u[r * 8 + c], eu, (k, r, c, "u"))
                    self.assertEqual(out_v[r * 8 + c], ev, (k, r, c, "v"))

    def test_rawvideo_to_y4m_and_frame_limit(self):
        src, out = self.dir / "in.yuv", self.dir / "raw_out.y4m"
        src.write_bytes(b"".join(frame_planes(48, 36, k) for k in range(4)))
        j = self.ok(["-y", "-f", "rawvideo", "-s", "48x36", "-i", str(src), "-frames:v", "2",
                     "-vf", HDR_VF.format(w=24, h=18), str(out)])
        self.assertEqual((j["width"], j["height"], j["frames"]), (24, 18, 2))
        header, frames = parse_y4m(out.read_bytes())
        self.assertTrue(header.startswith("YUV4MPEG2 W24 H18 F25:1"))
        self.assertEqual(len(frames), 2)

    def test_y4m_round_trip_through_general_graph(self):
        src, out = self.dir / "rt.y4m", self.dir / "rt_out.yuv"
        write_y4m(src, 20, 10, 2)
        j = self.ok(["-y", "-i", str(src), "-vf", "hflip,hflip", "-f", "rawvideo", str(out)])
        self.assertEqual(j["route"], "media_graph")
        self.assertEqual(out.read_bytes(), frame_planes(20, 10, 0) + frame_planes(20, 10, 1))

    def test_out_of_scope_y4m_fails_closed(self):
        cases = {
            "c422": ("C422", ""),
            "c444": ("C444", ""),
            "c420p10": ("C420p10", ""),
            "mono": ("Cmono", ""),
            "interlaced": ("C420jpeg", " It"),
        }
        for name, (chroma, extra) in cases.items():
            with self.subTest(name=name):
                src, out = self.dir / f"{name}.y4m", self.dir / f"{name}_out.y4m"
                hdr = f"YUV4MPEG2 W16 H8 F25:1 {chroma}{extra or ' Ip'}\n"
                src.write_bytes(hdr.encode() + b"FRAME\n" + bytes(16 * 8 * 3))
                res = run(["-y", "-i", str(src), "-vf", "scale=8:4,tonemap=reinhard,colorspace=bt709", str(out)])
                self.assertNotEqual(res.returncode, 0, name)
                self.assertFalse(out.exists(), name)

    def test_truncated_y4m_fails_closed(self):
        src, out = self.dir / "trunc.y4m", self.dir / "trunc_out.y4m"
        write_y4m(src, 16, 8, 2)
        src.write_bytes(src.read_bytes()[:-5])
        res = run(["-y", "-i", str(src), "-vf", "scale=8:4", str(out)])
        self.assertNotEqual(res.returncode, 0)
        self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
