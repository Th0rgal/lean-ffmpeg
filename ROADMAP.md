<!-- active-globs: LeanAV/HDR/**, LeanAV/*HighBitDepth* -->
# `lean-ffmpeg` Roadmap & Non-Overlapping Contribution Targets

_Layer 3 — Verified In-Process Multimedia Demux, Decode & Mux (`LeanAV`)_

This file maps **what is actively in flight** (so contributors do not collide with ongoing waves) and **self-contained targets that are safe to grab right now** via the fast-tracked `tier:mechanical-only` PR lane (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 1. Active Tracks (In-Flight — Avoid Overlapping Here)

PRs touching the active path globs below are automatically tagged `warn:active-overlap` by `.github/workflows/triage.yml`.

| Active Track | Active Path Globs | Current Scope |
| :--- | :--- | :--- |
| HDR & High-Bit-Depth Video Pipeline (`#2`) | `LeanAV/HDR/**`, `LeanAV/*HighBitDepth*` | 10/12-bit colour space & HDR container/codec verification |

---

## 2. Open & Safe-to-Grab Contribution Targets (`tier:mechanical-only`)

These targets sit outside `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml), so clean PRs get instant mechanical verification and fast-track review/merge:

| Target | Scope (Outside Protected Paths) | Local Verification | Win Metric |
| :--- | :--- | :--- | :--- |
| **Bitstream & container parser proof simplification** | `LeanAV/**` *(outside `LeanAV/Spec*`, `HDR/**`, and `c/**`)* | `turbo-lean cache pull && turbo-lean pr-verify` | Lower check heartbeats & net LOC (`0 sorryAx`) |
| **Malformed-container & truncated-frame conformance vectors** | `tests/**` | `turbo-lean pr-verify` | Total bounds-safe decoding across MP4, MOV, MPEG-TS, Ogg, FLAC, and PNG |
| **Pure Lean audio/video filter & mux allocation reductions** | `LeanAV/**` *(outside `Spec*` & `c/**`)* | `turbo-lean pr-verify` | Higher frame/packet throughput without expanding FFI surface |

### Claim Hygiene (No Permanent Locks)

- Comment on an existing issue (or open a short issue) linking your branch when starting a target.
- **Claims expire automatically after 7 days** without an open draft or ready PR so tasks never stay permanently locked.
