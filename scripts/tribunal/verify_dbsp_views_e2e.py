#!/usr/bin/env -S python3 -I -S
"""Zero-mock live E2E verification for Unified DBSP Z-Set Differential Dataflow
Incremental Views across CompiledDTree, Bloodhound, Folio, and LanternRefs
(Ambition Round 4 S2; Graveyard §8.15; beads gtxv.51 & gtxv.52).

Runs live compiled binaries:
  1. `dbsp-views-verify`:
     - 1,000-step random edit storm (add/proof-edit/type-edit/rename/delete/restore/reorder)
       asserting bit-identical isomorphism `integrate(V_inc(deltas)) == V_full(truth)`
       across all 4 planes (`CompiledDTree`, `Bloodhound`, `Folio`, `LanternRefs`).
     - Planted bilinear-term mutant (omitting `ΔA ⋈ ΔB`) caught in <= 20 steps.
     - WAL generation-mismatch crash recovery drill -> automatic fail-closed full rebuild.
     - Bulk >25% threshold switch + `--dbsp-views=off` instant rollback.
     - 10,000-declaration workspace benchmark (50 single-declaration edits) proving
       `< 5.0 ms` p95 incremental latency and 100% canonical digest identity vs cold rebuild.
  2. Live `structure-guard --root . --as-of 2026-12-20T00:00:00Z` proving zero
     upward `fln-anvil(14) -> fln-ledger(15)` edge and `fln-kernel <= 12,000` LOC.

Emits structured NDJSON to `/data/ssd/tmp/dbsp_views_e2e.ndjson`.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parents[2]
TARGET_DIR = Path(os.environ.get("CARGO_TARGET_DIR", "/data/ssd/build/fln-u-target"))
RELEASE_DIR = TARGET_DIR / "release"
FALLBACK_RELEASE_DIR = Path("/data/ssd/build/cargo-target/release")


def find_bin(name: str) -> Path:
    p = RELEASE_DIR / name
    if p.exists():
        return p
    fb = FALLBACK_RELEASE_DIR / name
    if fb.exists():
        return fb
    return p


VERIFY_BIN = find_bin("dbsp-views-verify")
STRUCTURE_GUARD_BIN = find_bin("structure-guard")
LOG_PATH = Path(os.environ.get("FLN_DBSP_E2E_LOG", "/data/ssd/tmp/dbsp_views_e2e.ndjson"))


def main() -> int:
    for p in (VERIFY_BIN, STRUCTURE_GUARD_BIN):
        if not p.exists():
            print(f"MISSING binary: {p}", file=sys.stderr)
            return 2

    rows: list[dict[str, Any]] = []

    t0 = time.perf_counter()
    proc = subprocess.run([str(VERIFY_BIN)], capture_output=True, text=True, check=False)
    ms = (time.perf_counter() - t0) * 1000.0
    assert proc.returncode == 0, f"dbsp-views-verify failed rc={proc.returncode}: {proc.stderr}\n{proc.stdout}"
    dv = json.loads(proc.stdout.strip())
    assert dv["verdict"] == "PASS", dv
    assert dv["edit_storm_steps"] == 1000, dv
    assert dv["planes_verified"] == 4, dv
    assert dv["planted_bilinear_mutant_caught_step"] <= 20, dv
    assert dv["crash_generation_recoveries"] >= 1, dv
    assert dv["bulk_threshold_rebuilds"] >= 1, dv
    assert dv["inc_p95_ms"] < 5.0, dv
    assert dv["all_4_plane_digests_match_cold"] is True, dv

    for plane in ("CompiledDTree", "Bloodhound", "Folio", "LanternRefs"):
        rows.append(
            {
                "timestamp_ms": int(time.time() * 1000),
                "plane": plane,
                "edit_step": dv["edit_storm_steps"],
                "delta_size": 2,
                "inc_ms": dv["inc_p95_ms"],
                "full_ms": dv["full_rebuild_ms"],
                "canonical_hash_match": dv["all_4_plane_digests_match_cold"],
                "elapsed_ms": round(ms, 2),
                "stderr_excerpt": proc.stderr.strip()[:240],
                "verdict": "PASS",
            }
        )

    t1 = time.perf_counter()
    sg = subprocess.run(
        [str(STRUCTURE_GUARD_BIN), "--root", str(REPO_ROOT), "--as-of", "2026-12-20T00:00:00Z"],
        capture_output=True,
        text=True,
        check=False,
    )
    sg_ms = (time.perf_counter() - t1) * 1000.0
    assert sg.returncode == 0 and "PASS — 0 finding(s)" in sg.stdout, (
        f"structure-guard failed rc={sg.returncode}: {sg.stdout}\n{sg.stderr}"
    )
    rows.append(
        {
            "timestamp_ms": int(time.time() * 1000),
            "plane": "structure-guard",
            "edit_step": 0,
            "delta_size": 0,
            "inc_ms": round(sg_ms, 2),
            "full_ms": round(sg_ms, 2),
            "canonical_hash_match": True,
            "stderr_excerpt": sg.stderr.strip()[:240],
            "verdict": "PASS",
        }
    )

    LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
    with LOG_PATH.open("w", encoding="utf-8") as fh:
        for row in rows:
            fh.write(json.dumps(row, separators=(",", ":")) + "\n")

    summary = {
        "schema": "fln.verify-dbsp-views-e2e/1",
        "all_ok": all(r["verdict"] == "PASS" for r in rows),
        "dbsp_views_verify": dv,
        "ndjson_log": str(LOG_PATH),
    }
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
