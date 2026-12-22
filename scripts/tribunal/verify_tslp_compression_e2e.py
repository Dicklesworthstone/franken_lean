#!/usr/bin/env -S python3 -I -S
"""Zero-mock live E2E verification for MDL RePair-on-DAG TSLP Proof-Term
Compression & Independent Grammar-Space Checking (Breakthrough T1; beads gtxv.53 & gtxv.54).

Runs live compiled binaries:
  1. `tslp-verify`:
     - >= 5,000 real `Init`/`Std` `.olean` `Expr`s decoded from pinned Reference
       `.olean` files on disk, compressed via `fln_core::tslp`, lossless round-trip
       `expand(tslp(e)) == e`, encoded to `FLNTSLP1`, and independently decoded +
       grammar-space verified in `fln_checker::tslp_wire::WireTslpTable`!
     - Adversarial attacks: cyclic grammar refused, 2^60 exponential bomb refused
       in `< 5 ms` (0 OOM), forged production type memo rejected by `fln-checker`.
     - Non-positive MDL gain (`ΔL <= 0`) raw fallback + `--tslp=off` rollback.
     - Proof-heavy DAGs: `>= 4x` compression ratio, `InfoBudget` Galaxy-Brain card,
       and 100% Crucible K1 + independent `fln-checker` verdict parity.
  2. Live `structure-guard --root . --as-of 2026-12-20T00:00:00Z` proving
     `FLN-STRUCT-037` (`fln-checker` independence: zero `fln-core` prod imports,
     zero banned `read_body`/`from_canonical_bytes` references), `FLN-STRUCT-038`
     (zero direct `Environment::add_decl`), `FLN-STRUCT-042`, and `fln-kernel <= 12,000` LOC!

Emits structured NDJSON to `/data/ssd/tmp/tslp_compression_e2e.ndjson`.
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


VERIFY_BIN = find_bin("tslp-verify")
STRUCTURE_GUARD_BIN = find_bin("structure-guard")
LOG_PATH = Path(os.environ.get("FLN_TSLP_E2E_LOG", "/data/ssd/tmp/tslp_compression_e2e.ndjson"))


def main() -> int:
    for p in (VERIFY_BIN, STRUCTURE_GUARD_BIN):
        if not p.exists():
            print(f"MISSING binary: {p}", file=sys.stderr)
            return 2

    rows: list[dict[str, Any]] = []

    t0 = time.perf_counter()
    proc = subprocess.run([str(VERIFY_BIN)], capture_output=True, text=True, check=False)
    ms = (time.perf_counter() - t0) * 1000.0
    assert proc.returncode == 0, f"tslp-verify failed rc={proc.returncode}: {proc.stderr}\n{proc.stdout}"
    tv = json.loads(proc.stdout.strip())
    assert tv["verdict"] == "PASS", tv
    assert tv["real_olean_exprs_roundtripped"] >= 5000, tv
    assert tv["cyclic_grammar_refused"] is True, tv
    assert tv["fib_2_60_bomb_refused_ms"] < 5.0, tv
    assert tv["forged_production_memo_rejected"] is True, tv
    assert tv["mdl_gate_and_rollback_ok"] is True, tv
    assert tv["proof_heavy_ratio_x"] >= 4.0, tv
    assert tv["k1_and_independent_checker_parity"] is True, tv

    saved_bits = max(0, (tv["proof_heavy_raw_bytes"] - tv["proof_heavy_tslp_bytes"]) * 8)
    rows.append(
        {
            "timestamp_ms": int(time.time() * 1000),
            "module": "Init+Std(5000_real_exprs)+ProofHeavyDAGs",
            "raw_bytes": tv["proof_heavy_raw_bytes"],
            "tslp_bytes": tv["proof_heavy_tslp_bytes"],
            "ratio": tv["proof_heavy_ratio_x"],
            "entropy_bits": saved_bits,
            "expanded_check_ms": tv["expanded_k1_check_ms"],
            "tslp_check_ms": tv["tslp_grammar_check_ms"],
            "verdict_match": tv["k1_and_independent_checker_parity"],
            "elapsed_ms": round(ms, 2),
            "stderr_excerpt": proc.stderr.strip()[:240],
            "verdict": "PASS",
            "detail": tv,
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
            "module": "structure-guard(FLN-STRUCT-037+038+042)",
            "raw_bytes": 0,
            "tslp_bytes": 0,
            "ratio": 1.0,
            "entropy_bits": 0,
            "expanded_check_ms": round(sg_ms, 2),
            "tslp_check_ms": round(sg_ms, 2),
            "verdict_match": True,
            "stderr_excerpt": sg.stderr.strip()[:240],
            "verdict": "PASS",
        }
    )

    LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
    with LOG_PATH.open("w", encoding="utf-8") as fh:
        for row in rows:
            fh.write(json.dumps(row, separators=(",", ":")) + "\n")

    summary = {
        "schema": "fln.verify-tslp-compression-e2e/1",
        "all_ok": all(r["verdict"] == "PASS" for r in rows),
        "tslp_verify": tv,
        "ndjson_log": str(LOG_PATH),
    }
    print(json.dumps(summary, indent=2))
    return 0 if summary["all_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
