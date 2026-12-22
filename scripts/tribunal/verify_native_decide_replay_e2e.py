#!/usr/bin/env -S python3 -I -S
"""Zero-mock live E2E verification harness for `native_decide` Tier-1 Replay
Receipts and Tier-2 Trace-Guided Kernel Replay discharging `Lean.ofReduceBool`
(beads fln-rc1218-bridge-program-gtxv.37 & .38).

Verifies live on compiled release `native-decide-replay-verify` over real pinned
`v4.36.0` `Init.Prelude.olean`:
1. 20/20 closed decidable propositions (Nat arithmetic, user defs, compound Bool)
   discharged via Crucible K1 with ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`
   axioms (`zero_axiom_theorems == 20`, `uses_of_reduce_bool == false`).
2. 20/20 canonical Tier-1 `NativeDecideTier1Receipt`s verified tamper-evident.
3. 4/4 negative controls rejected:
   - Mutated trace claiming `2 + 2 == 5` -> rejected by Crucible K1
   - Mutated trace claiming `ndDouble 6 == 13` -> rejected by Crucible K1
   - 1-byte tampered execution witness digest -> rejected
   - 1-byte tampered Tier-1 receipt -> rejected
4. `structure-guard --root . --as-of 2026-12-20T00:00:00Z` -> 0 finding(s).
"""

import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NDJSON_OUT = Path(os.environ.get("FLN_E2E_NDJSON", "/data/ssd/tmp/native_decide_replay_e2e.ndjson"))


def find_bin(name: str) -> Path:
    candidates = []
    if env_td := os.environ.get("CARGO_TARGET_DIR"):
        candidates.append(Path(env_td) / "release" / name)
    candidates.extend([
        Path("/data/ssd/build/fln-u-target/release") / name,
        Path("/data/ssd/build/cargo-target/release") / name,
        ROOT / "target" / "release" / name,
    ])
    for c in candidates:
        if c.is_file():
            return c
    raise FileNotFoundError(f"release binary `{name}` not found")


def main() -> int:
    rows = []
    all_ok = True

    def record(name: str, ok: bool, detail: dict):
        nonlocal all_ok
        if not ok:
            all_ok = False
        row = {"scenario": name, "ok": ok, **detail}
        rows.append(row)
        print(json.dumps(row))

    nd_bin = find_bin("native-decide-replay-verify")
    sg_bin = find_bin("structure-guard")

    t0 = time.monotonic()
    p = subprocess.run([str(nd_bin)], capture_output=True, text=True, timeout=120, check=False)
    ms = round((time.monotonic() - t0) * 1000.0, 2)
    res = json.loads(p.stdout.strip().splitlines()[-1]) if p.returncode == 0 else {"stderr": p.stderr[:400]}
    ok_nd = (
        p.returncode == 0
        and res.get("verdict") == "PASS"
        and res.get("discharged_theorems") == 20
        and res.get("uses_of_reduce_bool") is False
        and res.get("zero_axiom_theorems") == 20
        and res.get("mutated_arith_trace_rejected_by_k1") is True
        and res.get("mutated_delta_trace_rejected_by_k1") is True
        and res.get("tampered_witness_rejected") is True
        and res.get("tampered_tier1_receipt_rejected") is True
    )
    record("native_decide_tier1_tier2_replay", ok_nd, {
        "rc": p.returncode,
        "elapsed_ms": ms,
        "metrics": res,
        "stderr": p.stderr[:300],
    })

    p_sg = subprocess.run(
        [str(sg_bin), "--root", str(ROOT), "--as-of", "2026-12-20T00:00:00Z"],
        capture_output=True,
        text=True,
        check=False,
    )
    ok_sg = p_sg.returncode == 0 and "0 finding(s)" in (p_sg.stdout + p_sg.stderr)
    record("structure_guard", ok_sg, {
        "rc": p_sg.returncode,
        "summary": (p_sg.stdout + p_sg.stderr).strip().splitlines()[-1] if (p_sg.stdout + p_sg.stderr).strip() else "",
    })

    NDJSON_OUT.parent.mkdir(parents=True, exist_ok=True)
    with NDJSON_OUT.open("w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r) + "\n")

    print(json.dumps({"summary": "verify_native_decide_replay_e2e", "all_ok": all_ok, "ndjson": str(NDJSON_OUT)}))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
