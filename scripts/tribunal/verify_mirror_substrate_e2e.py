#!/usr/bin/env -S python3 -I -S
"""Zero-mock live E2E verification harness for the Native Mirror Keystone
Substrate (Bet B2 + Ambition Round 4 S7; beads gtxv.19 & gtxv.20).

Verifies:
1. Compiled release `mirror-bridge-verify` binary executing live:
   - 1,000 branching/backtracking Conchon-Filliâtre PersistentUnionFind + ElabTxn forks (0 leaks)
   - Capability & region lifetime fence (`RegionExpired`, `CapabilityDenied`, zero unsafe/UB)
   - 100K-node `LazyExprHandle` (<=16B) across membrane 1,000x with 0 eager materializations
   - FL-INV-02 `addDecl` laundering attack rejected by Crucible K1
   - 10,000-deep stack-total trampolined algebraic effects on explicit 2 MiB OS thread stack
   - Static IFC non-interference (`Public <= Workspace <= Secret`) blocking `Secret` in `--pure-elab`
2. Structural guard (`structure-guard --root . --as-of 2026-12-20T00:00:00Z`) = 0 findings
3. Release binary D8 check: zero `ORACLE_FALLBACK` symbol leakage in compiled `mirror-bridge-verify`
"""

import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NDJSON_OUT = Path(os.environ.get("FLN_E2E_NDJSON", "/data/ssd/tmp/mirror_substrate_e2e.ndjson"))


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
    raise FileNotFoundError(f"release binary `{name}` not found in {[str(c) for c in candidates]}")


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

    # 1. Run compiled zero-mock mirror-bridge-verify binary
    bin_path = find_bin("mirror-bridge-verify")
    t0 = time.monotonic()
    p = subprocess.run([str(bin_path)], capture_output=True, text=True, check=False)
    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 2)
    parsed = {}
    if p.returncode == 0:
        try:
            parsed = json.loads(p.stdout.strip().splitlines()[-1])
        except Exception as e:
            parsed = {"parse_error": str(e), "raw_stdout": p.stdout[:400]}
    ok_bridge = (
        p.returncode == 0
        and parsed.get("verdict") == "PASS"
        and parsed.get("persistent_uf_forks_verified") == 1000
        and parsed.get("leaked_assignments") == 0
        and parsed.get("lazy_expr_handle_bytes", 99) <= 16
        and parsed.get("eager_materializations_on_100k_expr") == 0
        and parsed.get("expired_handle_refused") is True
        and parsed.get("add_decl_laundering_rejected_by_k1") is True
        and parsed.get("max_continuation_depth", 0) >= 10000
        and parsed.get("thread_stack_mib") == 2
        and parsed.get("ifc_denials", 0) >= 2
    )
    record("mirror_bridge_verify", ok_bridge, {
        "bin": str(bin_path),
        "rc": p.returncode,
        "elapsed_ms": elapsed_ms,
        "metrics": parsed,
        "stderr": p.stderr[:400] if p.stderr else "",
    })

    # 2. Release D8 hygiene: zero ORACLE_FALLBACK markers in mirror-bridge-verify binary
    raw_bytes = bin_path.read_bytes()
    has_oracle_fallback = b"ORACLE_FALLBACK" in raw_bytes
    record("release_no_oracle_fallback", not has_oracle_fallback, {
        "bin": str(bin_path),
        "oracle_fallback_present": has_oracle_fallback,
    })

    # 3. Structure guard check (0 findings)
    sg_bin = find_bin("structure-guard")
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

    print(json.dumps({"summary": "verify_mirror_substrate_e2e", "all_ok": all_ok, "ndjson": str(NDJSON_OUT)}))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
