#!/usr/bin/env -S python3 -I -S
"""Zero-mock live E2E verification harness for Bet B1 + B4:
Provenance Semirings, LVars Speculative Parallelism, Perturbation Demotion,
and live `fln build explain --ledger` backed by `fln_ledger::LedgerGraph`
(beads fln-rc1218-bridge-program-gtxv.25 & .26).

Verifies live on compiled release `ledger-semiring-verify`, `lake`, and `fln`:
1. `ledger-semiring-verify`:
   - Provenance Semiring LVars speculative waves + {1, 8, 32}-thread FL-INV-01 determinism
   - Exact B1<->B4 weld: proof-body early cutoff (1/7 rebuilt, 6 bypassed), interface true-cone
     (3/7 rebuilt, 4 bypassed), and perturbation-test fail-closed demotion to Top_opaque!
2. Live 3-module Lean package (`Pkg.Base -> Pkg.Mid -> Pkg.Top`):
   - Built via live `lake build +Pkg.Top:olean`
   - Default `fln build explain --json` (without `--ledger`) stays 100% backward compatible (`unavailable`)
   - Comment-only edit to `Pkg/Base.lean`: Reference file-cone says `rebuild`, while
     `fln build explain --ledger --json` says `early-cutoff` (0 semantic changes, all decls bypassed!)
   - Proof-body-only edit to `Pkg.Base.thmA`: Reference file-cone says `rebuild` all 3 modules,
     while `fln build explain --ledger --json` says `early-cutoff` (stops at `thmA`, bypasses `Mid` + `Top`!)
   - Interface/type edit to `Pkg.Base.thmA`: `fln build explain --ledger --json` says `true-cone-rebuild`
     rebuilding ONLY `{thmA, usesA}` and bypassing `{defB, usesB}`!
3. `structure-guard --root . --as-of 2026-12-20T00:00:00Z` -> 0 finding(s).
"""

import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NDJSON_OUT = Path(os.environ.get("FLN_E2E_NDJSON", "/data/ssd/tmp/ledger_explain_semiring_e2e.ndjson"))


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


def run_cmd(args: list[str], cwd: Path | None = None) -> tuple[int, str, str, float]:
    t0 = time.monotonic()
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, check=False)
    return p.returncode, p.stdout, p.stderr, round((time.monotonic() - t0) * 1000.0, 2)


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

    sem_bin = find_bin("ledger-semiring-verify")
    lake_bin = find_bin("lake")
    fln_bin = find_bin("fln")
    sg_bin = find_bin("structure-guard")

    # 1. Run compiled zero-mock ledger-semiring-verify
    rc_s, out_s, err_s, ms_s = run_cmd([str(sem_bin)])
    sj = json.loads(out_s.strip().splitlines()[-1]) if rc_s == 0 else {}
    ok_sem = (
        rc_s == 0
        and sj.get("verdict") == "PASS"
        and sj.get("parallel_1_8_32_deterministic") is True
        and sj.get("proof_body_early_cutoff_ok") is True
        and sj.get("true_cone_bypass_ok") is True
        and sj.get("perturbation_demoted_to_top_opaque") is True
        and sj.get("barrier_inserted") is True
    )
    record("ledger_provenance_semiring_lvars_verify", ok_sem, {
        "rc": rc_s,
        "elapsed_ms": ms_s,
        "metrics": sj,
        "stderr": err_s[:300],
    })

    # 2. Live 3-module Lean package with `lake build` + `fln build explain --ledger --json`!
    with tempfile.TemporaryDirectory(prefix="fln_ledger_explain_") as tmp_s:
        pkg = Path(tmp_s)
        (pkg / "lakefile.toml").write_text(
            'name = "pkg"\n'
            'defaultTargets = ["Pkg"]\n'
            '[[lean_lib]]\n'
            'name = "Pkg"\n',
            encoding="utf-8",
        )
        (pkg / "Pkg").mkdir()
        base_lean = pkg / "Pkg" / "Base.lean"
        mid_lean = pkg / "Pkg" / "Mid.lean"
        top_lean = pkg / "Pkg" / "Top.lean"

        base_v1 = (
            "prelude\n"
            "axiom P : Prop\n"
            "axiom Q : Prop\n"
            "axiom hp1 : P\n"
            "axiom hp2 : P\n"
            "axiom hq1 : Q\n"
            "theorem thmA : P := hp1\n"
            "def defB : Prop := Q\n"
        )
        mid_src = (
            "prelude\n"
            "import Pkg.Base\n"
            "theorem usesA : P := thmA\n"
            "def usesB : Prop := defB\n"
        )
        top_src = (
            "prelude\n"
            "import Pkg.Mid\n"
            "theorem topA : P := usesA\n"
            "def topB : Prop := usesB\n"
        )
        base_lean.write_text(base_v1, encoding="utf-8")
        mid_lean.write_text(mid_src, encoding="utf-8")
        top_lean.write_text(top_src, encoding="utf-8")

        rc_b, out_b, err_b, ms_b = run_cmd([str(lake_bin), "build", "+Pkg.Top:olean"], cwd=pkg)
        record("lake_build_3_module_pkg", rc_b == 0, {
            "rc": rc_b,
            "elapsed_ms": ms_b,
            "stdout": out_b[:200],
            "stderr": err_b[:300],
        })

        # 2a. Default `fln build explain --json` (no --ledger) stays backward compatible (`unavailable`)
        rc_d, out_d, err_d, _ = run_cmd([str(fln_bin), "build", "explain", "--dir", str(pkg), "--json"])
        dj = json.loads(out_d) if rc_d == 0 else {}
        record("build_explain_default_compat", rc_d == 0 and dj.get("native_decision") == "unavailable", {
            "rc": rc_d,
            "reference_decision": dj.get("reference_decision"),
            "native_decision": dj.get("native_decision"),
        })

        # 2b. Comment-only edit to Base.lean -> Reference says `rebuild`, Ledger says `early-cutoff` (0 decls rebuilt!)
        base_lean.write_text(base_v1 + "-- harmless comment edit\n", encoding="utf-8")
        rc_c, out_c, err_c, ms_c = run_cmd([
            str(fln_bin), "build", "explain", "--dir", str(pkg), "--ledger", "--json",
        ])
        cj = json.loads(out_c) if rc_c == 0 else {}
        ok_comment = (
            rc_c == 0
            and cj.get("reference_decision") == "rebuild"
            and cj.get("native_decision") == "early-cutoff"
            and len(cj.get("native_ledger", {}).get("nativeTrueConeDecls", ["x"])) == 0
            and len(cj.get("native_ledger", {}).get("bypassedDecls", [])) >= 6
        )
        record("build_explain_ledger_comment_early_cutoff", ok_comment, {
            "rc": rc_c,
            "elapsed_ms": ms_c,
            "reference_decision": cj.get("reference_decision"),
            "native_decision": cj.get("native_decision"),
            "native_reason": cj.get("native_reason"),
            "native_ledger": cj.get("native_ledger"),
            "stderr": err_c[:200],
        })

        # 2c. Proof-body-only edit to `thmA` (`hp1` -> `hp2`):
        #     Reference says `rebuild` all 3 modules; Ledger says `early-cutoff` (ONLY `thmA`, bypassing `usesA`, `topA`, `defB`, `usesB`, `topB`!)
        base_lean.write_text(base_v1.replace("theorem thmA : P := hp1", "theorem thmA : P := hp2"), encoding="utf-8")
        rc_p, out_p, err_p, ms_p = run_cmd([
            str(fln_bin), "build", "explain", "--dir", str(pkg), "--ledger", "--json",
        ])
        pj = json.loads(out_p) if rc_p == 0 else {}
        pl = pj.get("native_ledger", {})
        ok_proof = (
            rc_p == 0
            and pj.get("reference_decision") == "rebuild"
            and pj.get("native_decision") == "early-cutoff"
            and pl.get("nativeTrueConeDecls") == ["thmA"]
            and "usesA" in pl.get("bypassedDecls", [])
            and "topA" in pl.get("bypassedDecls", [])
            and "topB" in pl.get("bypassedDecls", [])
        )
        record("build_explain_ledger_proof_body_early_cutoff", ok_proof, {
            "rc": rc_p,
            "elapsed_ms": ms_p,
            "reference_decision": pj.get("reference_decision"),
            "native_decision": pj.get("native_decision"),
            "native_reason": pj.get("native_reason"),
            "native_ledger": pl,
            "stderr": err_p[:200],
        })

        # 2d. Interface edit to `thmA` (`theorem thmA : Q := hq1` instead of `: P`):
        #     True-cone rebuild hits ONLY `{thmA, usesA, topA}` and BYPASSES `{defB, usesB, topB}`!
        base_lean.write_text(base_v1.replace("theorem thmA : P := hp1", "theorem thmA : Q := hq1"), encoding="utf-8")
        rc_i, out_i, err_i, ms_i = run_cmd([
            str(fln_bin), "build", "explain", "--dir", str(pkg), "--ledger", "--json",
        ])
        ij = json.loads(out_i) if rc_i == 0 else {}
        il = ij.get("native_ledger", {})
        ok_iface = (
            rc_i == 0
            and ij.get("reference_decision") == "rebuild"
            and ij.get("native_decision") == "true-cone-rebuild"
            and set(il.get("nativeTrueConeDecls", [])) == {"thmA", "usesA", "topA"}
            and {"defB", "usesB", "topB"}.issubset(set(il.get("bypassedDecls", [])))
        )
        record("build_explain_ledger_interface_true_cone_bypass", ok_iface, {
            "rc": rc_i,
            "elapsed_ms": ms_i,
            "reference_decision": ij.get("reference_decision"),
            "native_decision": ij.get("native_decision"),
            "native_reason": ij.get("native_reason"),
            "native_ledger": il,
            "stderr": err_i[:200],
        })

    # 3. structure-guard = 0 finding(s)
    rc_sg, out_sg, err_sg, ms_sg = run_cmd([
        str(sg_bin), "--root", str(ROOT), "--as-of", "2026-12-20T00:00:00Z",
    ])
    ok_sg = rc_sg == 0 and "0 finding(s)" in (out_sg + err_sg)
    record("structure_guard", ok_sg, {
        "rc": rc_sg,
        "elapsed_ms": ms_sg,
        "summary": (out_sg + err_sg).strip().splitlines()[-1] if (out_sg + err_sg).strip() else "",
    })

    NDJSON_OUT.parent.mkdir(parents=True, exist_ok=True)
    with NDJSON_OUT.open("w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r) + "\n")

    print(json.dumps({"summary": "verify_ledger_explain_semiring_e2e", "all_ok": all_ok, "ndjson": str(NDJSON_OUT)}))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
