#!/usr/bin/env -S python3 -I -S
"""Zero-mock live E2E verification harness for Bloodhound Submodular Search,
Crucible-Checked `fln repair` & `fln counterfactual`, and Global CLI Policy
Flags across `fln` and `lean` (beads gtxv.45/.46 & gtxv.37/.38).

Verifies live compiled release `fln` and `lean` binaries with zero mocks:
1. `fln search --diverse --verify --limit 5 --json` over a real `.lean` module
   containing 15 near-duplicate lemmas + 3 distinct families -> asserts ALL 4
   distinct families appear in top-5 AND `submodularCertificate` certifies
   `certifiedRatioLowerBound >= theoreticalNemhauserBound` (offline, zero network!).
2. `fln repair --apply --json` on a broken `.lean` proof (renamed helper theorem) ->
   Crucible-verified repair applied atomically, and `fln check-source` subsequently passes!
3. `fln repair --apply --json` negative control on an unrepairable/unsound proof ->
   exits rc=1 (`status="unrepaired"`), and target `.lean` file stays byte-identical!
4. `fln counterfactual --minimal-simp --json` on a file with 1 load-bearing `@[simp]`
   lemma and 1 redundant `@[simp]` lemma -> cleanly partitions `loadBearing` vs `redundant`!
5. Global CLI policy flags across `fln` AND `lean`:
   - `--mode faithful|sound|frontier`, `--reproducible`, `--pure-elab`, `--no-plugins`, `--trust release`
   - Invalid `--mode bogus` -> RC=2
   - `--no-plugins --plugin evil.so` -> RC=2 policy refusal naming `evil.so`
   - `fln --trust paranoid check-olean ...` -> maps cleanly to Paranoid policy (exit 3 inconclusive when K2 unavailable)
   - `fln serve-lsp --bogus` -> preserves exact RC=2 usage error
6. `structure-guard --root . --as-of 2026-12-20T00:00:00Z` -> 0 finding(s)
"""

import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NDJSON_OUT = Path(os.environ.get("FLN_E2E_NDJSON", "/data/ssd/tmp/bloodhound_repair_policy_e2e.ndjson"))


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

    fln_bin = find_bin("fln")
    lean_bin = find_bin("lean")
    sg_bin = find_bin("structure-guard")

    with tempfile.TemporaryDirectory(prefix="fln_wave_b_e2e_") as tmp_s:
        tmp = Path(tmp_s)

        # Scenario 1: Submodular diverse search (15 near-duplicates + 3 distinct families)
        diverse_lean = tmp / "DiverseCorpus.lean"
        lines = [
            "prelude",
            "axiom FNat : Type",
            "axiom FAdd : FNat -> FNat -> FNat",
            "axiom FMul : FNat -> FNat -> FNat",
            "axiom FLe : FNat -> FNat -> Prop",
            "axiom FCard : FNat -> FNat",
            "axiom FEq : FNat -> FNat -> Prop",
            "axiom FEq.refl : forall (x : FNat), FEq x x",
        ]
        # 15 near-duplicate lemmas in AddDup namespace with "comm" keyword
        for i in range(15):
            lines.append(
                f"theorem AddDup.comm_rule_{i:02d} (x : FNat) : FEq (FAdd x x) (FAdd x x) := FEq.refl (FAdd x x)"
            )
        # 3 distinct required families also matching "comm" query
        lines.append("theorem MulRing.comm_mul (x : FNat) : FEq (FMul x x) (FMul x x) := FEq.refl (FMul x x)")
        lines.append("theorem OrderLe.comm_ord (x : FNat) : FEq x x := FEq.refl x")
        lines.append("theorem FinsetCard.comm_card (x : FNat) : FEq (FCard x) (FCard x) := FEq.refl (FCard x)")
        diverse_lean.write_text("\n".join(lines) + "\n", encoding="utf-8")

        rc_s, out_s, err_s, ms_s = run_cmd([
            str(fln_bin), "search", "--text", "--verify", "--diverse", "--limit", "5", "--json",
            "comm", str(diverse_lean),
        ])
        s_json = json.loads(out_s) if rc_s == 0 else {}
        cand_names = [c["name"] for c in s_json.get("candidates", [])]
        namespaces = {name.split(".")[0] for name in cand_names if "." in name}
        cert = s_json.get("submodularCertificate", {})
        all_verified = all(c.get("grade") == "verified" for c in s_json.get("candidates", []))
        ok_diverse = (
            rc_s == 0
            and len(cand_names) == 5
            and {"AddDup", "MulRing", "OrderLe", "FinsetCard"}.issubset(namespaces)
            and all_verified
            and cert.get("certifiedRatioLowerBound", 0.0) >= cert.get("theoreticalNemhauserBound", 1.0)
            and cert.get("distinctFeaturesCovered", 0) >= 4
        )
        record("bloodhound_submodular_diverse_search", ok_diverse, {
            "rc": rc_s,
            "elapsed_ms": ms_s,
            "top5": cand_names,
            "namespaces": sorted(namespaces),
            "submodularCertificate": cert,
            "stderr": err_s[:300],
        })

        # Also check naive search (without --diverse) stays backward compatible and omits submodularCertificate
        rc_n, out_n, err_n, _ = run_cmd([
            str(fln_bin), "search", "--text", "--limit", "5", "--json", "comm", str(diverse_lean),
        ])
        n_json = json.loads(out_n) if rc_n == 0 else {}
        ok_naive_compat = rc_n == 0 and "submodularCertificate" not in n_json and len(n_json.get("candidates", [])) == 5
        record("bloodhound_default_search_compat", ok_naive_compat, {
            "rc": rc_n,
            "top5": [c["name"] for c in n_json.get("candidates", [])],
        })

        # Scenario 2: `fln repair --apply --json` on broken proof -> Crucible-verified repair!
        repair_lean = tmp / "BrokenProof.lean"
        repair_lean.write_text(
            "prelude\n"
            "axiom P : Prop\n"
            "axiom Q : Prop\n"
            "axiom helper_lemma_v2 : P\n"
            "axiom unrelated_q : Q\n"
            "theorem downstream_thm : P := helper_lemma_v1\n",
            encoding="utf-8",
        )
        rc_r, out_r, err_r, ms_r = run_cmd([
            str(fln_bin), "repair", "--apply", "--json", str(repair_lean),
        ])
        r_json = json.loads(out_r) if out_r.strip().startswith("{") else {}
        rc_chk, out_chk, err_chk, _ = run_cmd([
            str(fln_bin), "check-source", "--json", str(repair_lean),
        ])
        ok_repair = (
            rc_r == 0
            and r_json.get("status") == "repaired"
            and r_json.get("applied") is True
            and r_json.get("kernelChecked") is True
            and rc_chk == 0
        )
        record("bloodhound_fln_repair_apply", ok_repair, {
            "rc": rc_r,
            "check_after_rc": rc_chk,
            "elapsed_ms": ms_r,
            "result": r_json,
            "stderr": err_r[:300],
        })

        # Scenario 3: `fln repair --apply --json` negative control -> unrepairable stays byte-identical!
        unrep_lean = tmp / "Unrepairable.lean"
        unrep_original = (
            "prelude\n"
            "axiom A : Prop\n"
            "axiom B : Prop\n"
            "axiom only_a : A\n"
            "theorem impossible_b : B := missing_proof_of_b\n"
        )
        unrep_lean.write_text(unrep_original, encoding="utf-8")
        rc_u, out_u, err_u, ms_u = run_cmd([
            str(fln_bin), "repair", "--apply", "--json", str(unrep_lean),
        ])
        u_json = json.loads(out_u) if out_u.strip().startswith("{") else {}
        after_text = unrep_lean.read_text(encoding="utf-8")
        ok_unrep = (
            rc_u == 1
            and u_json.get("status") == "unrepaired"
            and u_json.get("applied") is False
            and u_json.get("rejectedByKernel", 0) >= 1
            and after_text == unrep_original
        )
        record("bloodhound_fln_repair_unsound_rollback", ok_unrep, {
            "rc": rc_u,
            "elapsed_ms": ms_u,
            "byte_identical": after_text == unrep_original,
            "result": u_json,
        })

        # Scenario 4: `fln counterfactual --minimal-simp --json`
        cf_lean = tmp / "CounterfactualSimp.lean"
        cf_lean.write_text(
            "import Init.Prelude\n"
            "axiom T : Type\n"
            "axiom f : T -> T\n"
            "axiom g : T -> T\n"
            "axiom a0 : T\n"
            "axiom b0 : T\n"
            "@[simp] axiom f_eq_a0 : Eq (f a0) a0\n"
            "@[simp] axiom g_eq_b0 : Eq (g b0) b0\n"
            "theorem uses_f : Eq (f a0) a0 := by simp\n",
            encoding="utf-8",
        )
        rc_cf, out_cf, err_cf, ms_cf = run_cmd([
            str(fln_bin), "--mode", "sound", "--reproducible", "--pure-elab",
            "counterfactual", "--minimal-simp", "--json", str(cf_lean),
        ])
        cf_json = json.loads(out_cf) if rc_cf == 0 else {}
        ok_cf = (
            rc_cf == 0
            and "f_eq_a0" in cf_json.get("loadBearing", [])
            and "g_eq_b0" in cf_json.get("redundant", [])
            and cf_json.get("policy", {}).get("mode") == "sound"
            and cf_json.get("policy", {}).get("reproducible") is True
            and cf_json.get("policy", {}).get("pureElab") is True
        )
        record("bloodhound_fln_counterfactual_minimal_simp", ok_cf, {
            "rc": rc_cf,
            "elapsed_ms": ms_cf,
            "result": cf_json,
            "stderr": err_cf[:300],
        })

        # Scenario 5: Global CLI Policy Flags across `fln` and `lean`
        smoke_lean = tmp / "PolicySmoke.lean"
        smoke_lean.write_text("prelude\ndef policyAnswer : Type := Prop\n", encoding="utf-8")

        policy_checks = {}
        for mode in ["faithful", "sound", "frontier"]:
            rc_m, _, err_m, _ = run_cmd([
                str(fln_bin), "--mode", mode, "--reproducible", "--pure-elab", "--no-plugins",
                "--trust", "release", "check-source", "--json", str(smoke_lean),
            ])
            policy_checks[f"fln_mode_{mode}"] = rc_m == 0

        rc_lm, _, err_lm, _ = run_cmd([
            str(lean_bin), "--mode", "faithful", "--reproducible", "--pure-elab", "--no-plugins",
            "--trust", "release", str(smoke_lean),
        ])
        policy_checks["lean_all_policy_flags"] = rc_lm == 0

        # Invalid mode -> RC=2
        rc_bad_m, _, err_bad_m, _ = run_cmd([str(fln_bin), "--mode", "bogus", "identity"])
        policy_checks["invalid_mode_rc2"] = rc_bad_m == 2 and "bogus" in err_bad_m

        # `--no-plugins` paired with `--plugin evil.so` -> RC=2 naming `evil.so` on BOTH `fln` and `lean`
        rc_np_fln, _, err_np_fln, _ = run_cmd([
            str(fln_bin), "--no-plugins", "--plugin", "evil.so", "check-source", str(smoke_lean),
        ])
        rc_np_lean, _, err_np_lean, _ = run_cmd([
            str(lean_bin), "--no-plugins", "--plugin=evil_dyn.so", str(smoke_lean),
        ])
        policy_checks["fln_no_plugins_refuses_evil"] = rc_np_fln == 2 and "evil.so" in err_np_fln
        policy_checks["lean_no_plugins_refuses_evil"] = rc_np_lean == 2 and "evil_dyn.so" in err_np_lean

        # `fln --trust paranoid check-olean` -> maps to real Paranoid policy (exit 3 inconclusive without K2)
        ref_prelude = Path("/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean/Init/Prelude.olean")
        if ref_prelude.is_file():
            rc_par, out_par, err_par, _ = run_cmd([
                str(fln_bin), "--trust", "paranoid", "check-olean", "--json", str(ref_prelude),
            ])
            par_raw = (out_par.strip() or err_par.strip())
            par_json = json.loads(par_raw) if par_raw.startswith("{") else {}
            policy_checks["fln_trust_paranoid_inconclusive_rc3"] = (
                rc_par == 3 and par_json.get("policy") == "paranoid" and par_json.get("class") == "inconclusive"
            )

        # `fln serve-lsp --bogus` preserves exact RC=2 usage error
        rc_lsp, _, err_lsp, _ = run_cmd([str(fln_bin), "serve-lsp", "--bogus"])
        policy_checks["serve_lsp_bogus_rc2"] = rc_lsp == 2 and "serve-lsp" in err_lsp

        # `leanc` and `lake` global CLI policy flags (all 4 personalities!)
        for bin_name, ok_args, np_args in [
            ("leanc", ["--mode", "faithful", "--reproducible", "--no-plugins", "--pure-elab", "--trust", "release", "--version"], ["--no-plugins", "--plugin", "evil_c.so", "--version"]),
            ("lake", ["--mode", "sound", "--reproducible", "--no-plugins", "--pure-elab", "--trust", "release", "--version"], ["--no-plugins", "--plugin", "evil_lake.so", "build"]),
        ]:
            try:
                pbin = find_bin(bin_name)
                rc_p, _, _, _ = run_cmd([str(pbin), *ok_args])
                rc_pnp, _, err_pnp, _ = run_cmd([str(pbin), *np_args])
                policy_checks[f"{bin_name}_all_policy_flags"] = rc_p == 0
                policy_checks[f"{bin_name}_no_plugins_refuses"] = rc_pnp == 2 and "evil_" in err_pnp
            except FileNotFoundError:
                pass

        ok_policy = all(policy_checks.values())
        record("global_cli_policy_flags", ok_policy, {
            "checks": policy_checks,
            "lean_stderr": err_lm[:200],
            "fln_np_stderr": err_np_fln[:200],
            "lsp_stderr": err_lsp[:200],
        })

    # Scenario 6: structure-guard = 0 finding(s)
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

    print(json.dumps({"summary": "verify_bloodhound_repair_policy_e2e", "all_ok": all_ok, "ndjson": str(NDJSON_OUT)}))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
