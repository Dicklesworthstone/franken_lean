#!/usr/bin/env -S python3 -I -S
"""Zero-mock live E2E verification for beads fln-rc1218-bridge-program-gtxv.27 & .28:
1. Runs compiled release `palimpsest-verify` (ring ceilings, observer-discipline +
   planted interference mutant, Welding Law, 6 SQL views + 7 write refusals, IFC
   non-interference + tampered FLNRPLY1 HashMismatch, minimal-disagreement unifier
   Sound vs Faithful, Synod why-not empty/truncated trees, 10-edit Pearl do-calculus).
2. Runs REAL `lake build` with tracing ON vs OFF on a fresh multi-file Lake package:
   asserts BIT-IDENTICAL `.olean` bytes (observer discipline!) AND verifies live
   `.lake/build/palimpsest/events.ndjson` population.
3. Queries live `fln doctor --sql --query "SELECT * FROM v_slowest_decls LIMIT 5" --json`
   against the real `lake build` trace archive (`RC=0`, `rows_returned >= 1`) and
   submits `DELETE`, `DROP`, and `ATTACH` negative controls (`RC=2`, read-only refusal).
4. Runs live source-position `fln replay MyFile.lean:LINE --steps --json` -> verifies
   step scrubbing and source SHA-256 rejection after mutating `MyFile.lean`.
5. Runs live IFC non-interference `FLN_SECRET_TOKEN=... fln replay --pack-repro` ->
   asserts 0 occurrences of secret token in raw `.flnrepro` bytes, replays cleanly,
   and asserts 1-byte tamper triggers `hash-mismatch` (zero panic).
6. Runs live `fln diff --level interface` vs `--level proof` across proof-only vs
   signature edits, and `fln diff --merge` across disjoint (merged) vs textually-clean
   colliding `instance` additions (blocked with `extension-conflict`).
7. Runs live 10-edit synthetic commit through `fln diff --blame --galaxy-brain --json`
   where ONLY edit #7 breaks 5 downstream theorems and edit #3 causes a tactic/heartbeat
   spike -> asserts exact isolation + `causal_effect` Galaxy-Brain card.
8. Runs live `fln why-trusts --json` on a Lean theorem using `propext` + `Classical.choice`
   + `Lean.ofReduceBool` (`native_decide` trust surface).
9. Emits fail-closed NDJSON to `/data/ssd/tmp/palimpsest_e2e.ndjson` (never silencing stderr).
"""
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
TARGET_RELEASE = Path(os.environ.get("CARGO_TARGET_DIR", "/data/ssd/build/fln-u-target")) / "release"
OUT_NDJSON = Path(os.environ.get("OUT_NDJSON", "/data/ssd/tmp/palimpsest_e2e.ndjson"))


def now_ms() -> int:
    return int(time.time() * 1000)


def run_cmd(cmd, env=None, cwd=None, timeout=90):
    t0 = time.monotonic()
    proc = subprocess.run(cmd, env=env, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    ms = int((time.monotonic() - t0) * 1000)
    return proc.returncode, ms, proc.stdout, proc.stderr


def main() -> int:
    fln_bin = TARGET_RELEASE / "fln"
    lake_bin = TARGET_RELEASE / "lake"
    verify_bin = TARGET_RELEASE / "palimpsest-verify"

    for b in (fln_bin, lake_bin, verify_bin):
        if not b.exists():
            print(f"ERROR: required release binary missing: {b}", file=sys.stderr)
            return 2

    rows = []
    all_ok = True

    def record(
        step,
        cmd,
        rc,
        ms,
        stderr,
        verdict,
        rows_returned=0,
        trace_dropped_events=0,
        interventional_replays=0,
        isolated_culprit_edits=None,
        ifc_secret_leaks=0,
    ):
        nonlocal all_ok
        if verdict != "PASS":
            all_ok = False
        rows.append({
            "schema": "fln.palimpsest-e2e/1",
            "timestamp_ms": now_ms(),
            "step": step,
            "command": " ".join(str(x) for x in cmd),
            "exit_code": rc,
            "rows_returned": rows_returned,
            "trace_dropped_events": trace_dropped_events,
            "interventional_replays": interventional_replays,
            "isolated_culprit_edits": isolated_culprit_edits or [],
            "ifc_secret_leaks": ifc_secret_leaks,
            "elapsed_ms": ms,
            "stderr_excerpt": stderr.strip()[:300],
            "verdict": verdict,
        })
        print(f"[{verdict}] {step} (rc={rc}, {ms}ms, rows={rows_returned})")
        if verdict != "PASS" and stderr.strip():
            print(f"  stderr: {stderr.strip()[:400]}", file=sys.stderr)

    # Step 1: Compiled self-verifier
    cmd = [str(verify_bin)]
    rc, ms, out, err = run_cmd(cmd, cwd=str(REPO))
    sv = json.loads(out.strip().splitlines()[-1]) if rc == 0 and out.strip() else {}
    ok = rc == 0 and sv.get("verdict") == "PASS" and sv.get("ifc_secret_leaks") == 0
    record(
        "palimpsest_self_verify",
        cmd,
        rc,
        ms,
        err,
        "PASS" if ok else "FAIL",
        rows_returned=sv.get("sql_views", 0),
        trace_dropped_events=sv.get("ring_dropped_events", 0),
        interventional_replays=sv.get("interventional_replays", 0),
        isolated_culprit_edits=sv.get("isolated_culprit_edits", []),
        ifc_secret_leaks=sv.get("ifc_secret_leaks", 0),
    )

    with tempfile.TemporaryDirectory(prefix="fln_palimpsest_e2e_") as tmpdir:
        tmp = Path(tmpdir)

        # Step 2: Real `lake build` observer-discipline dual-run (trace ON vs OFF -> bit-identical .olean!)
        def setup_lake_pkg(name: str) -> Path:
            pkg = tmp / name
            pkg.mkdir(parents=True, exist_ok=True)
            (pkg / "lakefile.toml").write_text(
                'name = "paldemo"\ndefaultTargets = ["PalDemo"]\n\n[[lean_lib]]\nname = "PalDemo"\n',
                encoding="utf-8",
            )
            (pkg / "PalDemo.lean").write_text(
                "prelude\n"
                "inductive DemoEq {α : Type} (a : α) : α → Prop where\n"
                "  | refl : DemoEq a a\n"
                "inductive DemoNat : Type where\n"
                "  | zero : DemoNat\n"
                "  | succ : DemoNat → DemoNat\n"
                "def demoId (a : DemoNat) : DemoNat := a\n"
                "def demoSucc (a : DemoNat) : DemoNat := DemoNat.succ a\n"
                "theorem demoZero (a : DemoNat) : DemoEq (demoId a) a := DemoEq.refl\n",
                encoding="utf-8",
            )
            return pkg

        pkg_on = setup_lake_pkg("pkg_trace_on")
        pkg_off = setup_lake_pkg("pkg_trace_off")
        trace_dir = tmp / "trace_archive"

        env_on = dict(os.environ)
        env_on["FLN_TRACE"] = "on"
        env_on["FLN_TRACE_DIR"] = str(trace_dir)
        env_off = dict(os.environ)
        env_off["FLN_TRACE"] = "off"
        env_off.pop("FLN_TRACE_DIR", None)

        cmd_lake = [str(lake_bin), "build"]
        rc_on, ms_on, out_on, err_on = run_cmd(cmd_lake, env=env_on, cwd=str(pkg_on))
        rc_off, ms_off, out_off, err_off = run_cmd(cmd_lake, env=env_off, cwd=str(pkg_off))

        olean_on = pkg_on / ".lake/build/lib/lean/PalDemo.olean"
        olean_off = pkg_off / ".lake/build/lib/lean/PalDemo.olean"
        trace_file = trace_dir / "events.ndjson"
        bit_identical = (
            rc_on == 0
            and rc_off == 0
            and olean_on.is_file()
            and olean_off.is_file()
            and olean_on.read_bytes() == olean_off.read_bytes()
            and trace_file.is_file()
            and len(trace_file.read_text(encoding="utf-8").splitlines()) >= 1
        )
        record(
            "lake_build_observer_discipline",
            cmd_lake,
            rc_on,
            ms_on + ms_off,
            err_on + err_off,
            "PASS" if bit_identical else "FAIL",
            rows_returned=len(trace_file.read_text(encoding="utf-8").splitlines()) if trace_file.is_file() else 0,
        )

        # Step 3: Live `fln doctor --sql --query "SELECT * FROM v_slowest_decls LIMIT 5" --json`
        cmd_sql = [
            str(fln_bin),
            "doctor",
            "--sql",
            "--db",
            str(trace_file),
            "--query",
            "SELECT * FROM v_slowest_decls LIMIT 5",
            "--json",
        ]
        rc, ms, out, err = run_cmd(cmd_sql, cwd=str(pkg_on))
        sql_obj = json.loads(out) if rc == 0 and out.strip() else {}
        sql_ok = (
            rc == 0
            and sql_obj.get("schema") == "fln.doctor.sql/1"
            and sql_obj.get("read_only") is True
            and sql_obj.get("row_count", 0) >= 1
        )
        record(
            "doctor_sql_select_slowest",
            cmd_sql,
            rc,
            ms,
            err,
            "PASS" if sql_ok else "FAIL",
            rows_returned=sql_obj.get("row_count", 0),
            trace_dropped_events=sql_obj.get("trace_dropped_events", 0),
        )

        # Step 4: Read-only SQL negative controls (DELETE, DROP, ATTACH)
        for label, bad_sql in [
            ("doctor_sql_refuse_delete", "DELETE FROM v_slowest_decls"),
            ("doctor_sql_refuse_drop", "DROP TABLE v_slowest_decls"),
            ("doctor_sql_refuse_attach", "ATTACH DATABASE '/tmp/pwn.db' AS pwn"),
        ]:
            cmd_bad = [
                str(fln_bin),
                "doctor",
                "--sql",
                "--db",
                str(trace_file),
                "--query",
                bad_sql,
                "--json",
            ]
            rc, ms, out, err = run_cmd(cmd_bad, cwd=str(pkg_on))
            obj = json.loads(out) if out.strip().startswith("{") else {}
            ok = rc == 2 and obj.get("class") == "read-only-violation"
            record(label, cmd_bad, rc, ms, err, "PASS" if ok else "FAIL")

        # Step 5: Live source-position `fln replay MyFile.lean:LINE --steps --json` + mutated source refusal
        replay_file = tmp / "MyFile.lean"
        replay_file.write_text(
            "prelude\n"
            "import Init.Tactics\n"
            "theorem myReplayThm (a b : Nat) (h : a = b) : b = a := by\n"
            "  symm\n"
            "  exact h\n",
            encoding="utf-8",
        )
        cmd_rep = [str(fln_bin), "replay", f"{replay_file}:4", "--steps", "--json"]
        rc, ms, out, err = run_cmd(cmd_rep, cwd=str(REPO))
        rep_obj = json.loads(out) if rc == 0 and out.strip() else {}
        src_sha = rep_obj.get("sourceSha256", "")
        rep_ok = (
            rc == 0
            and rep_obj.get("outcome") == "replayed"
            and rep_obj.get("declaration") == "myReplayThm"
            and rep_obj.get("stepCount", 0) >= 2
            and len(src_sha) == 64
        )
        record(
            "replay_source_position_steps",
            cmd_rep,
            rc,
            ms,
            err,
            "PASS" if rep_ok else "FAIL",
            rows_returned=rep_obj.get("stepCount", 0),
            trace_dropped_events=rep_obj.get("traceDroppedEvents", 0),
        )

        # Mutate MyFile.lean and confirm source-digest-mismatch refusal
        mutated_file = tmp / "MyFileMutated.lean"
        mutated_file.write_text(
            replay_file.read_text(encoding="utf-8") + "-- mutated comment\n",
            encoding="utf-8",
        )
        cmd_mut = [
            str(fln_bin),
            "replay",
            f"{mutated_file}:4",
            "--expect-source-sha256",
            src_sha,
            "--json",
        ]
        rc, ms, out, err = run_cmd(cmd_mut, cwd=str(REPO))
        mut_obj = json.loads(out) if out.strip().startswith("{") else {}
        mut_ok = rc == 1 and mut_obj.get("class") == "source-digest-mismatch"
        record("replay_mutated_source_refused", cmd_mut, rc, ms, err, "PASS" if mut_ok else "FAIL")

        # Step 6: Live IFC non-interference `fln replay --pack-repro` + tamper refusal
        secret_tok = "s3cr3t_live_palimpsest_tok_777"
        repro_out = tmp / "bug.flnrepro"
        env_sec = dict(os.environ)
        env_sec["FLN_SECRET_TOKEN"] = secret_tok
        cmd_pack = [
            str(fln_bin),
            "replay",
            "--pack-repro",
            str(repro_out),
            f"{replay_file}:4",
            "--json",
        ]
        rc, ms, out, err = run_cmd(cmd_pack, env=env_sec, cwd=str(REPO))
        pack_obj = json.loads(out) if rc == 0 and out.strip() else {}
        raw_repro = repro_out.read_bytes() if repro_out.is_file() else b""
        leaks = 1 if secret_tok.encode("utf-8") in raw_repro else 0
        pack_ok = rc == 0 and pack_obj.get("ifcRedacted") is True and len(raw_repro) > 32 and leaks == 0
        record(
            "replay_pack_repro_ifc_noninterference",
            cmd_pack,
            rc,
            ms,
            err,
            "PASS" if pack_ok else "FAIL",
            rows_returned=pack_obj.get("declarations", 0),
            ifc_secret_leaks=leaks,
        )

        # Replay sealed bundle cleanly, then mutate 1 byte and assert HashMismatch
        cmd_unp = [str(fln_bin), "replay", str(repro_out), "--json"]
        rc, ms, out, err = run_cmd(cmd_unp, cwd=str(REPO))
        unp_obj = json.loads(out) if rc == 0 and out.strip() else {}
        record(
            "replay_packed_bundle_verify",
            cmd_unp,
            rc,
            ms,
            err,
            "PASS" if (rc == 0 and unp_obj.get("outcome") == "replayed") else "FAIL",
            rows_returned=unp_obj.get("events", 0),
        )

        tampered_repro = tmp / "bug_tampered.flnrepro"
        tb = bytearray(raw_repro)
        tb[-1] ^= 0xFF
        tampered_repro.write_bytes(bytes(tb))
        cmd_tamp = [str(fln_bin), "replay", str(tampered_repro), "--json"]
        rc, ms, out, err = run_cmd(cmd_tamp, cwd=str(REPO))
        tamp_obj = json.loads(out) if out.strip().startswith("{") else {}
        tamp_ok = rc == 1 and tamp_obj.get("class") == "hash-mismatch"
        record("replay_tampered_bundle_refused", cmd_tamp, rc, ms, err, "PASS" if tamp_ok else "FAIL")

        # Step 7: Live `fln diff --level interface` vs `--level proof` (proof-only vs signature edit)
        diff_a = tmp / "DiffA.lean"
        diff_b_proof = tmp / "DiffBProof.lean"
        diff_c_sig = tmp / "DiffCSig.lean"
        diff_a.write_text(
            "prelude\nimport Init.Tactics\n"
            "theorem t1 (a : Nat) : a = a := by rfl\n",
            encoding="utf-8",
        )
        diff_b_proof.write_text(
            "prelude\nimport Init.Tactics\n"
            "theorem t1 (a : Nat) : a = a := by exact Eq.refl a\n",
            encoding="utf-8",
        )
        diff_c_sig.write_text(
            "prelude\nimport Init.Tactics\n"
            "theorem t1 (a b : Nat) (h : a = b) : a = b := by exact h\n",
            encoding="utf-8",
        )
        # Note: rfl and Eq.refl elaborate to the exact same term; use an actually distinct proof term for proof-only diff!
        diff_a.write_text(
            "prelude\nimport Init.Tactics\n"
            "theorem t1 (a b : Nat) (h : a = b) : a = b := h\n",
            encoding="utf-8",
        )
        diff_b_proof.write_text(
            "prelude\nimport Init.Tactics\n"
            "theorem t1 (a b : Nat) (h : a = b) : a = b := Eq.symm (Eq.symm h)\n",
            encoding="utf-8",
        )
        diff_c_sig.write_text(
            "prelude\nimport Init.Tactics\n"
            "theorem t1 (a b : Nat) (h : a = b) : b = a := Eq.symm h\n",
            encoding="utf-8",
        )

        cmd_di = [str(fln_bin), "diff", "--level", "interface", str(diff_a), str(diff_b_proof), "--json"]
        rc, ms, out, err = run_cmd(cmd_di, cwd=str(REPO))
        di_obj = json.loads(out) if rc == 0 and out.strip() else {}
        di_ok = rc == 0 and di_obj.get("unchangedAtLevel") is True and len(di_obj.get("modified", [])) == 0
        record("diff_level_interface_proof_only", cmd_di, rc, ms, err, "PASS" if di_ok else "FAIL")

        cmd_dp = [str(fln_bin), "diff", "--level", "proof", str(diff_a), str(diff_b_proof), "--json"]
        rc, ms, out, err = run_cmd(cmd_dp, cwd=str(REPO))
        dp_obj = json.loads(out) if rc == 0 and out.strip() else {}
        dp_ok = rc == 0 and dp_obj.get("unchangedAtLevel") is False and len(dp_obj.get("modified", [])) == 1
        record("diff_level_proof_detects_edit", cmd_dp, rc, ms, err, "PASS" if dp_ok else "FAIL", rows_returned=len(dp_obj.get("modified", [])))

        cmd_ds = [str(fln_bin), "diff", "--level", "interface", str(diff_a), str(diff_c_sig), "--json"]
        rc, ms, out, err = run_cmd(cmd_ds, cwd=str(REPO))
        ds_obj = json.loads(out) if rc == 0 and out.strip() else {}
        ds_ok = rc == 0 and ds_obj.get("unchangedAtLevel") is False and len(ds_obj.get("modified", [])) == 1
        record("diff_level_interface_detects_sig_edit", cmd_ds, rc, ms, err, "PASS" if ds_ok else "FAIL", rows_returned=len(ds_obj.get("modified", [])))

        # Step 8: Live `fln diff --merge` (disjoint auto-merge vs clean-text colliding instance BLOCK)
        m_base = tmp / "MergeBase.lean"
        m_left_ok = tmp / "MergeLeftOk.lean"
        m_right_ok = tmp / "MergeRightOk.lean"
        m_left_inst = tmp / "MergeLeftInst.lean"
        m_right_inst = tmp / "MergeRightInst.lean"

        base_src = (
            "prelude\nimport Init.Tactics\n"
            "class MyTag (α : Type) where\n"
            "  tag : Nat\n"
        )
        m_base.write_text(base_src, encoding="utf-8")
        m_left_ok.write_text(base_src + "def leftVal : Nat := 1\n", encoding="utf-8")
        m_right_ok.write_text(base_src + "def rightVal : Nat := 2\n", encoding="utf-8")
        m_left_inst.write_text(base_src + "instance instTagA : MyTag Nat where\n  tag := 1\n", encoding="utf-8")
        m_right_inst.write_text(base_src + "instance instTagB : MyTag Nat where\n  tag := 2\n", encoding="utf-8")

        cmd_mok = [str(fln_bin), "diff", "--merge", str(m_base), str(m_left_ok), str(m_right_ok), "--json"]
        rc, ms, out, err = run_cmd(cmd_mok, cwd=str(REPO))
        mok_obj = json.loads(out) if rc == 0 and out.strip() else {}
        record(
            "diff_merge_disjoint_commutes",
            cmd_mok,
            rc,
            ms,
            err,
            "PASS" if (rc == 0 and mok_obj.get("outcome") == "merged") else "FAIL",
            rows_returned=len(mok_obj.get("declarations", [])),
        )

        cmd_mblk = [str(fln_bin), "diff", "--merge", str(m_base), str(m_left_inst), str(m_right_inst), "--json"]
        rc, ms, out, err = run_cmd(cmd_mblk, cwd=str(REPO))
        mblk_obj = json.loads(out) if out.strip().startswith("{") else {}
        mblk_conflicts = mblk_obj.get("conflicts", [])
        mblk_ok = (
            rc == 1
            and mblk_obj.get("outcome") == "blocked"
            and any(c.get("kind") == "extension-conflict" for c in mblk_conflicts)
        )
        record(
            "diff_merge_blocks_instance_collision",
            cmd_mblk,
            rc,
            ms,
            err,
            "PASS" if mblk_ok else "FAIL",
            rows_returned=len(mblk_conflicts),
        )

        # Step 9: Live 10-edit Pearl do-calculus blame (`fln diff --blame --galaxy-brain --json`)
        # Edit #7 breaks 5 downstream theorems; Edit #3 introduces a 4x+ tactic-step spike;
        # all other 8 edits are benign!
        blame_base = tmp / "BlameBase.lean"
        blame_after = tmp / "BlameAfter.lean"
        hdr = "prelude\nimport Init.Tactics\n"
        base_decls = [f"def d{i} : Nat := {i}\n" for i in range(1, 11)]
        base_decls[2] = "theorem d3 (a : Nat) : a = a := by rfl\n"
        downstream = [f"theorem down{k} : d7 = 7 := rfl\n" for k in range(1, 6)]
        blame_base.write_text(hdr + "\n".join(base_decls + downstream), encoding="utf-8")

        after_decls = [f"def d{i} : Nat := {i + 100}\n" for i in range(1, 11)]
        # Edit #3: 30-step tactic script causing a huge deterministic tactic-heartbeat spike!
        after_decls[2] = (
            "theorem d3 (a : Nat) : a = a := by\n"
            + "".join("  skip\n" for _ in range(30))
            + "  rfl\n"
        )
        # Edit #7: breaks all 5 downstream theorems `down1..down5` (expected d7 = 7, changed to 999)!
        after_decls[6] = "def d7 : Nat := 999\n"
        blame_after.write_text(hdr + "\n".join(after_decls + downstream), encoding="utf-8")

        cmd_blm = [
            str(fln_bin),
            "diff",
            "--blame",
            "--galaxy-brain",
            str(blame_base),
            str(blame_after),
            "--json",
        ]
        rc, ms, out, err = run_cmd(cmd_blm, cwd=str(REPO), timeout=180)
        blm_obj = json.loads(out) if rc == 0 and out.strip() else {}
        fail_culprits = blm_obj.get("failureCulprits", [])
        hb_culprits = blm_obj.get("heartbeatCulprits", [])
        culprits = blm_obj.get("culpritEdits", [])
        gb_cards = blm_obj.get("galaxy_brain", {}).get("cards", [])
        blm_ok = (
            rc == 0
            and blm_obj.get("editsCount") == 10
            and blm_obj.get("interventionalReplays") == 10
            and blm_obj.get("afterFailures") == 5
            and fail_culprits == [7]
            and 3 in hb_culprits
            and set(culprits) == {3, 7}
            and any(c.get("card_kind") == "causal_effect" for c in gb_cards)
        )
        record(
            "diff_blame_pearl_do_calculus_10_edits",
            cmd_blm,
            rc,
            ms,
            err,
            "PASS" if blm_ok else "FAIL",
            rows_returned=len(culprits),
            interventional_replays=blm_obj.get("interventionalReplays", 0),
            isolated_culprit_edits=culprits,
        )

        # Step 10: Live `fln why-trusts` on theorem using propext + Classical.choice + Lean.ofReduceBool
        trust_file = tmp / "TrustDemo.lean"
        trust_file.write_text(
            "prelude\nimport Init.Classical\n"
            "axiom Lean.ofReduceBool (a b : Bool) : a = b\n"
            "theorem trustedMix (p : Prop) : And (Eq p p) (Eq Bool.true Bool.true) :=\n"
            "  (fun (_ : Nat) =>\n"
            "    And.intro\n"
            "      (propext (Iff.intro (fun x => x) (fun x => x)))\n"
            "      (Lean.ofReduceBool Bool.true Bool.true))\n"
            "    (Classical.choice (Nonempty.intro Nat.zero))\n",
            encoding="utf-8",
        )
        cmd_wt = [str(fln_bin), "why-trusts", "--json", "trustedMix", str(trust_file)]
        rc, ms, out, err = run_cmd(cmd_wt, cwd=str(REPO))
        wt_obj = json.loads(out) if rc == 0 and out.strip() else {}
        wt_axioms = set(wt_obj.get("axioms", []))
        wt_ok = (
            rc == 0
            and "propext" in wt_axioms
            and "Classical.choice" in wt_axioms
            and "Lean.ofReduceBool" in wt_axioms
            and wt_obj.get("usesNativeDecide") is True
            and wt_obj.get("completeness") == "Complete"
        )
        record(
            "why_trusts_propext_classical_native_decide",
            cmd_wt,
            rc,
            ms,
            err,
            "PASS" if wt_ok else "FAIL",
            rows_returned=len(wt_axioms),
        )

    OUT_NDJSON.parent.mkdir(parents=True, exist_ok=True)
    with OUT_NDJSON.open("w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r) + "\n")

    print(f"NDJSON written: {OUT_NDJSON} ({len(rows)} rows, all_ok={all_ok})")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
