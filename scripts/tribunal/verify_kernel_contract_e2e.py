#!/usr/bin/env -S python3 -I -S
"""Live zero-mock differential E2E verifier for all 88 KERNEL_CONTRACT.md rules
(beads fln-rc1218-bridge-program-gtxv.39 and fln-rc1218-bridge-program-gtxv.40).

Executes all 88 KR-* positive + negative/inconclusive fixtures across:
  1. Crucible K1 (`fln_kernel::check` / `capability::admit` / `council::convene`)
  2. Independent `fln-checker` (independently decoding emitted `.olean` bytes)
  3. Release `fln check-olean` CLI binary on the emitted `.olean` files
  4. Pinned Reference `leanchecker` v4.36.0 (and Reference `lean` for KR-4xx
     heartbeat timeout controls) on the exact same emitted `.olean` files
Plus all 5 targeted planted mutants across rule families.

Emits deterministic NDJSON with required fields:
  rule_id, fixture_kind, k1_verdict, checker_verdict, ref_verdict, elapsed_ms, match
"""

import argparse
import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time


def find_repo_root() -> pathlib.Path:
    here = pathlib.Path(__file__).resolve()
    for p in [here.parent, *here.parents]:
        if (p / "KERNEL_CONTRACT.md").is_file() and (p / "SUITE.lock").is_file():
            return p
    raise RuntimeError("could not locate franken_lean repository root")


def parse_reference_pin(suite_lock: pathlib.Path) -> tuple[str, str]:
    text = suite_lock.read_text(encoding="utf-8")
    for line in text.splitlines():
        if line.startswith("reference "):
            m_tag = re.search(r"tag=([^\s]+)", line)
            m_commit = re.search(r"commit=([0-9a-f]{40})", line)
            if m_tag and m_commit:
                return m_tag.group(1), m_commit.group(1)
    raise RuntimeError(f"no pinned reference row found in {suite_lock}")


def resolve_reference_toolchain(tag: str, commit: str) -> tuple[pathlib.Path, pathlib.Path, pathlib.Path]:
    home = pathlib.Path(os.environ.get("HOME", "/home/ubuntu"))
    elan = pathlib.Path(os.environ.get("ELAN_HOME", str(home / ".elan")))
    tc = elan / "toolchains" / f"leanprover--lean4---{tag}"
    lean_bin = tc / "bin" / "lean"
    leanchecker_bin = tc / "bin" / "leanchecker"
    lib_dir = tc / "lib" / "lean"
    if not lean_bin.is_file() or not leanchecker_bin.is_file() or not lib_dir.is_dir():
        raise RuntimeError(f"pinned Reference toolchain {tag} missing at {tc}")
    ver = subprocess.run(
        [str(lean_bin), "--version"],
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    if commit not in ver.stdout:
        raise RuntimeError(
            f"Reference lean commit mismatch: expected {commit}, got {ver.stdout.strip()!r}"
        )
    return lean_bin, leanchecker_bin, lib_dir


def run_fln_check_olean(
    fln_bin: pathlib.Path,
    olean_dir: pathlib.Path,
    row: dict,
) -> tuple[str, str]:
    mod_path = olean_dir / f"{row['olean_module']}.olean"
    cmd = [str(fln_bin), "check-olean", "--json"]
    if row["expected"] == "inconclusive":
        cmd.extend(["--max-steps", "2"])
    if row.get("olean_base_module"):
        # Directory mode resolves module imports across the emitted root.
        # Put base + subject in an isolated 2-file directory so check-olean checks only them.
        pair_dir = olean_dir / f"pair_{row['olean_module']}"
        pair_dir.mkdir(exist_ok=True)
        for name in (row["olean_base_module"], row["olean_module"]):
            dst = pair_dir / f"{name}.olean"
            src = olean_dir / f"{name}.olean"
            if not dst.exists():
                dst.write_bytes(src.read_bytes())
        cmd.append(str(pair_dir))
    else:
        cmd.append(str(mod_path))
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    merged = (proc.stdout + "\n" + proc.stderr).strip()
    if proc.returncode == 0:
        return "accepted", "ok"
    if "inconclusive" in merged.lower() or "exhausted" in merged.lower() or proc.returncode == 3:
        return "inconclusive", merged[:240]
    return "rejected", merged[:240]


def run_reference_oracle(
    lean_bin: pathlib.Path,
    leanchecker_bin: pathlib.Path,
    ref_lib: pathlib.Path,
    olean_dir: pathlib.Path,
    row: dict,
) -> tuple[str, str]:
    timeout_src = row.get("ref_timeout_source")
    if timeout_src is not None:
        src_path = olean_dir / f"{row['olean_module']}_heartbeat.lean"
        src_path.write_text(timeout_src, encoding="utf-8")
        proc = subprocess.run(
            [str(lean_bin), str(src_path)],
            capture_output=True,
            text=True,
            timeout=60,
        )
        merged = (proc.stdout + "\n" + proc.stderr).strip()
        if "timeout" in merged.lower() or "heartbeats" in merged.lower():
            return "inconclusive", "reference_maxHeartbeats_timeout"
        if proc.returncode == 0:
            return "accepted", "unexpected_accept_under_maxHeartbeats_1"
        return "rejected", merged[:240]

    env = os.environ.copy()
    env["LEAN_PATH"] = f"{olean_dir}:{ref_lib}"
    proc = subprocess.run(
        [str(leanchecker_bin), row["olean_module"]],
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )
    merged = (proc.stdout + "\n" + proc.stderr).strip()
    if proc.returncode == 0 and "error" not in merged.lower() and "uncaught exception" not in merged.lower():
        return "accepted", "ok"
    return "rejected", merged[:240]


def evaluate_external_row(
    row: dict,
    fln_bin: pathlib.Path,
    lean_bin: pathlib.Path,
    leanchecker_bin: pathlib.Path,
    ref_lib: pathlib.Path,
    olean_dir: pathlib.Path,
) -> dict:
    t0 = time.monotonic()
    fln_cli_verdict, fln_cli_detail = run_fln_check_olean(fln_bin, olean_dir, row)
    ref_verdict, ref_detail = run_reference_oracle(
        lean_bin, leanchecker_bin, ref_lib, olean_dir, row
    )
    elapsed_ms = int(row["elapsed_ms"]) + int((time.monotonic() - t0) * 1000)

    expected = row["expected"]
    in_proc_ok = bool(row["in_process_match"])
    ref_skip = row.get("allow_ref_skip_reason")

    # Classify CLI verdict agreement.
    # For FrankenLean council-dissent scenarios, the .olean itself is well-typed
    # (the council halt happens in-process inside K1 council::convene).
    if ref_skip in (
        "fln_council_dissent_invariant_has_no_reference_council",
        "fln_council_consumer_invariant_has_no_reference_council",
    ):
        cli_ok = fln_cli_verdict == "accepted"
        ref_ok = ref_verdict == "accepted"
        ref_verdict_out = f"fln_boundary_invariant(ref_underlying={ref_verdict})"
    elif ref_skip == "reference_replay_recomputes_is_rec_instead_of_checking_wire_flag":
        # K1, fln-checker, AND fln check-olean all actively reject forged is_rec=false.
        # Reference Lean.Replay recomputes flags from scratch rather than checking the wire bit.
        cli_ok = fln_cli_verdict == "rejected"
        ref_ok = True
        ref_verdict_out = f"stricter_than_ref_replay(ref={ref_verdict})"
    else:
        if expected == "accepted":
            cli_ok = fln_cli_verdict == "accepted"
            ref_ok = ref_verdict == "accepted"
        elif expected == "rejected":
            cli_ok = fln_cli_verdict == "rejected"
            ref_ok = ref_verdict == "rejected"
        elif expected == "inconclusive":
            # Inconclusive under tiny budget: K1 & fln-checker proved inconclusive;
            # Reference lean proved maxHeartbeats timeout; fln check-olean with --max-steps 2
            # must NOT falsely accept (inconclusive or rejected-with-exhaustion).
            cli_ok = fln_cli_verdict in ("inconclusive", "rejected")
            ref_ok = ref_verdict == "inconclusive"
        else:
            cli_ok = False
            ref_ok = False
        ref_verdict_out = ref_verdict

    # D23 soundness stop-ship: NEVER allow K1 or fln-checker to accept what Reference rejected!
    false_accept = (ref_verdict == "rejected") and (
        row["k1_verdict"] == "accepted" or row["checker_verdict"] == "accepted"
    )
    matched = in_proc_ok and cli_ok and ref_ok and (not false_accept)

    return {
        "record": "fixture",
        "rule_id": row["rule_id"],
        "fixture_kind": row["fixture_kind"],
        "expected": expected,
        "k1_verdict": row["k1_verdict"],
        "checker_verdict": row["checker_verdict"],
        "fln_cli_verdict": fln_cli_verdict,
        "ref_verdict": ref_verdict_out,
        "elapsed_ms": elapsed_ms,
        "match": matched,
        "false_accept": false_accept,
        "k1_detail": row["k1_detail"],
        "checker_detail": row["checker_detail"],
        "fln_cli_detail": fln_cli_detail,
        "ref_detail": ref_detail,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify all 88 KERNEL_CONTRACT.md rules + 5 mutants live")
    parser.add_argument(
        "--runner",
        default="/data/ssd/build/fln-u-target/release/kernel-contract-e2e",
        help="Path to compiled kernel-contract-e2e release binary",
    )
    parser.add_argument(
        "--fln",
        default="/data/ssd/build/fln-u-target/release/fln",
        help="Path to compiled release fln binary",
    )
    parser.add_argument(
        "--out-ndjson",
        default="",
        help="Optional output NDJSON file path",
    )
    parser.add_argument("--jobs", type=int, default=16, help="Parallel worker count for external checks")
    parser.add_argument(
        "--allow-contract-stubs-during-bringup",
        action="store_true",
        help="Only for bringup testing before KERNEL_CONTRACT.md stubs are replaced",
    )
    args = parser.parse_args()

    root = find_repo_root()
    pin_tag, pin_commit = parse_reference_pin(root / "SUITE.lock")
    lean_bin, leanchecker_bin, ref_lib = resolve_reference_toolchain(pin_tag, pin_commit)

    runner_bin = pathlib.Path(args.runner)
    fln_bin = pathlib.Path(args.fln)
    if not runner_bin.is_file():
        print(f"FAIL: missing runner binary: {runner_bin}", file=sys.stderr)
        return 2
    if not fln_bin.is_file():
        print(f"FAIL: missing fln binary: {fln_bin}", file=sys.stderr)
        return 2

    tmp_base = "/data/ssd/tmp" if os.path.isdir("/data/ssd/tmp") else None
    with tempfile.TemporaryDirectory(prefix="fln_kr_e2e_", dir=tmp_base) as tmp_dir:
        olean_dir = pathlib.Path(tmp_dir)
        cmd = [
            str(runner_bin),
            "--contract",
            str(root / "KERNEL_CONTRACT.md"),
            "--run-fixtures",
            "--run-mutants",
            "--emit-oleans",
            str(olean_dir),
        ]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=180)
        if proc.stderr.strip():
            print(proc.stderr.strip(), file=sys.stderr)

        contract_rec = None
        fixture_rows = []
        mutant_rows = []
        for line in proc.stdout.splitlines():
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            rec = obj.get("record")
            if rec == "contract_registration":
                contract_rec = obj
            elif rec == "fixture":
                fixture_rows.append(obj)
            elif rec == "mutant":
                mutant_rows.append(obj)

        if len(fixture_rows) != 176:
            print(
                f"FAIL: expected 176 fixture rows (88 rules x 2), got {len(fixture_rows)}",
                file=sys.stderr,
            )
            return 1

        results: list[dict] = [None] * len(fixture_rows)  # type: ignore[list-item]
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = {
                pool.submit(
                    evaluate_external_row,
                    row,
                    fln_bin,
                    lean_bin,
                    leanchecker_bin,
                    ref_lib,
                    olean_dir,
                ): idx
                for idx, row in enumerate(fixture_rows)
            }
            for fut in concurrent.futures.as_completed(futs):
                idx = futs[fut]
                results[idx] = fut.result()

    out_lines = []
    if contract_rec is not None:
        out_lines.append(json.dumps(contract_rec, sort_keys=True))
    for r in results:
        out_lines.append(json.dumps(r, sort_keys=True))
    for m in mutant_rows:
        out_lines.append(json.dumps(m, sort_keys=True))

    passed = sum(1 for r in results if r["match"])
    failed_rows = [r for r in results if not r["match"]]
    false_accepts = sum(1 for r in results if r["false_accept"])
    mutants_killed = sum(1 for m in mutant_rows if m.get("killed"))
    contract_ok = bool(contract_rec and contract_rec.get("ok")) or args.allow_contract_stubs_during_bringup

    summary = {
        "record": "summary",
        "pin_tag": pin_tag,
        "pin_commit": pin_commit,
        "rules_total": len(results) // 2,
        "fixtures_total": len(results),
        "fixtures_matched": passed,
        "fixtures_failed": len(failed_rows),
        "false_accepts": false_accepts,
        "mutants_total": len(mutant_rows),
        "mutants_killed": mutants_killed,
        "contract_registration_ok": bool(contract_rec and contract_rec.get("ok")),
    }
    out_lines.append(json.dumps(summary, sort_keys=True))

    ndjson_text = "\n".join(out_lines) + "\n"
    if args.out_ndjson:
        out_path = pathlib.Path(args.out_ndjson)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(ndjson_text, encoding="utf-8")

    print(
        f"KERNEL_CONTRACT_E2E rules={summary['rules_total']}/88 "
        f"fixtures={passed}/{len(results)} failed={len(failed_rows)} "
        f"false_accepts={false_accepts} mutants_killed={mutants_killed}/{len(mutant_rows)} "
        f"contract_ok={summary['contract_registration_ok']}"
    )
    for r in failed_rows:
        print(
            f"  FAIL {r['rule_id']} [{r['fixture_kind']}] expected={r['expected']} "
            f"k1={r['k1_verdict']} ({r['k1_detail']}) "
            f"checker={r['checker_verdict']} ({r['checker_detail']}) "
            f"fln_cli={r['fln_cli_verdict']} ({r['fln_cli_detail']}) "
            f"ref={r['ref_verdict']} ({r['ref_detail']})",
            file=sys.stderr,
        )
    for m in mutant_rows:
        if not m.get("killed"):
            print(f"  MUTANT SURVIVED: {m}", file=sys.stderr)

    all_ok = (
        contract_ok
        and len(results) == 176
        and len(failed_rows) == 0
        and false_accepts == 0
        and len(mutant_rows) == 5
        and mutants_killed == 5
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
