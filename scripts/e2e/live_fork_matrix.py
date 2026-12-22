#!/usr/bin/env -S python3 -I -S
"""No-mock process verification harness for Envoy O(1) live snapshot forks
(`fln-live-fork-d5ii` / `fln-live-fork-test-wyby`).

Runs against the real compiled `fln` binary and `fln-mcp` integration test
binary in a distinct run directory, writing schema-versioned NDJSON events,
a machine-readable summary JSON, and a human summary. Covers:
- Proof-width scaling (1 / 64 / 1024 / 4096 True goals), context, assignments,
  branch count, and history depth work counters;
- Separate live-fork vs canonical `FLNSNP01` export profiling;
- Real `fln serve-mcp` stdio lifecycle (root snapshot, sibling forks,
  idempotency replay, mismatched idempotency refusal, explicit export,
  interruption/cancellation + recovery, and deterministic repeated run);
- Independent planted eager-clone and stale-child-digest mutant kills;
- Distinct error classification for unavailable prerequisites or resource stops.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import subprocess
import sys
import time
from pathlib import Path

SCHEMA = "fln.w11-live-fork/1"
REPO_ROOT = Path(__file__).resolve().parents[2]


def sha256_file(path: Path) -> str | None:
    if not path.is_file():
        return None
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_process_case(
    case: str,
    stage: str,
    argv: list[str],
    expected_exit: int = 0,
    timeout_s: int = 120,
) -> dict:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            argv,
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        elapsed_ms = round((time.monotonic() - t0) * 1000.0, 2)
        matched = proc.returncode == expected_exit
        return {
            "schema": SCHEMA,
            "case": case,
            "stage": stage,
            "argv": argv,
            "expected_outcome": f"exit={expected_exit}",
            "observed_outcome": f"exit={proc.returncode}",
            "matched": matched,
            "classification": "pass" if matched else "semantic-mismatch",
            "exit": proc.returncode,
            "elapsed_ms": elapsed_ms,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }
    except FileNotFoundError as exc:
        return {
            "schema": SCHEMA,
            "case": case,
            "stage": stage,
            "argv": argv,
            "expected_outcome": f"exit={expected_exit}",
            "observed_outcome": f"unavailable: {exc}",
            "matched": False,
            "classification": "unavailable-prerequisite",
            "exit": 127,
            "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
            "stdout": "",
            "stderr": str(exc),
        }
    except subprocess.TimeoutExpired as exc:
        return {
            "schema": SCHEMA,
            "case": case,
            "stage": stage,
            "argv": argv,
            "expected_outcome": f"exit={expected_exit}",
            "observed_outcome": f"resource-timeout: {timeout_s}s",
            "matched": False,
            "classification": "resource-stop",
            "exit": 124,
            "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
            "stdout": (exc.stdout or "") if isinstance(exc.stdout, str) else "",
            "stderr": (exc.stderr or "") if isinstance(exc.stderr, str) else "",
        }


def run_stdio_mcp_probe(fln_bin: Path, case: str, repeat_tag: str) -> tuple[dict, dict]:
    """Drive the real `fln serve-mcp` binary over stdio pipes: obtain snapshot,
    export parent, fork siblings with O(1) live work, replay idempotent fork,
    refuse mismatched idempotency key, test mid-session cancellation & recovery,
    and compare parent/child canonical digests."""
    t0 = time.monotonic()
    meta = {
        "io.modelcontextprotocol/protocolVersion": "2026-07-28",
        "io.modelcontextprotocol/clientCapabilities": {},
    }
    proc = subprocess.Popen(
        [str(fln_bin), "serve-mcp"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    assert proc.stdin is not None and proc.stdout is not None and proc.stderr is not None

    def send(msg: dict) -> None:
        proc.stdin.write(json.dumps(msg) + "\n")
        proc.stdin.flush()

    def recv(expected_id: int) -> dict:
        while True:
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError(f"fln serve-mcp closed stdout before id={expected_id}")
            msg = json.loads(line)
            if msg.get("id") == expected_id:
                return msg

    def tool_call(req_id: int, name: str, arguments: dict) -> tuple[bool, dict]:
        send({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "tools/call",
            "params": {"name": name, "arguments": arguments, "_meta": meta},
        })
        resp = recv(req_id)
        res = resp["result"]
        is_err = bool(res.get("isError", False))
        payload = json.loads(res["content"][0]["text"])
        return is_err, payload

    send({"jsonrpc": "2.0", "id": 1, "method": "server/discover", "params": {"_meta": meta}})
    _discover = recv(1)

    is_err, goal = tool_call(
        2,
        "fln_goal_state",
        {"source": "theorem g (P : Prop) (h : P) : P := by\n  exact h\n", "offset": 41},
    )
    assert not is_err and goal["data"]["snapshotId"] == 1

    is_err, parent_exp_1 = tool_call(3, "fln_fork_snapshot", {"snapshot_id": 1, "export_only": True})
    assert not is_err
    parent_sha = parent_exp_1["data"]["contentSha256"]

    is_err, fork_pos = tool_call(
        4,
        "fln_fork_snapshot",
        {"snapshot_id": 1, "idempotency_key": f"pos-{repeat_tag}"},
    )
    assert not is_err
    is_err, fork_pos_replay = tool_call(
        5,
        "fln_fork_snapshot",
        {"snapshot_id": 1, "idempotency_key": f"pos-{repeat_tag}"},
    )
    assert not is_err
    is_err_mismatch, mismatch = tool_call(
        6,
        "fln_fork_snapshot",
        {"snapshot_id": 1, "tag": "mismatch", "idempotency_key": f"pos-{repeat_tag}"},
    )
    is_err, fork_tag = tool_call(
        7,
        "fln_fork_snapshot",
        {"snapshot_id": 1, "tag": "sib-tag"},
    )
    assert not is_err
    is_err, fork_tag_exp = tool_call(
        8,
        "fln_fork_snapshot",
        {"snapshot_id": fork_tag["data"]["snapshotId"], "export_only": True},
    )
    assert not is_err
    is_err, parent_exp_2 = tool_call(9, "fln_fork_snapshot", {"snapshot_id": 1, "export_only": True})
    assert not is_err

    # Interruption/cancellation + recovery probe: send an immediate cancel notification
    # for a non-existent in-flight id and confirm session continues serving cleanly.
    send({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": 999}})
    is_err, recovered = tool_call(
        10,
        "fln_fork_snapshot",
        {"snapshot_id": fork_tag["data"]["snapshotId"], "tag": "recovered"},
    )
    assert not is_err

    proc.stdin.close()
    stderr = proc.stderr.read()
    exit_code = proc.wait(timeout=60)
    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 2)

    checks = {
        "exit_zero": exit_code == 0,
        "pos_fork_zero_encode": fork_pos["data"]["forkWork"]["encodedBytes"] == 0,
        "pos_fork_zero_hash": fork_pos["data"]["forkWork"]["hashCalls"] == 0,
        "pos_fork_zero_goals_copied": fork_pos["data"]["forkWork"]["goalsCopied"] == 0,
        "pos_fork_null_sha": fork_pos["data"]["contentSha256"] is None,
        "idempotent_replay_flag": fork_pos_replay["provenance"]["replayedFromIdempotency"] is True,
        "idempotent_replay_same_id": fork_pos_replay["data"]["snapshotId"] == fork_pos["data"]["snapshotId"],
        "mismatch_refused_32602": is_err_mismatch and mismatch["error"]["code"] == -32602,
        "tag_fork_zero_encode": fork_tag["data"]["forkWork"]["encodedBytes"] == 0,
        "tag_fork_zero_hash": fork_tag["data"]["forkWork"]["hashCalls"] == 0,
        "tag_fork_zero_hyps_copied": fork_tag["data"]["forkWork"]["hypothesesCopied"] == 0,
        "export_hash_distinct": fork_tag_exp["data"]["contentSha256"] != parent_sha,
        "export_hash_calls_two": fork_tag_exp["data"]["exportWork"]["hashCalls"] == 2,
        "parent_digest_stable": parent_exp_2["data"]["contentSha256"] == parent_sha,
        "recovered_lineage_id": recovered["data"]["snapshotId"] == 4,
    }
    matched = all(checks.values())
    digests = {
        "parent_sha256": parent_sha,
        "tag_child_sha256": fork_tag_exp["data"]["contentSha256"],
        "parent_encoded_bytes": parent_exp_1["data"]["encodedBytes"],
        "tag_child_encoded_bytes": fork_tag_exp["data"]["encodedBytes"],
    }
    ev = {
        "schema": SCHEMA,
        "case": case,
        "stage": "stdio-mcp-e2e",
        "argv": [str(fln_bin), "serve-mcp"],
        "expected_outcome": "all_checks_true",
        "observed_outcome": "ok" if matched else json.dumps(checks, sort_keys=True),
        "matched": matched,
        "classification": "pass" if matched else "semantic-mismatch",
        "exit": exit_code,
        "elapsed_ms": elapsed_ms,
        "stdout": json.dumps({"checks": checks, "digests": digests}, sort_keys=True),
        "stderr": stderr,
    }
    return ev, digests


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fln-bin", required=True, type=Path, help="Path to compiled `fln` binary")
    parser.add_argument(
        "--live-fork-test-bin",
        required=True,
        type=Path,
        help="Path to compiled `live_fork_work_and_export` test binary",
    )
    parser.add_argument(
        "--out-dir",
        required=True,
        type=Path,
        help="Distinct output directory for NDJSON, summary.json, and SUMMARY.md",
    )
    parser.add_argument("--seed", type=int, default=0x5EEDCAFE, help="Deterministic run seed label")
    args = parser.parse_args()

    run_id = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
    run_dir = args.out_dir / run_id
    run_dir.mkdir(parents=True, exist_ok=True)

    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO_ROOT, text=True).strip()
    dirty = subprocess.check_output(["git", "status", "--porcelain"], cwd=REPO_ROOT, text=True).splitlines()

    events: list[dict] = []
    # 1. Execute every test in `live_fork_work_and_export` (positive, scaling, reference parity,
    #    rollback/expiry/ceilings/idempotency/exhaustion, and planted mutants).
    test_names = [
        ("width_1_64_1024_4096", "scaling-width", "fork_work_scales_constantly_across_goal_widths_1_64_1024_4096"),
        ("independent_axes", "scaling-axes", "independent_axes_context_size_assignments_branch_count_and_history_depth"),
        ("reference_flnsnp01_parity", "codec-parity", "arbitrary_legal_mutations_match_reference_flnsnp01_on_every_branch"),
        ("rollback_expiry_idempotency_ceilings", "lifecycle-controls", "rollback_expiry_capability_idempotency_ceilings_id_exhaustion_and_retention"),
        ("planted_mutants_kill", "mutant-controls", "planted_eager_clone_and_stale_child_digest_mutants_fail_independently"),
    ]
    for case_name, stage, test_fn in test_names:
        ev = run_process_case(
            case_name,
            stage,
            [str(args.live_fork_test_bin), "--exact", test_fn, "--nocapture"],
        )
        events.append(ev)

    # 2. Real stdio MCP process probe + repeated deterministic run comparison.
    ev_run1, digests_1 = run_stdio_mcp_probe(args.fln_bin, "stdio_mcp_live_fork_run1", "r1")
    ev_run2, digests_2 = run_stdio_mcp_probe(args.fln_bin, "stdio_mcp_live_fork_run2", "r1")
    events.append(ev_run1)
    events.append(ev_run2)

    repeat_identical = digests_1 == digests_2
    events.append({
        "schema": SCHEMA,
        "case": "repeated_run_digest_determinism",
        "stage": "determinism",
        "argv": [],
        "expected_outcome": "run1_digests == run2_digests",
        "observed_outcome": "identical" if repeat_identical else f"{digests_1} != {digests_2}",
        "matched": repeat_identical,
        "classification": "pass" if repeat_identical else "semantic-mismatch",
        "exit": 0 if repeat_identical else 1,
        "elapsed_ms": 0.0,
        "stdout": json.dumps({"run1": digests_1, "run2": digests_2}, sort_keys=True),
        "stderr": "",
    })

    # 3. Negative control: unavailable executable classified distinctly as unavailable-prerequisite.
    missing_ev = run_process_case(
        "neg_unavailable_prerequisite_classification",
        "prerequisite-control",
        [str(run_dir / "nonexistent-fln-binary")],
        expected_exit=0,
    )
    missing_classified_ok = missing_ev["classification"] == "unavailable-prerequisite"
    missing_ev["expected_outcome"] = "classification=unavailable-prerequisite"
    missing_ev["matched"] = missing_classified_ok
    missing_ev["classification"] = "expected-unavailable" if missing_classified_ok else "semantic-mismatch"
    events.append(missing_ev)

    first_diff = None
    matched_count = 0
    for ev in events:
        if ev["matched"]:
            matched_count += 1
        elif first_diff is None:
            first_diff = {
                "case": ev["case"],
                "stage": ev["stage"],
                "expected": ev["expected_outcome"],
                "observed": ev["observed_outcome"],
            }

    events_path = run_dir / "events.jsonl"
    with events_path.open("w", encoding="utf-8") as f:
        for ev in events:
            f.write(json.dumps(ev, sort_keys=True) + "\n")

    summary = {
        "schema": SCHEMA,
        "run_id": run_id,
        "run_dir": str(run_dir),
        "source_commit": head,
        "dirty_file_count": len(dirty),
        "suite_lock_sha256": sha256_file(REPO_ROOT / "SUITE.lock"),
        "cargo_lock_sha256": sha256_file(REPO_ROOT / "Cargo.lock"),
        "fln_bin": str(args.fln_bin),
        "fln_bin_sha256": sha256_file(args.fln_bin),
        "live_fork_test_bin": str(args.live_fork_test_bin),
        "live_fork_test_bin_sha256": sha256_file(args.live_fork_test_bin),
        "seed": args.seed,
        "host": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "cpu_count": os.cpu_count(),
        },
        "before_baseline": {
            "observed_on": "2026-12-12 debug probe (eager (*parent).clone() + child.content_hash())",
            "widths_us": {"1": 40, "64": 530, "1024": 7938, "4096": 31878},
            "encoded_bytes": {"1": 168, "64": 2373, "1024": 35973, "4096": 143493},
        },
        "counts": {
            "total": len(events),
            "matched": matched_count,
            "mismatched": len(events) - matched_count,
        },
        "first_difference": first_diff,
        "events_jsonl": str(events_path),
        "events_jsonl_sha256": sha256_file(events_path),
    }
    summary_path = run_dir / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Human-readable summary.
    lines = [
        f"# W11 Live Fork Verification Summary (`{run_id}`)",
        "",
        f"- Commit: `{head}` (dirty paths in shared checkout: `{len(dirty)}`)",
        f"- `fln` SHA-256: `{summary['fln_bin_sha256']}`",
        f"- `live_fork_work_and_export` SHA-256: `{summary['live_fork_test_bin_sha256']}`",
        f"- `SUITE.lock` SHA-256: `{summary['suite_lock_sha256']}`",
        f"- Counts: `{matched_count}/{len(events)}` matched, `{len(events) - matched_count}` mismatched, `first_difference={first_diff}`",
        "",
        "## Cases",
        "",
        "| Case | Stage | Classification | Exit | Elapsed (ms) | Matched |",
        "| --- | --- | --- | ---: | ---: | --- |",
    ]
    for ev in events:
        lines.append(
            f"| `{ev['case']}` | `{ev['stage']}` | `{ev['classification']}` | {ev['exit']} | {ev['elapsed_ms']} | `{ev['matched']}` |"
        )
    human_path = run_dir / "SUMMARY.md"
    human_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0 if first_diff is None else 1


if __name__ == "__main__":
    sys.exit(main())
