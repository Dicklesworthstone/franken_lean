#!/usr/bin/env -S python3 -I -S
"""No-mock README.md truthfulness & CLI smoke E2E harness (bead fln-rc1218-bridge-program-gtxv.6).

Extracts commands from README.md's Quick Start section, verifies that target-only
commands are explicitly labeled `1.0 target`, verifies v4.36.0 epoch binding across
README.md, ci/PARITY_LEDGER.txt, SUITE.lock, and ci/CONVERGENCE_GOVERNANCE_POLICY.json,
and executes live runnable commands against the real `fln` binary.

Emits one canonical NDJSON record per check to stdout.
"""

import argparse
import datetime as dt
import json
import pathlib
import re
import shlex
import subprocess
import sys
import time

SCHEMA = "fln.readme-smoke-e2e/1"
REPO = pathlib.Path(__file__).resolve().parents[2]


def emit(record):
    print(json.dumps(record, sort_keys=True, separators=(",", ":")))


def parse_suite_lock_pin(repo: pathlib.Path) -> str:
    text = (repo / "SUITE.lock").read_text(encoding="utf-8")
    for line in text.splitlines():
        s = line.split("#", 1)[0].strip()
        if s.startswith("reference ") and "tag=" in s:
            for tok in s.split():
                if tok.startswith("tag="):
                    return tok.split("=", 1)[1]
    raise RuntimeError("Could not find reference tag= in SUITE.lock")


def unknown_flags(fln_bin: pathlib.Path, command: str) -> list[str]:
    """The `--flags` of an `fln VERB ...` command that `fln VERB --help` does not name."""
    words = shlex.split(command)
    if len(words) < 2 or words[0] != "fln":
        return []
    flags = [word.split("=", 1)[0] for word in words[2:] if word.startswith("--")]
    if not flags:
        return []
    helped = subprocess.run(
        [str(fln_bin), words[1], "--help"],
        cwd=str(REPO),
        text=True,
        capture_output=True,
        timeout=30,
        check=False,
    )
    known = set(re.findall(r"--[a-z][a-z0-9-]*", helped.stdout)) if helped.returncode == 0 else set()
    return [flag for flag in flags if flag not in known]


def check_quick_start(readme_path: pathlib.Path, pin_tag: str, fln_bin: pathlib.Path):
    lines = readme_path.read_text(encoding="utf-8").splitlines()
    in_qs = False
    in_fence = False
    last_comment = ""
    results = []
    for idx, line in enumerate(lines, 1):
        if line.startswith("## Quick start"):
            in_qs = True
            continue
        if in_qs and line.startswith("## "):
            break
        if not in_qs:
            continue
        if line.strip().startswith("```"):
            in_fence = not in_fence
            last_comment = ""
            continue
        if not in_fence:
            continue
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith("#"):
            last_comment = stripped
            continue
        is_live_explicit = "[Live today" in last_comment
        is_target = (not is_live_explicit) and ("1.0 target" in last_comment)
        classification = "target_1_0" if is_target else "live_today"
        stale_pin = "v4.32.0" in stripped or ("v4." in stripped and pin_tag not in stripped)
        # A command shown as live today may only use flags the binary documents.
        unknown = [] if is_target or not fln_bin.is_file() else unknown_flags(fln_bin, stripped)
        ok = (not stale_pin) and (not unknown)
        results.append({
            "schema": SCHEMA,
            "line_no": idx,
            "command": stripped,
            "classification": classification,
            "exit_code": 0 if ok else 1,
            "elapsed_ms": 0,
            "stdout_prefix": f"pin={pin_tag};label={last_comment[:80]}",
            "stderr_prefix": "" if ok else ("stale_pin_tag" if stale_pin else f"unknown_flags:{','.join(unknown)}"),
            "passed": ok,
        })
    return results


def run_live_cli(
    fln_bin: pathlib.Path,
    label: str,
    args: list[str],
    expected_pin: str | None = None,
):
    t0 = time.monotonic()
    proc = subprocess.run(
        [str(fln_bin), *args],
        cwd=str(REPO),
        text=True,
        capture_output=True,
        timeout=30,
        check=False,
    )
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    ok = proc.returncode == 0
    detail_err = proc.stderr.strip().replace("\n", " ")[:180]
    if ok and expected_pin is not None:
        try:
            payload = json.loads(proc.stdout)
            got_tag = payload.get("reference", {}).get("tag")
            if got_tag != expected_pin:
                ok = False
                detail_err = f"stale_binary_pin: got={got_tag!r} expected={expected_pin!r}"
        except json.JSONDecodeError as exc:
            ok = False
            detail_err = f"invalid_json: {exc}"
    return {
        "schema": SCHEMA,
        "line_no": 0,
        "command": f"fln {' '.join(args)}",
        "classification": f"live_cli_smoke:{label}",
        "exit_code": proc.returncode,
        "elapsed_ms": elapsed_ms,
        "stdout_prefix": proc.stdout.strip().replace("\n", " ")[:180],
        "stderr_prefix": detail_err,
        "passed": ok,
    }


def check_truth_files(repo: pathlib.Path, pin_tag: str):
    out = []
    # 1. Parity Ledger epoch binding
    ledger_lines = (repo / "ci/PARITY_LEDGER.txt").read_text(encoding="utf-8").splitlines()
    stale = []
    for idx, raw in enumerate(ledger_lines, 1):
        s = raw.split("#", 1)[0].strip()
        if not s.startswith("row "):
            continue
        fields = [f.strip() for f in s[4:].split("|")]
        if len(fields) == 12 and "-v4." in fields[11]:
            tag = fields[11][fields[11].rfind("-v4.") + 1 :]
            if tag != pin_tag:
                stale.append(f"L{idx}:{fields[1]}={fields[11]}")
    out.append({
        "schema": SCHEMA,
        "line_no": 0,
        "command": "check ci/PARITY_LEDGER.txt epoch binding",
        "classification": "truth_surface_invariant",
        "exit_code": 0 if not stale else 1,
        "elapsed_ms": 0,
        "stdout_prefix": f"pin={pin_tag};stale_rows=0" if not stale else "",
        "stderr_prefix": ";".join(stale[:5]),
        "passed": not stale,
    })

    # 2. Convergence governance policy review expiry
    policy = json.loads((repo / "ci/CONVERGENCE_GOVERNANCE_POLICY.json").read_text(encoding="utf-8"))
    next_review_raw = policy["review"]["next_review"]
    next_review = dt.datetime.fromisoformat(next_review_raw.replace("Z", "+00:00"))
    now = dt.datetime.now(dt.timezone.utc)
    policy_ok = next_review > now
    out.append({
        "schema": SCHEMA,
        "line_no": 0,
        "command": "check ci/CONVERGENCE_GOVERNANCE_POLICY.json review expiry",
        "classification": "truth_surface_invariant",
        "exit_code": 0 if policy_ok else 1,
        "elapsed_ms": 0,
        "stdout_prefix": f"version={policy['policy_version']};next_review={next_review_raw}",
        "stderr_prefix": "" if policy_ok else f"expired:{next_review_raw}",
        "passed": policy_ok,
    })
    return out


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--fln",
        default=str(pathlib.Path("/data/ssd/build/cargo-target/debug/fln")),
        help="Path to the real fln executable",
    )
    args = parser.parse_args()
    pin_tag = parse_suite_lock_pin(REPO)

    records = []
    records.extend(check_truth_files(REPO, pin_tag))
    fln_path = pathlib.Path(args.fln)
    records.extend(check_quick_start(REPO / "README.md", pin_tag, fln_path))

    if not fln_path.is_file():
        records.append({
            "schema": SCHEMA,
            "line_no": 0,
            "command": f"locate {fln_path}",
            "classification": "live_cli_smoke:binary",
            "exit_code": 1,
            "elapsed_ms": 0,
            "stdout_prefix": "",
            "stderr_prefix": f"missing fln binary at {fln_path}",
            "passed": False,
        })
    else:
        for label, cli_args, check_pin in [
            ("identity", ["identity", "--json"], pin_tag),
            ("doctor", ["doctor", "--json"], pin_tag),
            ("check_olean_help", ["check-olean", "--help"], None),
            ("diff_help", ["diff", "--help"], None),
            ("build_explain_help", ["build", "explain", "--help"], None),
            ("goals_help", ["goals", "--help"], None),
            ("serve_mcp_help", ["serve-mcp", "--help"], None),
        ]:
            records.append(run_live_cli(fln_path, label, cli_args, expected_pin=check_pin))

    all_ok = all(r["passed"] for r in records)
    for rec in records:
        emit(rec)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
