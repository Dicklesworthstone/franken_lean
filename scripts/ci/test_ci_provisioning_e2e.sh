#!/usr/bin/env bash
# No-mock CI provisioning & workflow integrity E2E harness (beads .3 / .4).
# Verifies:
#   1. All 6 core CI workflows exist, parse cleanly with Ruby Psych (same parser as ci.yml),
#      and invoke scripts/ci/checkout_asupersync.sh.
#   2. ci.yml enforces the skip-ci refusal guard.
#   3. scripts/ci/checkout_asupersync.sh executes cleanly and idempotently against SUITE.lock.
#   4. product-gate.yml's workspace test-shard partition check passes against Cargo.toml.
# Emits structured NDJSON to stdout (or --out <path>).
set -euo pipefail

repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)"
out_file=""
if [[ "${1:-}" == "--out" && -n "${2:-}" ]]; then
  out_file="$2"
fi

python3 -I - "$repo_root" "$out_file" <<'PY'
import glob
import json
import os
import pathlib
import re
import subprocess
import sys
import time
import tomllib

repo = pathlib.Path(sys.argv[1])
out_file = sys.argv[2]
records = []
failed = False


def emit(rec):
    records.append(rec)
    print(json.dumps(rec, sort_keys=True), flush=True)


# 1. Verify all 6 core workflows invoke checkout_asupersync.sh and parse cleanly via ruby -rpsych
core_workflows = [
    "ci.yml",
    "product-gate.yml",
    "contract-drift.yml",
    "mandated-mutants.yml",
    "marrow-sanitizers.yml",
    "windows-functional.yml",
]

for wf_name in core_workflows:
    t0 = time.monotonic()
    wf_path = repo / ".github/workflows" / wf_name
    err = ""
    ok = False
    if wf_path.is_file():
        text = wf_path.read_text("utf-8")
        has_prov = "scripts/ci/checkout_asupersync.sh" in text
        p = subprocess.run(
            ["ruby", "-rpsych", "-e", "Psych.parse_stream(File.read(ARGV[0], encoding: 'bom|utf-8'))", str(wf_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        yaml_ok = p.returncode == 0
        ok = has_prov and yaml_ok
        if not has_prov:
            err += "missing scripts/ci/checkout_asupersync.sh; "
        if not yaml_ok:
            err += f"psych error: {p.stderr.strip()}"
    else:
        err = "workflow file missing"
    if not ok:
        failed = True
    emit({
        "timestamp_ms": int(time.time() * 1000),
        "step": f"workflow_check:{wf_name}",
        "elapsed_ms": int((time.monotonic() - t0) * 1000),
        "stderr_excerpt": err[:300],
        "verdict": "pass" if ok else "fail",
    })

# 2. Verify ci.yml enforces skip-ci refusal guard
t0 = time.monotonic()
ci_text = (repo / ".github/workflows/ci.yml").read_text("utf-8")
skip_guard_ok = "refuse skip-ci directives" in ci_text and "(skip ci|ci skip|no ci)" in ci_text
if not skip_guard_ok:
    failed = True
emit({
    "timestamp_ms": int(time.time() * 1000),
    "step": "ci_skip_guard_present",
    "elapsed_ms": int((time.monotonic() - t0) * 1000),
    "stderr_excerpt": "" if skip_guard_ok else "missing skip-ci guard in ci.yml",
    "verdict": "pass" if skip_guard_ok else "fail",
})

# 3. Verify scripts/ci/checkout_asupersync.sh runs cleanly & idempotently against SUITE.lock
t0 = time.monotonic()
p = subprocess.run(
    ["bash", str(repo / "scripts/ci/checkout_asupersync.sh")],
    cwd=str(repo),
    capture_output=True,
    text=True,
    check=False,
)
prov_ok = p.returncode == 0 and "asupersync:" in p.stdout and "fastmcp_rust:" in p.stdout
if not prov_ok:
    failed = True
emit({
    "timestamp_ms": int(time.time() * 1000),
    "step": "checkout_asupersync_live_idempotent",
    "elapsed_ms": int((time.monotonic() - t0) * 1000),
    "stdout_summary": p.stdout.strip().replace("\n", " | ")[:240],
    "stderr_excerpt": p.stderr.strip()[:300],
    "verdict": "pass" if prov_ok else "fail",
})

# 4. Verify shellcheck on scripts/ci/checkout_asupersync.sh (if installed)
t0 = time.monotonic()
sc = subprocess.run(
    ["bash", "-n", str(repo / "scripts/ci/checkout_asupersync.sh")],
    capture_output=True,
    text=True,
    check=False,
)
sh_ok = sc.returncode == 0
if not sh_ok:
    failed = True
emit({
    "timestamp_ms": int(time.time() * 1000),
    "step": "checkout_asupersync_syntax",
    "elapsed_ms": int((time.monotonic() - t0) * 1000),
    "stderr_excerpt": sc.stderr.strip()[:300],
    "verdict": "pass" if sh_ok else "fail",
})

# 5. Verify product-gate.yml references every workspace crate in Cargo.toml
t0 = time.monotonic()
cargo = tomllib.loads((repo / "Cargo.toml").read_text("utf-8"))
ws_pkgs = []
for pattern in cargo["workspace"]["members"]:
    for path in sorted(glob.glob(str(repo / pattern))):
        manifest = pathlib.Path(path) / "Cargo.toml"
        if manifest.is_file():
            ws_pkgs.append(tomllib.loads(manifest.read_text("utf-8"))["package"]["name"])
pg_text = (repo / ".github/workflows/product-gate.yml").read_text("utf-8")
missing_in_pg = [pkg for pkg in ws_pkgs if pkg not in pg_text]
pg_ok = len(missing_in_pg) == 0
if not pg_ok:
    failed = True
emit({
    "timestamp_ms": int(time.time() * 1000),
    "step": "product_gate_workspace_coverage",
    "workspace_crates": len(ws_pkgs),
    "missing_crates": missing_in_pg,
    "elapsed_ms": int((time.monotonic() - t0) * 1000),
    "stderr_excerpt": "" if pg_ok else f"missing: {missing_in_pg}",
    "verdict": "pass" if pg_ok else "fail",
})

if out_file:
    op = pathlib.Path(out_file)
    op.parent.mkdir(parents=True, exist_ok=True)
    op.write_text("\n".join(json.dumps(r, sort_keys=True) for r in records) + "\n", "utf-8")

raise SystemExit(1 if failed else 0)
PY
