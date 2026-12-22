#!/usr/bin/env bash
# Zero-mock campaign E2E runner for all 4 core budgeted product fuzz targets,
# HDD shrinking, T5 concolic guard solving, Family 27 submodular minimization,
# and all 12 ci/CAMPAIGN_OWNER_MATRIX.txt adapters (beads gtxv.11 & gtxv.12).
set -euo pipefail

ROOT="${FLN_REPO_ROOT:-/data/projects/franken_lean}"
BIN="${FLN_FUZZ_CAMPAIGNS_BIN:-/data/ssd/build/fln-u-target/release/fuzz-campaigns-e2e}"
EXECUTIONS="${FLN_FUZZ_EXECUTIONS:-10000}"
SEED="${FLN_FUZZ_SEED:-0x464C4E11}"
OUT_NDJSON="${FLN_FUZZ_OUT_NDJSON:-/data/ssd/tmp/fuzz_campaigns_e2e.ndjson}"
MATRIX="$ROOT/ci/CAMPAIGN_OWNER_MATRIX.txt"

if [ ! -x "$BIN" ]; then
  echo "error: compiled release binary missing or not executable: $BIN" >&2
  exit 2
fi
if [ ! -f "$MATRIX" ]; then
  echo "error: campaign owner matrix missing: $MATRIX" >&2
  exit 2
fi

# Assert 0 registered-only rows remain in ci/CAMPAIGN_OWNER_MATRIX.txt
registered_count="$(grep -Ec '^adapter .*\|[[:space:]]*registered[[:space:]]*\|' "$MATRIX" || true)"
if [ "$registered_count" -ne 0 ]; then
  echo "error: ci/CAMPAIGN_OWNER_MATRIX.txt still has $registered_count registered-only row(s)" >&2
  exit 1
fi

echo "=== [1/2] fuzz-campaigns-e2e self-verify (planted bugs, HDD, concolic, submodular, matrix) ==="
"$BIN" self-verify --repo-root "$ROOT"

echo "=== [2/2] fuzz-campaigns-e2e run-all (executions=$EXECUTIONS per fuzz target, seed=$SEED) ==="
"$BIN" run-all \
  --repo-root "$ROOT" \
  --executions "$EXECUTIONS" \
  --seed "$SEED" \
  --out-ndjson "$OUT_NDJSON"

line_count="$(wc -l < "$OUT_NDJSON" | tr -d ' ')"
if [ "$line_count" -ne 12 ]; then
  echo "error: expected 12 NDJSON adapter lines in $OUT_NDJSON, got $line_count" >&2
  exit 1
fi

echo "NDJSON written cleanly to $OUT_NDJSON ($line_count adapters, 0 registered-only rows in $MATRIX)"
