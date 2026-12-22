#!/usr/bin/env -S python3 -I -S
"""Zero-mock same-invocation E2E verifier for unified 14-gate `fln-bench`
(beads `fln-rc1218-bridge-program-gtxv.47` & `.48`).

Exercises compiled release `fln-bench`, compiled release `fln check-olean`, and
pinned live Reference `leanchecker` (v4.36.0) over the real v4.36.0
`Init/Prelude.olean` artifact in alternating A/B/A/B trials inside one invocation,
verifies flamegraph & Galaxy-Brain cards & `fln-bench validate-bundle`, proves
anti-gaming refusals via live CLI negative controls, and emits structured NDJSON.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

REQUIRED_NDJSON_FIELDS = (
    "gate",
    "trials",
    "fln_median_ms",
    "ref_median_ms",
    "ratio",
    "e_value",
    "flame_bytes",
    "verdict",
    "cvar_095_ms",
    "evt_shape_xi",
    "bocpd_changepoint_prob",
    "conformal_recalibrated",
)


def run_cmd(cmd: list[str], cwd: Path, check: bool = True) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        text=True,
        capture_output=True,
        check=False,
    )
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--repo-root",
        type=Path,
        default=Path("/data/projects/franken_lean"),
    )
    ap.add_argument(
        "--fln-bench-bin",
        type=Path,
        default=Path("/data/ssd/build/fln-u-target/release/fln-bench"),
    )
    ap.add_argument(
        "--fln-bin",
        type=Path,
        default=Path("/data/ssd/build/fln-u-target/release/fln"),
    )
    ap.add_argument(
        "--ref-toolchain",
        type=Path,
        default=Path("/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.36.0"),
    )
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=Path("/data/ssd/tmp/fln_bench_e2e_pg1"),
    )
    ap.add_argument(
        "--out-ndjson",
        type=Path,
        default=Path("/data/ssd/tmp/fln_bench_e2e_pg1.ndjson"),
    )
    ap.add_argument("--min-trials", type=int, default=3)
    ap.add_argument("--max-trials", type=int, default=5)
    ap.add_argument("--warmup", type=int, default=1)
    args = ap.parse_args()

    repo = args.repo_root.resolve()
    suite_lock = repo / "SUITE.lock"
    leanchecker = args.ref_toolchain / "bin" / "leanchecker"
    lean_lib = args.ref_toolchain / "lib" / "lean"
    prelude_olean = lean_lib / "Init" / "Prelude.olean"

    for p in (args.fln_bench_bin, args.fln_bin, leanchecker, prelude_olean, suite_lock):
        if not p.is_file():
            raise FileNotFoundError(f"required real artifact/binary missing: {p}")

    # 1. Verify `fln-bench list-gates` reports all 14 Plan §19.2 gates
    gates_proc = run_cmd([str(args.fln_bench_bin), "list-gates"], cwd=repo)
    gate_lines = [ln for ln in gates_proc.stdout.splitlines() if ln.strip()]
    if len(gate_lines) != 14:
        raise AssertionError(f"expected 14 gates from list-gates, got {len(gate_lines)}")

    # 2. Verify `fln-bench --gate PG-1 --dry-run` succeeds cleanly
    dry_proc = run_cmd(
        [
            str(args.fln_bench_bin),
            "--gate",
            "PG-1",
            "--dry-run",
            "--suite-lock",
            str(suite_lock),
        ],
        cwd=repo,
    )
    dry_obj = json.loads(dry_proc.stdout.strip())
    assert dry_obj["gate"] == "PG-1", dry_obj
    assert dry_obj["status"] == "ready", dry_obj

    # 3. Run real same-invocation alternating PG-1 benchmark: fln check-olean vs leanchecker on Init.Prelude
    bundle_dir = args.out_dir / "pg1_live_bundle"
    bundle_dir.mkdir(parents=True, exist_ok=True)
    bench_cmd = [
        str(args.fln_bench_bin),
        "--gate",
        "PG-1",
        "--run-id",
        "e2e-pg1-prelude",
        "--workload-id",
        "v4.36.0-init-prelude-recheck",
        "--candidate",
        str(args.fln_bin),
        "--candidate-arg",
        "check-olean",
        "--candidate-arg",
        "--json",
        "--candidate-arg",
        str(prelude_olean),
        "--reference",
        str(leanchecker),
        "--reference-arg",
        "Init.Prelude",
        "--reference-env",
        f"LEAN_PATH={lean_lib}",
        "--source",
        str(prelude_olean),
        "--cache-posture",
        "warm",
        "--warmup",
        str(args.warmup),
        "--min-trials",
        str(args.min_trials),
        "--max-trials",
        str(args.max_trials),
        "--alpha",
        "0.01",
        "--allow-shared-host",
        "--suite-lock",
        str(suite_lock),
        "--out-dir",
        str(bundle_dir),
    ]
    run_proc = run_cmd(bench_cmd, cwd=repo)
    summary_line = run_proc.stdout.strip().splitlines()[-1]
    summary = json.loads(summary_line)

    for field in REQUIRED_NDJSON_FIELDS:
        if field not in summary:
            raise AssertionError(f"missing required NDJSON field `{field}` in {summary}")
    assert summary["gate"] == "PG-1", summary
    assert summary["trials"] >= args.min_trials, summary
    assert summary["fln_median_ms"] > 0.0, summary
    assert summary["ref_median_ms"] is not None and summary["ref_median_ms"] > 0.0, summary
    assert summary["ratio"] is not None and summary["ratio"] > 0.0, summary
    assert summary["flame_bytes"] > 0, summary
    assert summary["claim_state"] == "OBSERVED", summary
    assert summary["comparator_posture"] == "same-invocation-live-reference", summary

    # 4. Validate persisted bundle JSON, flame SVG, Galaxy-Brain cards, and CLI `validate-bundle --require-observed`
    bundle_json_path = bundle_dir / "gate_bundle.json"
    flame_svg_path = bundle_dir / "flamegraph.svg"
    bundle_obj = json.loads(bundle_json_path.read_text(encoding="utf-8"))
    flame_svg = flame_svg_path.read_text(encoding="utf-8")
    assert "<svg" in flame_svg and "</svg>" in flame_svg, "invalid SVG flamegraph"
    assert len(flame_svg.encode("utf-8")) == summary["flame_bytes"]

    card_kinds = {c["card_kind"] for c in bundle_obj["galaxy_brain_cards"]}
    assert "robust_risk" in card_kinds and "regime_transition" in card_kinds, card_kinds

    val_proc = run_cmd(
        [
            str(args.fln_bench_bin),
            "validate-bundle",
            str(bundle_dir),
            "--suite-lock",
            str(suite_lock),
            "--require-observed",
        ],
        cwd=repo,
    )
    assert "VALID_GATE_BUNDLE" in val_proc.stdout, val_proc.stdout

    # 5. Live CLI negative control: tamper flame artifact to 0 bytes in a separate copy & prove refusal
    tamper_dir = args.out_dir / "pg1_tampered_noflame"
    tamper_dir.mkdir(parents=True, exist_ok=True)
    for fname in (
        "gate_bundle.json",
        "candidate.bundle.bin",
        "reference.bundle.bin",
        "flamegraph.folded",
    ):
        shutil.copy2(bundle_dir / fname, tamper_dir / fname)
    (tamper_dir / "flamegraph.svg").write_bytes(b"")
    tamper_proc = run_cmd(
        [
            str(args.fln_bench_bin),
            "validate-bundle",
            str(tamper_dir),
            "--suite-lock",
            str(suite_lock),
            "--require-observed",
        ],
        cwd=repo,
        check=False,
    )
    if tamper_proc.returncode == 0 or "FLN-GATE-NO-FLAME" not in tamper_proc.stderr:
        raise AssertionError(
            f"expected FLN-GATE-NO-FLAME refusal, got rc={tamper_proc.returncode}, stderr={tamper_proc.stderr}"
        )

    # 6. Write deterministic NDJSON log
    args.out_ndjson.parent.mkdir(parents=True, exist_ok=True)
    summary["validate_bundle_ok"] = True
    summary["negative_control_noflame_refused"] = True
    summary["gates_registered"] = len(gate_lines)
    summary["galaxy_brain_card_kinds"] = sorted(card_kinds)
    args.out_ndjson.write_text(json.dumps(summary, sort_keys=True) + "\n", encoding="utf-8")

    print(
        f"FLN_BENCH_E2E gate={summary['gate']} gates=14/14 trials={summary['trials']} "
        f"fln_median_ms={summary['fln_median_ms']:.2f} ref_median_ms={summary['ref_median_ms']:.2f} "
        f"ratio={summary['ratio']:.3f}x e_value={summary['e_value']:.3f} "
        f"cvar_095_ms={summary['cvar_095_ms']:.2f} evt_shape_xi={summary['evt_shape_xi']:.3f} "
        f"bocpd_cp={summary['bocpd_changepoint_prob']:.3f} conformal_recal={summary['conformal_recalibrated']} "
        f"flame_bytes={summary['flame_bytes']} verdict={summary['verdict']} validate_ok=True"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
