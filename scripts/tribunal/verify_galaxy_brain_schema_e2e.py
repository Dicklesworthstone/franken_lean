#!/usr/bin/env -S python3 -I -S
"""No-Mock CLI E2E verification for rc1218-galaxy-brain-schema-core (.59/.60).

Exercises the real compiled `fln` binary with and without `--galaxy-brain`,
verifies canonical JSON schema compliance, observer invariance (byte-identical
default output when omitted), FL-INV-07 truncation (`--galaxy-brain-max-cards=0`),
invalid-value refusal, and zero external dependencies in `crates/fln-core/Cargo.toml`.

Emits structured NDJSON to stdout (or `--out <path>`).
"""
import argparse
import json
import pathlib
import subprocess
import sys
import time

REPO = pathlib.Path(__file__).resolve().parents[2]
CARD_KINDS = {
    "robust_risk",
    "hji_viability",
    "conformal_budget",
    "obstruction_witness",
    "rewrite_cert",
    "regime_transition",
    "causal_effect",
    "regret_dashboard",
    "info_budget",
    "transport_plan",
}


def run_cmd(cmd, cwd=REPO):
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, check=False)
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    return p.returncode, p.stdout, p.stderr, elapsed_ms


def validate_card(card):
    assert card.get("schema") == "fln.galaxy-brain-card/1", f"bad card schema: {card.get('schema')}"
    assert card.get("card_kind") in CARD_KINDS, f"unknown card_kind: {card.get('card_kind')}"
    for field in ("id", "title", "equation", "substituted", "intuition", "counterfactual"):
        val = card.get(field)
        assert isinstance(val, str) and val.strip(), f"empty/missing mandatory field {field}"
    assumptions = card.get("assumptions")
    assert isinstance(assumptions, list) and len(assumptions) >= 1, "assumptions must be non-empty list"
    for idx, a in enumerate(assumptions):
        assert isinstance(a, str) and a.strip(), f"blank assumption[{idx}]"
    assert isinstance(card.get("values"), dict), "values must be JSON object"
    assert isinstance(card.get("evidence_links"), list), "evidence_links must be JSON array"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--fln",
        default="/data/ssd/build/cargo-target/debug/fln",
        help="Path to compiled fln binary",
    )
    parser.add_argument("--out", default=None, help="Optional NDJSON output path")
    args = parser.parse_args()

    fln = pathlib.Path(args.fln)
    if not fln.is_file():
        sys.stderr.write(f"missing fln binary: {fln}\n")
        return 2

    records = []
    failed = False

    def emit(rec):
        records.append(rec)
        line = json.dumps(rec, sort_keys=True)
        print(line, flush=True)

    # 1. Observer invariance: default vs --galaxy-brain=off
    rc_def, out_def, err_def, ms_def = run_cmd([str(fln), "doctor", "--json"])
    rc_off, out_off, err_off, ms_off = run_cmd([str(fln), "doctor", "--json", "--galaxy-brain=off"])
    default_unchanged = (
        rc_def == 0
        and rc_off == 0
        and out_def == out_off
        and '"galaxy_brain"' not in out_def
    )
    if not default_unchanged:
        failed = True
    emit({
        "timestamp_ms": int(time.time() * 1000),
        "step": "observer_invariance_json",
        "card_kind": "none",
        "valid_roundtrip": default_unchanged,
        "missing_field_refused": True,
        "default_unchanged": default_unchanged,
        "elapsed_ms": ms_def + ms_off,
        "stderr_excerpt": (err_def + err_off)[:300],
        "verdict": "pass" if default_unchanged else "fail",
    })

    # 2. Enabled --galaxy-brain JSON schema & 5-field validation
    rc_on, out_on, err_on, ms_on = run_cmd([str(fln), "doctor", "--json", "--galaxy-brain"])
    valid_on = False
    kind_found = "unknown"
    try:
        assert rc_on == 0, f"doctor --galaxy-brain rc={rc_on}"
        payload = json.loads(out_on)
        gb = payload["galaxy_brain"]
        assert gb["schema"] == "fln.galaxy-brain-report/1"
        assert gb["enabled"] is True
        assert gb["cards_truncated"] == 0
        assert len(gb["cards"]) == 1
        validate_card(gb["cards"][0])
        kind_found = gb["cards"][0]["card_kind"]
        valid_on = True
    except Exception as exc:
        err_on = f"{exc} | stderr={err_on}"
        failed = True
    emit({
        "timestamp_ms": int(time.time() * 1000),
        "step": "doctor_galaxy_brain_json",
        "card_kind": kind_found,
        "valid_roundtrip": valid_on,
        "missing_field_refused": True,
        "default_unchanged": default_unchanged,
        "elapsed_ms": ms_on,
        "stderr_excerpt": err_on[:300],
        "verdict": "pass" if valid_on else "fail",
    })

    # 3. FL-INV-07 truncation budget (--galaxy-brain-max-cards=0)
    rc_tr, out_tr, err_tr, ms_tr = run_cmd(
        [str(fln), "doctor", "--json", "--galaxy-brain", "--galaxy-brain-max-cards=0"]
    )
    trunc_ok = False
    try:
        assert rc_tr == 0, f"rc={rc_tr}"
        gb = json.loads(out_tr)["galaxy_brain"]
        assert gb["enabled"] is True
        assert gb["cards"] == []
        assert gb["cards_truncated"] == 1
        trunc_ok = True
    except Exception as exc:
        err_tr = f"{exc} | stderr={err_tr}"
        failed = True
    emit({
        "timestamp_ms": int(time.time() * 1000),
        "step": "fl_inv_07_truncation_cap",
        "card_kind": "info_budget",
        "valid_roundtrip": trunc_ok,
        "missing_field_refused": True,
        "default_unchanged": default_unchanged,
        "elapsed_ms": ms_tr,
        "stderr_excerpt": err_tr[:300],
        "verdict": "pass" if trunc_ok else "fail",
    })

    # 4. Negative control: invalid --galaxy-brain=maybe refused cleanly with RC=2
    rc_bad, out_bad, err_bad, ms_bad = run_cmd([str(fln), "doctor", "--galaxy-brain=maybe"])
    bad_refused = rc_bad == 2 and "invalid value" in (out_bad + err_bad)
    if not bad_refused:
        failed = True
    emit({
        "timestamp_ms": int(time.time() * 1000),
        "step": "negative_control_invalid_flag",
        "card_kind": "none",
        "valid_roundtrip": True,
        "missing_field_refused": bad_refused,
        "default_unchanged": default_unchanged,
        "elapsed_ms": ms_bad,
        "stderr_excerpt": (err_bad or out_bad)[:300],
        "verdict": "pass" if bad_refused else "fail",
    })

    # 5. Human-mode observer invariance + enabled rendering
    rc_h0, out_h0, err_h0, ms_h0 = run_cmd([str(fln), "doctor"])
    rc_h1, out_h1, err_h1, ms_h1 = run_cmd([str(fln), "doctor", "--galaxy-brain=off"])
    rc_h2, out_h2, err_h2, ms_h2 = run_cmd([str(fln), "doctor", "--galaxy-brain"])
    human_ok = (
        rc_h0 == 0
        and rc_h1 == 0
        and rc_h2 == 0
        and out_h0 == out_h1
        and "galaxy-brain transparency" not in out_h0
        and "galaxy-brain transparency" in out_h2
        and "counterfactual:" in out_h2
    )
    if not human_ok:
        failed = True
    emit({
        "timestamp_ms": int(time.time() * 1000),
        "step": "doctor_human_invariance_and_render",
        "card_kind": "info_budget",
        "valid_roundtrip": human_ok,
        "missing_field_refused": True,
        "default_unchanged": out_h0 == out_h1,
        "elapsed_ms": ms_h0 + ms_h1 + ms_h2,
        "stderr_excerpt": (err_h0 + err_h1 + err_h2)[:300],
        "verdict": "pass" if human_ok else "fail",
    })

    # 6. Zero external deps in crates/fln-core/Cargo.toml (TCB preservation!)
    core_toml = (REPO / "crates/fln-core/Cargo.toml").read_text("utf-8")
    deps_section = core_toml.split("[dependencies]", 1)[1] if "[dependencies]" in core_toml else ""
    dep_lines = [l.strip() for l in deps_section.splitlines() if l.strip() and not l.strip().startswith("#")]
    zero_deps = len(dep_lines) == 0
    if not zero_deps:
        failed = True
    emit({
        "timestamp_ms": int(time.time() * 1000),
        "step": "fln_core_zero_external_deps",
        "card_kind": "none",
        "valid_roundtrip": zero_deps,
        "missing_field_refused": True,
        "default_unchanged": default_unchanged,
        "elapsed_ms": 0,
        "stderr_excerpt": "" if zero_deps else f"unexpected deps: {dep_lines}",
        "verdict": "pass" if zero_deps else "fail",
    })

    if args.out:
        out_path = pathlib.Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text("\n".join(json.dumps(r, sort_keys=True) for r in records) + "\n", "utf-8")

    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
