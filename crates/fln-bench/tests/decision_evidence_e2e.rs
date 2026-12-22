//! Verification of `fln-bench`'s zero-fork `franken-decision`/`franken-evidence`/`franken-kernel`
//! gate decision contract (bead `U2-T`).

#![forbid(unsafe_code)]

use fln_bench::decision_evidence::BenchGateDecisionContract;
use franken_decision::{EvalContext, Posterior};
use franken_kernel::{DecisionId, TraceId};

fn context(decision: u128, ts_unix_ms: u64, calibration_score: f64) -> EvalContext {
    EvalContext {
        calibration_score,
        e_process: 1.1,
        ci_width: 0.08,
        decision_id: DecisionId::from_raw(decision),
        trace_id: TraceId::from_parts(ts_unix_ms, 200),
        ts_unix_ms,
    }
}

#[test]
fn bench_gate_decision_contract_selects_adaptive_and_falls_back_on_drift() {
    let contract = BenchGateDecisionContract::standard("fln.bench.pg1_gate", 1);
    assert_eq!(contract.policy_id().name(), "fln.bench.pg1_gate");
    assert_eq!(contract.policy_id().version(), 1);

    let stable = Posterior::new(vec![0.95, 0.05]).expect("valid posterior");
    let (out_ok, ledger_ok) = contract
        .evaluate_gate(&stable, &context(100, 1_700_000_000_000, 0.96))
        .expect("stable gate eval");
    assert!(!out_ok.fallback_active);
    assert_eq!(out_ok.action_name, "adaptive_fastpath");
    assert!(ledger_ok.is_valid());

    // Regressed regime switches to conservative_baseline via expected loss.
    let regressed = Posterior::new(vec![0.10, 0.90]).expect("valid posterior");
    let (out_reg, ledger_reg) = contract
        .evaluate_gate(&regressed, &context(101, 1_700_000_000_001, 0.96))
        .expect("regressed gate eval");
    assert!(!out_reg.fallback_active);
    assert_eq!(out_reg.action_name, "conservative_baseline");
    assert!(ledger_reg.is_valid());

    // Calibration drift forces fallback_active == true even when posterior says stable.
    let (out_drift, ledger_drift) = contract
        .evaluate_gate(&stable, &context(102, 1_700_000_000_002, 0.50))
        .expect("drifted gate eval");
    assert!(out_drift.fallback_active);
    assert_eq!(out_drift.action_name, "conservative_baseline");
    assert!(ledger_drift.is_valid());
}
