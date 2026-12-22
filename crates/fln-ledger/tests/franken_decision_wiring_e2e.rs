//! End-to-end verification of zero-fork `franken-decision`, `franken-evidence`,
//! and `franken-kernel` starter contracts + drift fallback + negative mutant (bead `U2-T`).

#![forbid(unsafe_code)]

use fln_ledger::decision_contracts::{
    PolicyMode, TwoStateLossContract, deterministic_eval_context, evaluate_with_evidence,
};
use franken_decision::{DecisionContract, FallbackPolicy, Posterior, evaluate};
use franken_evidence::EvidenceLedgerBuilder;

/// Negative mutant contract whose fallback policy is deliberately weakened to `0.0`
/// (disabling calibration-drift fallback). Used to prove our drift harness catches
/// a disabled-fallback bug immediately.
struct DisabledFallbackMutant {
    inner: TwoStateLossContract,
    disabled_policy: FallbackPolicy,
}

impl DecisionContract for DisabledFallbackMutant {
    fn name(&self) -> &str {
        self.inner.name()
    }
    fn state_space(&self) -> &[String] {
        self.inner.state_space()
    }
    fn action_set(&self) -> &[String] {
        self.inner.action_set()
    }
    fn loss_matrix(&self) -> &franken_decision::LossMatrix {
        self.inner.loss_matrix()
    }
    fn update_posterior(
        &self,
        posterior: &mut Posterior,
        state_index: usize,
    ) -> Result<(), franken_decision::UpdatePosteriorError> {
        self.inner.update_posterior(posterior, state_index)
    }
    fn choose_action(&self, posterior: &Posterior) -> usize {
        self.inner.choose_action(posterior)
    }
    fn fallback_action(&self) -> usize {
        self.inner.fallback_action()
    }
    fn fallback_policy(&self) -> &FallbackPolicy {
        &self.disabled_policy
    }
}

#[test]
fn starter_contracts_drift_fallback_and_mutant_kill_e2e() {
    let contracts = [
        (
            TwoStateLossContract::k2_routing(),
            "k2_nbe_accel",
            "k1_only",
        ),
        (
            TwoStateLossContract::occ_batching(),
            "speculative_batch",
            "serialized_conservative",
        ),
        (
            TwoStateLossContract::jit_tier_up(),
            "iron_jit_tier_up",
            "golem_flbc_interp",
        ),
    ];

    let healthy_ctx = deterministic_eval_context(10, 100, 1_700_000_000_000, 0.95, 1.0, 0.1);
    // +30% calibration drift shift (0.95 -> 0.65, below default 0.70 threshold).
    let drifted_ctx = deterministic_eval_context(11, 100, 1_700_000_000_001, 0.65, 1.0, 0.1);

    for (idx, (contract, expected_adaptive, expected_fallback)) in contracts.iter().enumerate() {
        let mut post = Posterior::uniform(2);
        // For occ_batching, state 0 is low_contention (speculative wins);
        // for k2_routing and jit_tier_up, state 1 is deep/hot (accelerated wins).
        let target_state = if idx == 1 { 0 } else { 1 };
        contract
            .update_posterior(&mut post, target_state)
            .expect("valid posterior update");
        contract
            .update_posterior(&mut post, target_state)
            .expect("second reinforcing posterior update");

        // 1. Healthy regime chooses accelerated/speculative action with valid EvidenceLedger.
        let (out_ok, ledger_ok) =
            evaluate_with_evidence(contract, &post, &healthy_ctx, PolicyMode::Adaptive)
                .expect("healthy eval");
        assert!(!out_ok.fallback_active);
        assert_eq!(out_ok.action_name, *expected_adaptive);
        assert!(ledger_ok.is_valid());

        // 2. +30% calibration drift forces fallback_active == true & conservative action.
        let (out_drift, ledger_drift) =
            evaluate_with_evidence(contract, &post, &drifted_ctx, PolicyMode::Adaptive)
                .expect("drifted eval");
        assert!(
            out_drift.fallback_active,
            "{} must activate fallback on +30% calibration drift",
            contract.name()
        );
        assert_eq!(out_drift.action_name, *expected_fallback);
        assert!(ledger_drift.is_valid());

        // 3. Conservative rollback switch forces fallback even when healthy.
        let (out_cons, ledger_cons) =
            evaluate_with_evidence(contract, &post, &healthy_ctx, PolicyMode::Conservative)
                .expect("conservative eval");
        assert!(out_cons.fallback_active);
        assert_eq!(out_cons.action_name, *expected_fallback);
        assert!(ledger_cons.is_valid());
    }

    // 4. Negative mutant: disabled FallbackPolicy fails to engage on +30% drift -> caught!
    let mutant = DisabledFallbackMutant {
        inner: TwoStateLossContract::k2_routing(),
        disabled_policy: FallbackPolicy::new(0.0, 1_000.0, 100.0).unwrap(),
    };
    let deep_post = Posterior::new(vec![0.05, 0.95]).unwrap();
    let mutant_out = evaluate(&mutant, &deep_post, &drifted_ctx).expect("mutant eval");
    assert!(
        !mutant_out.fallback_active && mutant_out.action_name == "k2_nbe_accel",
        "disabled-fallback mutant MUST fail the drift-guard assertion so our test proves non-vacuity"
    );

    // 5. Direct EvidenceLedgerBuilder round-trip (zero-fork franken-evidence API).
    let manual_ledger = EvidenceLedgerBuilder::new()
        .ts_unix_ms(1_700_000_000_001)
        .component("fln-ledger.u2")
        .action("k1_only")
        .posterior(vec![0.05, 0.95])
        .expected_loss("k1_only", 11.45)
        .expected_loss("k2_nbe_accel", 2.10)
        .chosen_expected_loss(11.45)
        .calibration_score(0.65)
        .fallback_active(true)
        .top_feature("calibration_drift", -0.30)
        .build()
        .expect("EvidenceLedgerBuilder produces valid ledger");
    assert!(manual_ledger.is_valid());
    assert!(manual_ledger.fallback_active);
}
