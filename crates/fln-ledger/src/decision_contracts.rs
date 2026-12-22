//! Canonical FrankenLean decision contracts wired directly to the pinned
//! FrankenSuite `franken-decision`, `franken-evidence`, and `franken-kernel`
//! crates (zero forking, `§0.4` + `§0.19`, bead `U2`).
//!
//! Operational crates outside `fln-kernel`'s dependency closure (`fln-bench`,
//! `fln-ledger`, `fln-cli`) use these contracts so every adaptive routing,
//! batching, or tier-up decision carries:
//!
//! * an explicit finite non-negative [`LossMatrix`],
//! * a Bayesian [`Posterior`] update rule,
//! * a fail-closed [`FallbackPolicy`] that snaps to a conservative baseline on
//!   calibration drift, e-process breach, or confidence-interval widening, and
//! * a validated [`EvidenceLedger`] record emitted via `franken-evidence`.

use franken_decision::{
    DecisionContract, DecisionOutcome, EvalContext, FallbackPolicy, LossMatrix, Posterior,
    UpdatePosteriorError, ValidationError, evaluate,
};
use franken_evidence::EvidenceLedger;
use franken_kernel::{DecisionId, TraceId};

/// Global operational rollback switch (`--policy-mode conservative|adaptive`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PolicyMode {
    /// Run expected-loss Bayesian contracts with live [`FallbackPolicy`] guards.
    #[default]
    Adaptive,
    /// Force every contract to its deterministic conservative fallback action.
    Conservative,
}

impl PolicyMode {
    /// Parse `--policy-mode` CLI values deterministically.
    pub fn parse_flag(raw: &str) -> Option<Self> {
        match raw {
            "adaptive" => Some(Self::Adaptive),
            "conservative" => Some(Self::Conservative),
            _ => None,
        }
    }
}

/// Reusable two-state expected-loss contract backed directly by [`franken_decision`].
#[derive(Debug, Clone)]
pub struct TwoStateLossContract {
    name: &'static str,
    states: Vec<String>,
    actions: Vec<String>,
    losses: LossMatrix,
    fallback_action: usize,
    policy: FallbackPolicy,
}

impl TwoStateLossContract {
    /// Construct a validated two-state contract with conservative `fallback_action`.
    pub fn new(
        name: &'static str,
        states: [&str; 2],
        actions: [&str; 2],
        row_major_losses: [f64; 4],
        fallback_action: usize,
        policy: FallbackPolicy,
    ) -> Result<Self, ValidationError> {
        let state_names: Vec<String> = states.into_iter().map(str::to_owned).collect();
        let action_names: Vec<String> = actions.into_iter().map(str::to_owned).collect();
        let losses = LossMatrix::new(
            state_names.clone(),
            action_names.clone(),
            row_major_losses.to_vec(),
        )?;
        Ok(Self {
            name,
            states: state_names,
            actions: action_names,
            losses,
            fallback_action,
            policy,
        })
    }

    /// Starter contract 1: Crucible K1-only vs K2 glued-NbE acceleration routing.
    ///
    /// States: `["easy_defeq", "deep_defeq"]`.
    /// Actions: `["k1_only", "k2_nbe_accel"]` (conservative fallback: `"k1_only"`).
    pub fn k2_routing() -> Self {
        Self::new(
            "fln.k2_routing/1",
            ["easy_defeq", "deep_defeq"],
            ["k1_only", "k2_nbe_accel"],
            [
                // easy_defeq: k1_only cheap (1.0), k2 setup overhead (4.0)
                1.0, 4.0, // deep_defeq: k1_only slow (12.0), k2_nbe_accel fast (2.0)
                12.0, 2.0,
            ],
            0,
            FallbackPolicy::default(),
        )
        .expect("starter k2_routing loss matrix is statically valid")
    }

    /// Starter contract 2: Ledger/Lantern OCC speculative batching vs serialized commit.
    ///
    /// States: `["low_contention", "high_contention"]`.
    /// Actions: `["serialized_conservative", "speculative_batch"]` (fallback: `"serialized_conservative"`).
    pub fn occ_batching() -> Self {
        Self::new(
            "fln.occ_batching/1",
            ["low_contention", "high_contention"],
            ["serialized_conservative", "speculative_batch"],
            [
                // low_contention: serialized slower (5.0), speculative fast (1.0)
                5.0, 1.0,
                // high_contention: serialized steady (3.0), speculative abort storm (15.0)
                3.0, 15.0,
            ],
            0,
            FallbackPolicy::default(),
        )
        .expect("starter occ_batching loss matrix is statically valid")
    }

    /// Starter contract 3: Golem FLBC interpreter vs Iron-JIT tier-up.
    ///
    /// States: `["cold_or_rare", "hot_loop"]`.
    /// Actions: `["golem_flbc_interp", "iron_jit_tier_up"]` (fallback: `"golem_flbc_interp"`).
    pub fn jit_tier_up() -> Self {
        Self::new(
            "fln.jit_tier_up/1",
            ["cold_or_rare", "hot_loop"],
            ["golem_flbc_interp", "iron_jit_tier_up"],
            [
                // cold_or_rare: interpreter cheap (1.0), JIT compile waste (8.0)
                1.0, 8.0, // hot_loop: interpreter slow (16.0), Iron-JIT fast (2.0)
                16.0, 2.0,
            ],
            0,
            FallbackPolicy::default(),
        )
        .expect("starter jit_tier_up loss matrix is statically valid")
    }
}

impl DecisionContract for TwoStateLossContract {
    fn name(&self) -> &str {
        self.name
    }

    fn state_space(&self) -> &[String] {
        &self.states
    }

    fn action_set(&self) -> &[String] {
        &self.actions
    }

    fn loss_matrix(&self) -> &LossMatrix {
        &self.losses
    }

    fn update_posterior(
        &self,
        posterior: &mut Posterior,
        state_index: usize,
    ) -> Result<(), UpdatePosteriorError> {
        let state_count = self.states.len();
        if posterior.len() != state_count {
            return Err(UpdatePosteriorError::LengthMismatch {
                expected: state_count,
                actual: posterior.len(),
            });
        }
        if state_index >= state_count {
            return Err(UpdatePosteriorError::ObservationOutOfRange {
                observation: state_index,
                state_count,
            });
        }
        let mut likelihoods = vec![0.1; state_count];
        likelihoods[state_index] = 0.9;
        posterior.bayesian_update(&likelihoods);
        Ok(())
    }

    fn choose_action(&self, posterior: &Posterior) -> usize {
        self.losses.bayes_action(posterior)
    }

    fn fallback_action(&self) -> usize {
        self.fallback_action
    }

    fn fallback_policy(&self) -> &FallbackPolicy {
        &self.policy
    }
}

/// Deterministic helper to build an [`EvalContext`] from explicit logical/trace IDs.
pub fn deterministic_eval_context(
    decision_id_raw: u128,
    trace_id_raw: u128,
    ts_unix_ms: u64,
    calibration_score: f64,
    e_process: f64,
    ci_width: f64,
) -> EvalContext {
    EvalContext {
        calibration_score,
        e_process,
        ci_width,
        decision_id: DecisionId::from_raw(decision_id_raw),
        trace_id: TraceId::from_parts(ts_unix_ms, trace_id_raw),
        ts_unix_ms,
    }
}

/// Evaluate `contract` under `mode` and return both the [`DecisionOutcome`] and its
/// validated [`EvidenceLedger`] entry.
///
/// Under [`PolicyMode::Conservative`], calibration is forced to `0.0` so
/// `franken_decision::evaluate` unconditionally engages `fallback_active == true`
/// and selects `contract.fallback_action()`.
pub fn evaluate_with_evidence<C: DecisionContract>(
    contract: &C,
    posterior: &Posterior,
    ctx: &EvalContext,
    mode: PolicyMode,
) -> Result<(DecisionOutcome, EvidenceLedger), ValidationError> {
    let effective_ctx = match mode {
        PolicyMode::Adaptive => ctx.clone(),
        PolicyMode::Conservative => {
            let mut forced = ctx.clone();
            forced.calibration_score = 0.0;
            forced
        }
    };
    let outcome = evaluate(contract, posterior, &effective_ctx)?;
    let ledger = outcome.audit_entry.to_evidence_ledger();
    debug_assert!(
        ledger.is_valid(),
        "franken-decision audit entry must emit valid EvidenceLedger"
    );
    Ok((outcome, ledger))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn starter_contracts_select_bayes_optimal_actions_and_fallback_on_drift() {
        let k2 = TwoStateLossContract::k2_routing();
        let deep_post = Posterior::new(vec![0.1, 0.9]).unwrap();
        let healthy = deterministic_eval_context(1, 1, 1_700_000_000_000, 0.95, 1.2, 0.1);
        let (out, ledger) =
            evaluate_with_evidence(&k2, &deep_post, &healthy, PolicyMode::Adaptive).unwrap();
        assert!(!out.fallback_active);
        assert_eq!(out.action_name, "k2_nbe_accel");
        assert!(ledger.is_valid());

        // Inject +30% calibration drift (0.95 -> 0.65 < 0.70 threshold) -> snaps to k1_only!
        let drifted = deterministic_eval_context(2, 1, 1_700_000_000_001, 0.65, 1.2, 0.1);
        let (out_drift, ledger_drift) =
            evaluate_with_evidence(&k2, &deep_post, &drifted, PolicyMode::Adaptive).unwrap();
        assert!(out_drift.fallback_active);
        assert_eq!(out_drift.action_name, "k1_only");
        assert!(ledger_drift.is_valid());

        // Conservative rollback flag forces fallback even when healthy.
        let (out_cons, _) =
            evaluate_with_evidence(&k2, &deep_post, &healthy, PolicyMode::Conservative).unwrap();
        assert!(out_cons.fallback_active);
        assert_eq!(out_cons.action_name, "k1_only");
    }
}
