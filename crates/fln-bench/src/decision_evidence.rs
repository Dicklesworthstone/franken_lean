//! Zero-fork FrankenSuite decision & evidence ledger adapter for `fln-bench` (bead `U2`).
//!
//! Directly consumes the `SUITE.lock`-pinned `franken-decision`, `franken-evidence`,
//! and `franken-kernel` crates (no forked contract/ledger types) so benchmark
//! regression and policy-drift evaluations emit canonical [`EvidenceLedger`] rows.

use franken_decision::{
    DecisionContract, DecisionOutcome, EvalContext, FallbackPolicy, LossMatrix, Posterior,
    UpdatePosteriorError, ValidationError, evaluate,
};
use franken_evidence::EvidenceLedger;
use franken_kernel::PolicyId;

/// Decision contract governing whether a benchmark gate keeps an adaptive
/// optimization active or rolls back to its conservative baseline.
#[derive(Debug, Clone)]
pub struct BenchGateDecisionContract {
    policy_id: PolicyId,
    states: Vec<String>,
    actions: Vec<String>,
    losses: LossMatrix,
    policy: FallbackPolicy,
}

impl BenchGateDecisionContract {
    /// Construct the standard two-state benchmark gate contract.
    pub fn standard(policy_name: impl Into<String>, policy_version: u32) -> Self {
        let states = vec!["stable_regime".to_owned(), "regressed_regime".to_owned()];
        let actions = vec![
            "conservative_baseline".to_owned(),
            "adaptive_fastpath".to_owned(),
        ];
        let losses = LossMatrix::new(
            states.clone(),
            actions.clone(),
            vec![
                // stable_regime: conservative misses speedup (4.0), adaptive wins (1.0)
                4.0, 1.0,
                // regressed_regime: conservative safe (2.0), adaptive ships regression (20.0)
                2.0, 20.0,
            ],
        )
        .expect("standard bench gate loss matrix is statically valid");
        Self {
            policy_id: PolicyId::new(policy_name, policy_version),
            states,
            actions,
            losses,
            policy: FallbackPolicy::default(),
        }
    }

    /// The canonical `franken-kernel` policy identifier.
    pub const fn policy_id(&self) -> &PolicyId {
        &self.policy_id
    }

    /// Evaluate the gate contract deterministically and emit its validated [`EvidenceLedger`].
    pub fn evaluate_gate(
        &self,
        posterior: &Posterior,
        context: &EvalContext,
    ) -> Result<(DecisionOutcome, EvidenceLedger), ValidationError> {
        let outcome = evaluate(self, posterior, context)?;
        let ledger = outcome.audit_entry.to_evidence_ledger();
        Ok((outcome, ledger))
    }
}

impl DecisionContract for BenchGateDecisionContract {
    fn name(&self) -> &str {
        self.policy_id.name()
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
        0
    }

    fn fallback_policy(&self) -> &FallbackPolicy {
        &self.policy
    }
}
