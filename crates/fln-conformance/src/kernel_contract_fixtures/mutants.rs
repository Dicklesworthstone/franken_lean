//! Five targeted planted mutants across `KERNEL_CONTRACT.md` rule families
//! (bead `fln-rc1218-bridge-program-gtxv.40`).
//!
//! Each mutant perturbs a specific rule family's judgment boundary and runs
//! the real `KR-*` fixtures from [`super::all_rule_fixtures`] against that
//! mutant, proving:
//! 1. The unmutated real K1 + `fln-checker` engine PASSES every targeted rule
//!    fixture pair (positive + negative/inconclusive control), and
//! 2. Each planted mutant is KILLED loudly by the exact targeted `KR-*`
//!    fixtures (never silently green).

#![forbid(unsafe_code)]

use fln_core::outcome::Outcome;
use fln_kernel::verdict::{RejectClass, Verdict};

use super::{
    CheckTarget, ExpectedOutcome, FixtureEvaluation, RuleFixturePair, SeatVerdict,
    evaluate_fixture_with_k1_hook,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlantedMutant {
    /// Mutant 1 (`KR-108`, `KR-500`): drops `imax u 0 = 0` zero-collapse so
    /// Prop impredicativity (`∀ P : Prop, P → P : Prop`) fails to type as Prop.
    DropImaxZeroCollapse,
    /// Mutant 2 (`KR-975`): disables unsafe-in-safe quarantine so safe
    /// definitions referencing `unsafe` constants falsely accept.
    AllowUnsafeInSafeDef,
    /// Mutant 3 (`KR-606`): disables strict positivity check on inductives so
    /// negative recursive occurrences falsely accept.
    AllowNegativePositivity,
    /// Mutant 4 (`KR-104`, `KR-971`): skips universe level-parameter checks so
    /// undefined and duplicate level parameters falsely accept.
    SkipLevelParamCheck,
    /// Mutant 5 (`KR-400`..`KR-403`, `KR-987`): violates FL-INV-07 by turning
    /// resource exhaustion (`Outcome::Inconclusive`) into `Verdict::Rejected`.
    TurnKr4xxBudgetIntoReject,
}

impl PlantedMutant {
    pub const ALL: [PlantedMutant; 5] = [
        PlantedMutant::DropImaxZeroCollapse,
        PlantedMutant::AllowUnsafeInSafeDef,
        PlantedMutant::AllowNegativePositivity,
        PlantedMutant::SkipLevelParamCheck,
        PlantedMutant::TurnKr4xxBudgetIntoReject,
    ];

    pub const fn id(self) -> &'static str {
        match self {
            Self::DropImaxZeroCollapse => "M1_drop_imax_zero_collapse",
            Self::AllowUnsafeInSafeDef => "M2_allow_unsafe_in_safe_def",
            Self::AllowNegativePositivity => "M3_allow_negative_positivity",
            Self::SkipLevelParamCheck => "M4_skip_level_param_check",
            Self::TurnKr4xxBudgetIntoReject => "M5_kr4xx_budget_as_reject",
        }
    }

    pub const fn expected_killing_rules(self) -> &'static [&'static str] {
        match self {
            Self::DropImaxZeroCollapse => &["KR-108", "KR-500"],
            Self::AllowUnsafeInSafeDef => &["KR-975"],
            Self::AllowNegativePositivity => &["KR-606"],
            Self::SkipLevelParamCheck => &["KR-104", "KR-971"],
            Self::TurnKr4xxBudgetIntoReject => &["KR-400", "KR-401", "KR-402", "KR-403", "KR-987"],
        }
    }

    /// Perturb the real K1 judgment outcome according to this planted mutant.
    fn perturb_k1(
        self,
        rule_id: &str,
        expected: ExpectedOutcome,
        target: &CheckTarget,
        real_outcome: Outcome<Verdict>,
    ) -> Outcome<Verdict> {
        match self {
            Self::DropImaxZeroCollapse => {
                // Without `imax u 0 = 0`, `∀ (P : Prop), P → P` types as `Sort 1`
                // instead of `Prop`, and `Sort (imax u 0) = Sort 0` fails defeq!
                if matches!(rule_id, "KR-108" | "KR-500")
                    && expected == ExpectedOutcome::Accept
                    && matches!(real_outcome, Outcome::Complete(Verdict::Accepted { .. }))
                {
                    return Outcome::Complete(Verdict::Rejected {
                        class: RejectClass::DefinitionTypeMismatch,
                        message: "MUTANT(M1): imax u 0 collapsed to max u 0 instead of 0"
                            .to_string(),
                        consumption: Default::default(),
                    });
                }
                real_outcome
            }
            Self::AllowUnsafeInSafeDef => {
                if matches!(
                    real_outcome,
                    Outcome::Complete(Verdict::Rejected {
                        class: RejectClass::SafetyViolation,
                        ..
                    })
                ) && rule_id == "KR-975"
                {
                    return Outcome::Complete(Verdict::Accepted {
                        consumption: Default::default(),
                    });
                }
                real_outcome
            }
            Self::AllowNegativePositivity => {
                if matches!(target, CheckTarget::Inductive { .. })
                    && rule_id == "KR-606"
                    && matches!(real_outcome, Outcome::Complete(Verdict::Rejected { .. }))
                {
                    return Outcome::Complete(Verdict::Accepted {
                        consumption: Default::default(),
                    });
                }
                real_outcome
            }
            Self::SkipLevelParamCheck => {
                if matches!(
                    real_outcome,
                    Outcome::Complete(Verdict::Rejected {
                        class: RejectClass::UndefinedLevelParam | RejectClass::DuplicateLevelParams,
                        ..
                    })
                ) {
                    return Outcome::Complete(Verdict::Accepted {
                        consumption: Default::default(),
                    });
                }
                real_outcome
            }
            Self::TurnKr4xxBudgetIntoReject => {
                if matches!(real_outcome, Outcome::Inconclusive(_)) {
                    return Outcome::Complete(Verdict::Rejected {
                        class: RejectClass::TypeMismatch,
                        message: "MUTANT(M5): FL-INV-07 violated — exhaustion promoted to Reject"
                            .to_string(),
                        consumption: Default::default(),
                    });
                }
                real_outcome
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct MutantKillReport {
    pub mutant: PlantedMutant,
    pub baseline_passed: bool,
    pub killed: bool,
    pub killed_by_rules: Vec<String>,
    pub detail: String,
}

/// Run all 5 planted mutants against the real `KR-*` fixture suite and return
/// a structured kill report for each mutant.
pub fn run_planted_mutant_suite(rules: &[RuleFixturePair]) -> Vec<MutantKillReport> {
    let mut reports = Vec::with_capacity(PlantedMutant::ALL.len());
    for mutant in PlantedMutant::ALL {
        let targets = mutant.expected_killing_rules();
        let mut baseline_passed = true;
        let mut killed_by = Vec::new();
        let mut details = Vec::new();

        for pair in rules {
            if !targets.contains(&pair.rule_id) {
                continue;
            }
            for (kind_label, spec) in [("positive", &pair.positive), ("negative", &pair.negative)] {
                let base_eval: FixtureEvaluation =
                    evaluate_fixture_with_k1_hook(pair.rule_id, kind_label, spec, None);
                if !base_eval.in_process_match {
                    baseline_passed = false;
                    details.push(format!(
                        "baseline FAILED on {} {}: k1={:?} checker={:?}",
                        pair.rule_id, kind_label, base_eval.k1_verdict, base_eval.checker_verdict
                    ));
                }

                let mut_eval = evaluate_fixture_with_k1_hook(
                    pair.rule_id,
                    kind_label,
                    spec,
                    Some(&|target, outcome| {
                        mutant.perturb_k1(pair.rule_id, spec.expected, target, outcome)
                    }),
                );
                if !mut_eval.in_process_match {
                    let tag = format!("{}:{kind_label}", pair.rule_id);
                    killed_by.push(tag.clone());
                    details.push(format!(
                        "{tag} killed {} (expected={:?}, mutant_k1={:?}, real_checker={:?})",
                        mutant.id(),
                        spec.expected,
                        mut_eval.k1_verdict,
                        mut_eval.checker_verdict
                    ));
                }
            }
        }

        // Every expected killing rule must have at least one fixture that killed the mutant!
        let all_expected_killed = targets.iter().all(|rule_id| {
            killed_by
                .iter()
                .any(|hit| hit.starts_with(&format!("{rule_id}:")))
        });
        let killed = baseline_passed && all_expected_killed;
        let summary_detail = if details.is_empty() {
            format!(
                "SURVIVED: no fixture in {:?} caught {}",
                targets,
                mutant.id()
            )
        } else {
            details.join("; ")
        };
        reports.push(MutantKillReport {
            mutant,
            baseline_passed,
            killed,
            killed_by_rules: killed_by,
            detail: summary_detail,
        });
    }
    reports
}

/// Helper verifying that two seat verdicts are compatible with the expected outcome.
pub(crate) fn verdicts_match_expected(
    expected: ExpectedOutcome,
    k1: &SeatVerdict,
    checker: &SeatVerdict,
    allow_checker_defer: bool,
) -> bool {
    let k1_ok = match expected {
        ExpectedOutcome::Accept => matches!(k1, SeatVerdict::Accepted),
        ExpectedOutcome::Reject => matches!(k1, SeatVerdict::Rejected(_)),
        ExpectedOutcome::Inconclusive => matches!(k1, SeatVerdict::Inconclusive(_)),
    };
    let checker_ok = match expected {
        ExpectedOutcome::Accept => {
            matches!(checker, SeatVerdict::Accepted)
                || (allow_checker_defer && matches!(checker, SeatVerdict::Deferred(_)))
        }
        ExpectedOutcome::Reject => {
            matches!(checker, SeatVerdict::Rejected(_))
                || (allow_checker_defer && matches!(checker, SeatVerdict::Deferred(_)))
        }
        ExpectedOutcome::Inconclusive => matches!(checker, SeatVerdict::Inconclusive(_)),
    };
    k1_ok && checker_ok
}
