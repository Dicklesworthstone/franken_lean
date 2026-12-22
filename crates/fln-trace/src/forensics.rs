//! Palimpsest forensics: minimal-disagreement unifier diffs, Synod "why not"
//! instance failure trees, and **Pearl `do`-calculus interventional causal
//! blame (`Family 21` · EV = 10.2)** (plan §15.2–15.3, bead
//! `fln-rc1218-bridge-program-gtxv.27`).

use std::collections::BTreeMap;

use fln_core::expr::{Expr, ExprNode};
use fln_core::galaxy_brain::{
    GalaxyBrainCard, GalaxyBrainCardInput, GalaxyBrainCardKind, GalaxyBrainValue,
};
use fln_core::mode::Mode;
use fln_core::name::Name;

use crate::{UnificationDisagreement, WhyNotNode};

// ---------------------------------------------------------------------------
// 1. Minimal-disagreement unifier diagnostics (§15.2)
// ---------------------------------------------------------------------------

/// Transparency posture active during a unification step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnifierTransparency {
    Reducible,
    Instances,
    Default,
    All,
}

impl UnifierTransparency {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Reducible => "reducible",
            Self::Instances => "instances",
            Self::Default => "default",
            Self::All => "all",
        }
    }
}

/// One recorded metavariable assignment leading up to a unification failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnifierAssignmentStep {
    pub mvar: Name,
    pub assigned_summary: String,
}

/// Minimal-disagreement unifier diagnostic carrying the smallest mismatching
/// subterm pair, structural paths, transparency posture, and assignment trail.
#[derive(Debug, Clone)]
pub struct UnifierDisagreementDiff {
    pub outer_lhs: String,
    pub outer_rhs: String,
    pub subterm_lhs: String,
    pub subterm_rhs: String,
    pub disagreement: UnificationDisagreement,
    pub transparency: UnifierTransparency,
    pub assignment_trail: Vec<UnifierAssignmentStep>,
}

fn expr_summary(expr: &Expr) -> String {
    match expr.node() {
        ExprNode::BVar { idx } => format!("#{idx}"),
        ExprNode::FVar { id } => id.0.to_display_string(),
        ExprNode::MVar { id } => format!("?{}", id.0.to_display_string()),
        ExprNode::Sort { level } => format!("Sort({level:?})"),
        ExprNode::Const { name, .. } => name.to_display_string(),
        ExprNode::App { f, a } => format!("({} {})", expr_summary(f), expr_summary(a)),
        ExprNode::Lam {
            binder_name,
            binder_type,
            body,
            ..
        } => format!(
            "(fun {} : {} => {})",
            binder_name.to_display_string(),
            expr_summary(binder_type),
            expr_summary(body)
        ),
        ExprNode::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } => format!(
            "(forall {} : {}, {})",
            binder_name.to_display_string(),
            expr_summary(binder_type),
            expr_summary(body)
        ),
        ExprNode::LetE {
            decl_name,
            value,
            body,
            ..
        } => format!(
            "(let {} := {} in {})",
            decl_name.to_display_string(),
            expr_summary(value),
            expr_summary(body)
        ),
        ExprNode::Lit { literal } => format!("{literal:?}"),
        ExprNode::MData { expr, .. } => expr_summary(expr),
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } => format!(
            "({}.{}.{})",
            expr_summary(expr),
            struct_name.to_display_string(),
            idx
        ),
    }
}

/// Walk two expressions simultaneously to locate the **smallest mismatching
/// subterm pair** with exact structural path coordinates.
pub fn compute_minimal_disagreement(
    lhs: &Expr,
    rhs: &Expr,
    transparency: UnifierTransparency,
    assignment_trail: Vec<UnifierAssignmentStep>,
) -> UnifierDisagreementDiff {
    let mut cur_l = lhs;
    let mut cur_r = rhs;
    let mut lhs_path = Vec::new();
    let mut rhs_path = Vec::new();

    for _ in 0..256 {
        // Unwrap MData transparently.
        if let ExprNode::MData { expr, .. } = cur_l.node() {
            cur_l = expr;
            continue;
        }
        if let ExprNode::MData { expr, .. } = cur_r.node() {
            cur_r = expr;
            continue;
        }
        match (cur_l.node(), cur_r.node()) {
            (ExprNode::App { f: fl, a: al }, ExprNode::App { f: fr, a: ar }) => {
                if fl == fr && al != ar {
                    lhs_path.push(1);
                    rhs_path.push(1);
                    cur_l = al;
                    cur_r = ar;
                } else if fl != fr && al == ar {
                    lhs_path.push(0);
                    rhs_path.push(0);
                    cur_l = fl;
                    cur_r = fr;
                } else {
                    break;
                }
            }
            (
                ExprNode::ForallE {
                    binder_type: tl,
                    body: bl,
                    ..
                },
                ExprNode::ForallE {
                    binder_type: tr,
                    body: br,
                    ..
                },
            )
            | (
                ExprNode::Lam {
                    binder_type: tl,
                    body: bl,
                    ..
                },
                ExprNode::Lam {
                    binder_type: tr,
                    body: br,
                    ..
                },
            ) => {
                if tl == tr && bl != br {
                    lhs_path.push(1);
                    rhs_path.push(1);
                    cur_l = bl;
                    cur_r = br;
                } else if tl != tr && bl == br {
                    lhs_path.push(0);
                    rhs_path.push(0);
                    cur_l = tl;
                    cur_r = tr;
                } else {
                    break;
                }
            }
            (
                ExprNode::Proj {
                    struct_name: sl,
                    idx: il,
                    expr: el,
                },
                ExprNode::Proj {
                    struct_name: sr,
                    idx: ir,
                    expr: er,
                },
            ) if sl == sr && il == ir && el != er => {
                lhs_path.push(0);
                rhs_path.push(0);
                cur_l = el;
                cur_r = er;
            }
            _ => break,
        }
    }

    let subterm_lhs = expr_summary(cur_l);
    let subterm_rhs = expr_summary(cur_r);
    let context = format!(
        "transparency={} assignments={} minimal_diff=({subterm_lhs} != {subterm_rhs})",
        transparency.as_str(),
        assignment_trail.len()
    );
    UnifierDisagreementDiff {
        outer_lhs: expr_summary(lhs),
        outer_rhs: expr_summary(rhs),
        subterm_lhs,
        subterm_rhs,
        disagreement: UnificationDisagreement {
            lhs_path,
            rhs_path,
            context,
        },
        transparency,
        assignment_trail,
    }
}

impl UnifierDisagreementDiff {
    /// Mode-aware diagnostic rendering:
    /// - `Mode::Faithful` preserves verbatim Reference Lean 4 wording.
    /// - `Mode::Sound` / `Mode::Frontier` adds minimal-disagreement subterm diff,
    ///   transparency posture, and metavariable assignment trail.
    pub fn render(&self, mode: Mode) -> String {
        if mode == Mode::Faithful {
            return format!(
                "type mismatch\n  has type\n    {}\n  but is expected to have type\n    {}",
                self.outer_lhs, self.outer_rhs
            );
        }
        let mut out = format!(
            "type mismatch (minimal disagreement at path {:?} vs {:?}, transparency={}):\n  smallest lhs: {}\n  smallest rhs: {}\n  outer lhs:    {}\n  outer rhs:    {}",
            self.disagreement.lhs_path,
            self.disagreement.rhs_path,
            self.transparency.as_str(),
            self.subterm_lhs,
            self.subterm_rhs,
            self.outer_lhs,
            self.outer_rhs,
        );
        if !self.assignment_trail.is_empty() {
            out.push_str("\n  assignment trail:");
            for step in &self.assignment_trail {
                out.push_str(&format!(
                    "\n    ?{} := {}",
                    step.mvar.to_display_string(),
                    step.assigned_summary
                ));
            }
        }
        out
    }
}

// ---------------------------------------------------------------------------
// 2. Synod "Why Not" Instance Failure Tree (§15.3)
// ---------------------------------------------------------------------------

/// Reason a candidate instance failed during Synod typeclass synthesis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SynodFailureReason {
    HeadMismatch,
    UnificationFailed(String),
    MissingSubInstance(Name),
    DepthLimit,
    CycleDetected,
}

impl SynodFailureReason {
    pub fn description(&self) -> String {
        match self {
            Self::HeadMismatch => "head mismatch".to_owned(),
            Self::UnificationFailed(detail) => format!("unification failed: {detail}"),
            Self::MissingSubInstance(sub) => {
                format!("missing sub-instance `{}`", sub.to_display_string())
            }
            Self::DepthLimit => "synthesis depth/heartbeat limit reached".to_owned(),
            Self::CycleDetected => "cyclic typeclass dependency detected".to_owned(),
        }
    }
}

/// Complete Synod "why not" tree explaining why a typeclass goal failed.
///
/// Explicitly models both **empty candidate set** and **truncated trace**
/// boundary conditions without panicking or losing diagnostics.
#[derive(Debug, Clone)]
pub struct SynodWhyNotTree {
    pub target_class: Name,
    pub goal_summary: String,
    pub candidates: Vec<WhyNotNode>,
    pub truncated: bool,
    pub omitted_candidates: usize,
}

impl SynodWhyNotTree {
    pub fn build(
        target_class: Name,
        goal_summary: impl Into<String>,
        candidates: Vec<WhyNotNode>,
        max_candidates: usize,
    ) -> Self {
        let total = candidates.len();
        if total > max_candidates {
            Self {
                target_class,
                goal_summary: goal_summary.into(),
                candidates: candidates.into_iter().take(max_candidates).collect(),
                truncated: true,
                omitted_candidates: total - max_candidates,
            }
        } else {
            Self {
                target_class,
                goal_summary: goal_summary.into(),
                candidates,
                truncated: false,
                omitted_candidates: 0,
            }
        }
    }

    pub fn node_for_failure(
        instance: Name,
        reason: SynodFailureReason,
        children: Vec<WhyNotNode>,
    ) -> WhyNotNode {
        WhyNotNode {
            instance,
            reason: reason.description(),
            children,
        }
    }

    pub fn render(&self, mode: Mode) -> String {
        if mode == Mode::Faithful {
            return format!("failed to synthesize\n  {}", self.goal_summary);
        }
        let mut out = format!(
            "failed to synthesize `{}` ({}):",
            self.target_class.to_display_string(),
            self.goal_summary
        );
        if self.candidates.is_empty() {
            out.push_str("\n  (no registered instances match class head)");
            return out;
        }
        for node in &self.candidates {
            render_why_not_node(node, 1, &mut out);
        }
        if self.truncated {
            out.push_str(&format!(
                "\n  ... ({} additional candidate(s) truncated by trace budget)",
                self.omitted_candidates
            ));
        }
        out
    }
}

fn render_why_not_node(node: &WhyNotNode, depth: usize, out: &mut String) {
    let indent = "  ".repeat(depth);
    out.push_str(&format!(
        "\n{indent}- {}: {}",
        node.instance.to_display_string(),
        node.reason
    ));
    for child in &node.children {
        render_why_not_node(child, depth + 1, out);
    }
}

// ---------------------------------------------------------------------------
// 3. Pearl `do`-Calculus Interventional Causal Blame (Family 21 · EV = 10.2)
// ---------------------------------------------------------------------------

/// One atomic edit in a multi-edit diff subject to counterfactual `do(edit_i = 0)`
/// isolation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CausalEditSpec {
    /// 1-based edit index (matching user-facing commit edit numbering).
    pub edit_index: usize,
    pub label: String,
    pub decl_name: Option<Name>,
}

/// Observable elaboration/checking outcome for a baseline, full-after, or
/// counterfactual `do(edit_i = 0)` snapshot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InterventionMeasurement {
    pub failure_count: usize,
    pub failed_decls: Vec<Name>,
    pub total_heartbeats: u64,
}

/// Individual Treatment Effect (ITE) measured for one edit via `do(edit_i = 0)`.
#[derive(Debug, Clone, PartialEq)]
pub struct CausalEditEffect {
    pub edit_index: usize,
    pub label: String,
    /// `failures(full) - failures(do(edit_i = 0))`: positive iff reverting
    /// ONLY `edit_i` eliminates downstream proof failures.
    pub failure_ite: i64,
    /// `heartbeats(full) / heartbeats(do(edit_i = 0))`: `>= 2.0` iff `edit_i`
    /// causes a >=2x heartbeat regression.
    pub heartbeat_ratio: f64,
    pub is_failure_culprit: bool,
    pub is_heartbeat_culprit: bool,
}

/// Full Pearl `do`-calculus interventional causal blame report.
#[derive(Debug, Clone, PartialEq)]
pub struct InterventionalBlameReport {
    pub baseline: InterventionMeasurement,
    pub full_after: InterventionMeasurement,
    pub effects: Vec<CausalEditEffect>,
    /// 1-based edit indices isolated as true causal culprits (failure or heartbeat).
    pub culprit_edits: Vec<usize>,
    pub failure_culprits: Vec<usize>,
    pub heartbeat_culprits: Vec<usize>,
    pub interventional_replays: usize,
    pub heartbeat_spike_threshold: f64,
}

/// Run Pearl `do`-calculus counterfactual interventions `do(edit_i = 0)` over
/// every edit in `edits`, isolating ONLY the minimal root-cause edits with
/// non-zero failure ITE or `>= heartbeat_spike_threshold` heartbeat ratio.
pub fn compute_interventional_blame<F>(
    edits: &[CausalEditSpec],
    baseline: InterventionMeasurement,
    full_after: InterventionMeasurement,
    heartbeat_spike_threshold: f64,
    mut eval_without_edit: F,
) -> InterventionalBlameReport
where
    F: FnMut(&CausalEditSpec) -> InterventionMeasurement,
{
    let mut effects = Vec::with_capacity(edits.len());
    let mut culprit_edits = Vec::new();
    let mut failure_culprits = Vec::new();
    let mut heartbeat_culprits = Vec::new();
    let mut interventional_replays = 0usize;

    for edit in edits {
        let cf = eval_without_edit(edit);
        interventional_replays += 1;
        let failure_ite = (full_after.failure_count as i64) - (cf.failure_count as i64);
        let denom = cf.total_heartbeats.max(1) as f64;
        let heartbeat_ratio = (full_after.total_heartbeats as f64) / denom;
        let is_failure_culprit = failure_ite > 0;
        let is_heartbeat_culprit = heartbeat_ratio >= heartbeat_spike_threshold;
        if is_failure_culprit {
            failure_culprits.push(edit.edit_index);
        }
        if is_heartbeat_culprit {
            heartbeat_culprits.push(edit.edit_index);
        }
        if is_failure_culprit || is_heartbeat_culprit {
            culprit_edits.push(edit.edit_index);
        }
        effects.push(CausalEditEffect {
            edit_index: edit.edit_index,
            label: edit.label.clone(),
            failure_ite,
            heartbeat_ratio,
            is_failure_culprit,
            is_heartbeat_culprit,
        });
    }

    InterventionalBlameReport {
        baseline,
        full_after,
        effects,
        culprit_edits,
        failure_culprits,
        heartbeat_culprits,
        interventional_replays,
        heartbeat_spike_threshold,
    }
}

impl InterventionalBlameReport {
    /// Emit a canonical 5-field `causal_effect` Galaxy-Brain card explaining
    /// the isolated Pearl `do`-calculus culprits.
    pub fn to_galaxy_brain_card(&self) -> GalaxyBrainCard {
        let culprits_text = if self.culprit_edits.is_empty() {
            "none".to_owned()
        } else {
            self.culprit_edits
                .iter()
                .map(|i| format!("#{i}"))
                .collect::<Vec<_>>()
                .join(",")
        };
        let fail_text = if self.failure_culprits.is_empty() {
            "none".to_owned()
        } else {
            self.failure_culprits
                .iter()
                .map(|i| format!("#{i}"))
                .collect::<Vec<_>>()
                .join(",")
        };
        let hb_text = if self.heartbeat_culprits.is_empty() {
            "none".to_owned()
        } else {
            self.heartbeat_culprits
                .iter()
                .map(|i| format!("#{i}"))
                .collect::<Vec<_>>()
                .join(",")
        };
        let max_ite = self
            .effects
            .iter()
            .map(|e| e.failure_ite)
            .max()
            .unwrap_or(0);
        let max_ratio = self
            .effects
            .iter()
            .map(|e| e.heartbeat_ratio)
            .fold(1.0f64, f64::max);

        let mut values = BTreeMap::new();
        values.insert(
            "edits_tested".to_owned(),
            GalaxyBrainValue::Int(self.effects.len() as i64),
        );
        values.insert(
            "interventional_replays".to_owned(),
            GalaxyBrainValue::Int(self.interventional_replays as i64),
        );
        values.insert(
            "culprit_count".to_owned(),
            GalaxyBrainValue::Int(self.culprit_edits.len() as i64),
        );
        values.insert(
            "culprit_edits".to_owned(),
            GalaxyBrainValue::Text(culprits_text.clone()),
        );
        values.insert("max_failure_ite".to_owned(), GalaxyBrainValue::Int(max_ite));
        values.insert(
            "max_heartbeat_ratio".to_owned(),
            GalaxyBrainValue::Float(max_ratio),
        );

        GalaxyBrainCard::new(GalaxyBrainCardInput {
            id: format!("palimpsest-causal-blame-n{}", self.effects.len()),
            title: "Pearl do-Calculus Interventional Causal Blame".to_owned(),
            card_kind: GalaxyBrainCardKind::CausalEffect,
            equation: "ITE_fail(i) = F(full) − F(do(edit_i = 0));  Ratio_hb(i) = HB(full) / HB(do(edit_i = 0))".to_owned(),
            substituted: format!(
                "edits={} replays={} failures={} culprits=[{}] (failure=[{}], heartbeat=[{}], max_ITE_fail={}, max_Ratio_hb={:.2}x)",
                self.effects.len(),
                self.interventional_replays,
                self.full_after.failure_count,
                culprits_text,
                fail_text,
                hb_text,
                max_ite,
                max_ratio
            ),
            values,
            intuition: format!(
                "Counterfactual do(edit_i = 0) replays isolated {} culprit edit(s) [{}] out of {} total edits rather than blaming the entire commit.",
                self.culprit_edits.len(),
                culprits_text,
                self.effects.len()
            ),
            assumptions: vec![
                "Each edit can be independently reverted against the base snapshot".to_owned(),
                "Determinism (FL-INV-01) guarantees counterfactual replay deltas reflect causal effects rather than scheduling noise".to_owned(),
            ],
            counterfactual: format!(
                "Reverting only culprit edit(s) [{culprits_text}] restores downstream proof failures from {} toward baseline {} and eliminates heartbeat spikes >= {:.2}x.",
                self.full_after.failure_count,
                self.baseline.failure_count,
                self.heartbeat_spike_threshold
            ),
            evidence_links: vec!["crates/fln-trace/src/forensics.rs".to_owned()],
        })
        .expect("valid causal_effect Galaxy-Brain card")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(name: &str) -> Expr {
        Expr::const_(Name::str(Name::anonymous(), name), vec![])
    }

    #[test]
    fn minimal_disagreement_isolates_innermost_mismatch_and_respects_mode() {
        // List Nat vs List Int -> minimal disagreement is Nat vs Int at path [1]
        let list_nat = Expr::app(c("List"), c("Nat"));
        let list_int = Expr::app(c("List"), c("Int"));
        let diff = compute_minimal_disagreement(
            &list_nat,
            &list_int,
            UnifierTransparency::Instances,
            vec![UnifierAssignmentStep {
                mvar: Name::str(Name::anonymous(), "m1"),
                assigned_summary: "Nat".to_owned(),
            }],
        );
        assert_eq!(diff.subterm_lhs, "Nat");
        assert_eq!(diff.subterm_rhs, "Int");
        assert_eq!(diff.disagreement.lhs_path, vec![1]);
        assert!(diff.render(Mode::Sound).contains("smallest lhs: Nat"));
        assert!(diff.render(Mode::Sound).contains("?m1 := Nat"));
        assert!(!diff.render(Mode::Faithful).contains("smallest lhs"));
    }

    #[test]
    fn synod_why_not_handles_empty_and_truncated_traces() {
        let empty = SynodWhyNotTree::build(
            Name::str(Name::anonymous(), "Inhabited"),
            "Inhabited Empty",
            vec![],
            8,
        );
        assert!(
            empty
                .render(Mode::Sound)
                .contains("no registered instances")
        );
        assert!(
            empty
                .render(Mode::Faithful)
                .contains("failed to synthesize")
        );

        let nodes = (0..5)
            .map(|i| {
                SynodWhyNotTree::node_for_failure(
                    Name::str(Name::anonymous(), format!("inst{i}")),
                    SynodFailureReason::MissingSubInstance(Name::str(Name::anonymous(), "DecEq")),
                    vec![],
                )
            })
            .collect();
        let trunc = SynodWhyNotTree::build(
            Name::str(Name::anonymous(), "ToString"),
            "ToString Foo",
            nodes,
            2,
        );
        assert!(trunc.truncated);
        assert_eq!(trunc.omitted_candidates, 3);
        let rendered = trunc.render(Mode::Sound);
        assert!(rendered.contains("inst0"));
        assert!(rendered.contains("3 additional candidate(s) truncated"));
    }

    #[test]
    fn pearl_do_calculus_isolates_exact_failure_and_heartbeat_culprits_in_10_edit_commit() {
        let edits: Vec<CausalEditSpec> = (1..=10)
            .map(|i| CausalEditSpec {
                edit_index: i,
                label: format!("edit_{i}"),
                decl_name: Some(Name::str(Name::anonymous(), format!("decl_{i}"))),
            })
            .collect();
        let baseline = InterventionMeasurement {
            failure_count: 0,
            failed_decls: vec![],
            total_heartbeats: 1_000,
        };
        let full_after = InterventionMeasurement {
            failure_count: 5,
            failed_decls: (1..=5)
                .map(|k| Name::str(Name::anonymous(), format!("thm_{k}")))
                .collect(),
            total_heartbeats: 4_000,
        };
        // Synthetic 10-edit commit where ONLY edit #7 causes 5 failures and ONLY edit #3 causes 4x heartbeats.
        let report = compute_interventional_blame(&edits, baseline, full_after, 2.0, |edit| {
            match edit.edit_index {
                7 => InterventionMeasurement {
                    failure_count: 0,
                    failed_decls: vec![],
                    total_heartbeats: 4_000,
                },
                3 => InterventionMeasurement {
                    failure_count: 5,
                    failed_decls: (1..=5)
                        .map(|k| Name::str(Name::anonymous(), format!("thm_{k}")))
                        .collect(),
                    total_heartbeats: 1_000,
                },
                _ => InterventionMeasurement {
                    failure_count: 5,
                    failed_decls: (1..=5)
                        .map(|k| Name::str(Name::anonymous(), format!("thm_{k}")))
                        .collect(),
                    total_heartbeats: 4_000,
                },
            }
        });
        assert_eq!(report.interventional_replays, 10);
        assert_eq!(report.failure_culprits, vec![7]);
        assert_eq!(report.heartbeat_culprits, vec![3]);
        assert_eq!(report.culprit_edits, vec![3, 7]);
        let card = report.to_galaxy_brain_card();
        assert_eq!(card.card_kind(), GalaxyBrainCardKind::CausalEffect);
    }
}
