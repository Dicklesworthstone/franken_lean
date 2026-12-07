//! §12.6 — Native `grind` engine: congruence closure + e-matching + pluggable
//! theory hooks (`norm_num`, `omega`, custom hooks) + `simp` normalization.
//!
//! `GrindEngine` composes Anvil's existing engines (`simp`, `egraph`,
//! `norm_num`, `omega`) into one unified, deterministic, metered, cancellable
//! proof-closing pipeline.
//!
//! FL-INV-06: `grind` is an **untrusted accelerator**. Every
//! [`GrindOutcome::Proved`] emits an ordinary pure-`Init.Prelude` Lean `Expr`
//! proof term that must cross Crucible K1 and `fln-checker` before entering an
//! environment.
//!
//! FL-INV-01: registered theory hooks run in deterministic [`TheoryHookId`]
//! order (`BTreeMap`), subterms are lowered deterministically, and e-graph
//! saturation is schedule-independent.
//!
//! FL-INV-07: budget exhaustion or cancellation yields
//! [`GrindOutcome::Inconclusive`], never misreported as `Stuck` or `Proved`.

use std::collections::{BTreeMap, BTreeSet};

use fln_core::expr::{Expr, ExprNode};
use fln_core::level::Level;
use fln_core::name::Name;

use crate::egraph::proof::{eq_prop_expr, eq_refl_expr, eq_symm_expr, eq_trans_expr};
use crate::egraph::{
    EGraphLimits, EGraphProveOutcome, EGraphRule, GroundTerm, Pattern, SymbolSignature, TypedExpr,
    prove_equality_with_cancel, synthesize_proof,
};
use crate::norm_num::{NormNumEvalOutcome, NormNumLimits, NormNumValue, evaluate_with_cancel};
use crate::omega::{
    LinearConstraint, OmegaLimits, OmegaOutcome, check_certificate, solve_with_cancel,
};
use crate::simp::{SimpConfig, SimpContext, SimpEngine, SimpOutcome};

/// Maximum subterm collection depth during `grind` lowering.
const MAX_GRIND_DEPTH: usize = 512;

/// A theory-hook identifier for pluggable `grind` extensions.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TheoryHookId(pub Name);

/// Outcome of the `grind` tactic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GrindOutcome {
    /// Closed the goal with a proof.
    Proved { proof: Expr },
    /// Simplified the goal but did not close it.
    Simplified { new_goal: Expr },
    /// No progress was made.
    Stuck,
    /// Budget exhausted or cancelled.
    Inconclusive { steps_used: u64 },
}

/// Parsed structure of a Lean goal handed to `grind`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GrindGoal {
    /// Equality goal `@Eq.{ty.level} ty.ty lhs rhs`.
    Equality { ty: TypedExpr, lhs: Expr, rhs: Expr },
    /// General propositional goal (e.g., ground inequality / decidable prop).
    Proposition { prop: Expr },
}

impl GrindGoal {
    /// Parse a Lean `Expr` goal into a [`GrindGoal`], recognizing
    /// `@Eq.{u} α lhs rhs` (transparent through `MData`).
    pub fn from_expr(goal: &Expr) -> Self {
        let mut cur = goal;
        while let ExprNode::MData { expr, .. } = cur.node() {
            cur = expr;
        }
        if let ExprNode::App { f: f1, a: rhs } = cur.node()
            && let ExprNode::App { f: f2, a: lhs } = unwrap_mdata(f1).node()
            && let ExprNode::App { f: head, a: ty } = unwrap_mdata(f2).node()
            && let ExprNode::Const { name, levels } = unwrap_mdata(head).node()
            && *name == Name::from_components(["Eq"])
            && levels.len() == 1
        {
            return Self::Equality {
                ty: TypedExpr::new(ty.clone(), levels[0].clone()),
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            };
        }
        Self::Proposition { prop: goal.clone() }
    }
}

fn unwrap_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

/// A local ground equality hypothesis `proof : lhs = rhs` in the `grind` context.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrindHypothesis {
    pub name: Name,
    pub lhs: Expr,
    pub rhs: Expr,
    pub proof: Expr,
}

/// A quantified (or ground) equational rewrite rule expressed directly over
/// Lean `Expr` patterns (`MVar` pattern variables in `lhs`/`rhs` applied in
/// first-occurrence order to `proof_head`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrindRewriteRule {
    pub name: Name,
    pub lhs: Expr,
    pub rhs: Expr,
    pub proof_head: Expr,
    pub bidirectional: bool,
}

/// A derived ground equality discovered by a pluggable [`GrindTheoryHook`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TheoryLemma {
    pub hook: TheoryHookId,
    pub name: Name,
    pub lhs: Expr,
    pub rhs: Expr,
    pub proof: Expr,
    /// Optional known type of `lhs` and `rhs`, used as a fallback atom type
    /// when `SimpContext` has not registered the subterm's head.
    pub ty: Option<TypedExpr>,
}

/// Result of one [`GrindTheoryHook::propagate`] invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TheoryHookResult {
    /// Hook proved the entire goal directly.
    Closed { proof: Expr },
    /// Hook discovered ground equalities to feed into congruence closure.
    Propagated { lemmas: Vec<TheoryLemma> },
    /// Hook hit a resource or cancellation bound (FL-INV-07).
    Inconclusive,
}

/// Pluggable theory hook interface for `grind` (§12.6).
pub trait GrindTheoryHook: Send + Sync {
    fn id(&self) -> TheoryHookId;
    fn propagate(
        &self,
        goal: &GrindGoal,
        subterms: &[Expr],
        ctx: &SimpContext,
        cancel: &mut dyn FnMut() -> bool,
    ) -> TheoryHookResult;
}

/// Built-in theory hook backed by `fln-anvil::norm_num` (§12.4).
///
/// Closes ground decidable propositions directly and propagates evaluated
/// numeric equalities (`2 * 3 + 1 = 7` with their `Init.Prelude` proof terms)
/// into `grind`'s congruence-closure e-graph.
#[derive(Debug, Clone, Default)]
pub struct NormNumTheoryHook {
    pub limits: NormNumLimits,
}

impl GrindTheoryHook for NormNumTheoryHook {
    fn id(&self) -> TheoryHookId {
        TheoryHookId(Name::from_components(["fln", "grind", "norm_num"]))
    }

    fn propagate(
        &self,
        goal: &GrindGoal,
        subterms: &[Expr],
        _ctx: &SimpContext,
        cancel: &mut dyn FnMut() -> bool,
    ) -> TheoryHookResult {
        if cancel() {
            return TheoryHookResult::Inconclusive;
        }
        // 1. Direct close for propositional goals or ground equalities.
        let direct_expr = match goal {
            GrindGoal::Proposition { prop } => Some(prop.clone()),
            GrindGoal::Equality { ty, lhs, rhs } => Some(eq_prop_expr(&ty.level, &ty.ty, lhs, rhs)),
        };
        if let Some(expr) = direct_expr {
            match evaluate_with_cancel(&expr, self.limits, cancel) {
                NormNumEvalOutcome::Normalized(report)
                    if report.value == NormNumValue::Prop(true) =>
                {
                    if let Some(proof) = report.proof {
                        return TheoryHookResult::Closed { proof };
                    }
                }
                NormNumEvalOutcome::Inconclusive(_) => {
                    return TheoryHookResult::Inconclusive;
                }
                _ => {}
            }
        }

        // 2. Propagate numeric ground subterm evaluations into the e-graph.
        let mut lemmas = Vec::new();
        for (idx, subterm) in subterms.iter().enumerate() {
            if cancel() {
                return TheoryHookResult::Inconclusive;
            }
            // Only evaluate applications and constants (bare literals are already canonical).
            if !matches!(
                unwrap_mdata(subterm).node(),
                ExprNode::App { .. } | ExprNode::Const { .. }
            ) {
                continue;
            }
            match evaluate_with_cancel(subterm, self.limits, cancel) {
                NormNumEvalOutcome::Normalized(report) => {
                    let ty = match report.value {
                        NormNumValue::Nat(_) => Some(TypedExpr::new(
                            Expr::const_(Name::from_components(["Nat"]), Vec::new()),
                            Level::one(),
                        )),
                        NormNumValue::Int(_) => Some(TypedExpr::new(
                            Expr::const_(Name::from_components(["Int"]), Vec::new()),
                            Level::one(),
                        )),
                        NormNumValue::Bool(_) => Some(TypedExpr::new(
                            Expr::const_(Name::from_components(["Bool"]), Vec::new()),
                            Level::one(),
                        )),
                        _ => None,
                    };
                    if let Some(ty) = ty
                        && report.result_expr != *subterm
                        && let Some(proof) = report.proof
                    {
                        lemmas.push(TheoryLemma {
                            hook: self.id(),
                            name: Name::num(
                                Name::from_components(["fln", "grind", "norm_num", "eval"]),
                                idx as u64,
                            ),
                            lhs: subterm.clone(),
                            rhs: report.result_expr,
                            proof,
                            ty: Some(ty),
                        });
                    }
                }
                NormNumEvalOutcome::Inconclusive(_) => {
                    return TheoryHookResult::Inconclusive;
                }
                NormNumEvalOutcome::Unsupported(_) => {}
            }
        }

        TheoryHookResult::Propagated { lemmas }
    }
}

/// Built-in linear-arithmetic contradiction probe backed by `fln-anvil::omega` (§12.4).
///
/// Given a list of linear constraints and a caller-supplied contradiction proof
/// builder (which replays the verified `OmegaCertificate` into a Lean `Expr`
/// proof of the goal), `OmegaLinearHook` solves and independently checks the
/// certificate before invoking the proof builder (FL-INV-06).
pub struct OmegaLinearHook<F>
where
    F: Fn(&[LinearConstraint], &crate::omega::OmegaCertificate, &GrindGoal) -> Option<Expr>
        + Send
        + Sync,
{
    pub constraints: Vec<LinearConstraint>,
    pub limits: OmegaLimits,
    pub proof_builder: F,
}

impl<F> GrindTheoryHook for OmegaLinearHook<F>
where
    F: Fn(&[LinearConstraint], &crate::omega::OmegaCertificate, &GrindGoal) -> Option<Expr>
        + Send
        + Sync,
{
    fn id(&self) -> TheoryHookId {
        TheoryHookId(Name::from_components(["fln", "grind", "omega"]))
    }

    fn propagate(
        &self,
        goal: &GrindGoal,
        _subterms: &[Expr],
        _ctx: &SimpContext,
        cancel: &mut dyn FnMut() -> bool,
    ) -> TheoryHookResult {
        if self.constraints.is_empty() {
            return TheoryHookResult::Propagated { lemmas: Vec::new() };
        }
        match solve_with_cancel(&self.constraints, self.limits, cancel) {
            OmegaOutcome::Unsat { certificate, .. } => {
                if cancel() {
                    return TheoryHookResult::Inconclusive;
                }
                // FL-INV-06: verify certificate independently before synthesizing any proof.
                match check_certificate(&self.constraints, &certificate, self.limits) {
                    Ok(_) => {
                        if let Some(proof) =
                            (self.proof_builder)(&self.constraints, &certificate, goal)
                        {
                            TheoryHookResult::Closed { proof }
                        } else {
                            TheoryHookResult::Propagated { lemmas: Vec::new() }
                        }
                    }
                    Err(crate::omega::CertificateError::Inconclusive(_)) => {
                        TheoryHookResult::Inconclusive
                    }
                    Err(_) => TheoryHookResult::Propagated { lemmas: Vec::new() },
                }
            }
            OmegaOutcome::UnsatBranches { .. } | OmegaOutcome::Sat { .. } => {
                TheoryHookResult::Propagated { lemmas: Vec::new() }
            }
            OmegaOutcome::Inconclusive { .. } => TheoryHookResult::Inconclusive,
        }
    }
}

/// Configuration for [`GrindEngine::grind`].
#[derive(Debug, Clone)]
pub struct GrindConfig {
    pub max_steps: u64,
    pub simp: SimpConfig,
    pub egraph: EGraphLimits,
    pub use_simp_preprocess: bool,
}

impl Default for GrindConfig {
    fn default() -> Self {
        Self {
            max_steps: 1_000_000,
            simp: SimpConfig::default(),
            egraph: EGraphLimits::default(),
            use_simp_preprocess: true,
        }
    }
}

/// Unified native `grind` engine (§12.6): `simp` preprocessing + pluggable
/// theory hooks + `egraph` congruence closure & e-matching + pure `Init.Prelude`
/// proof synthesis.
pub struct GrindEngine {
    hooks: BTreeMap<TheoryHookId, Box<dyn GrindTheoryHook>>,
}

impl Default for GrindEngine {
    fn default() -> Self {
        Self::with_default_hooks()
    }
}

impl GrindEngine {
    /// An empty `grind` engine with zero registered theory hooks.
    pub fn empty() -> Self {
        Self {
            hooks: BTreeMap::new(),
        }
    }

    /// Standard `grind` engine pre-populated with [`NormNumTheoryHook`].
    pub fn with_default_hooks() -> Self {
        let mut engine = Self::empty();
        engine.register_hook(Box::new(NormNumTheoryHook::default()));
        engine
    }

    /// Register or replace a pluggable theory hook by its [`TheoryHookId`].
    pub fn register_hook(&mut self, hook: Box<dyn GrindTheoryHook>) {
        self.hooks.insert(hook.id(), hook);
    }

    /// Registered hook identifiers in deterministic execution order.
    pub fn hook_ids(&self) -> Vec<TheoryHookId> {
        self.hooks.keys().cloned().collect()
    }

    /// Attempt to close or simplify `goal_expr` using `ctx`, optional
    /// `simp_engine`, local ground equality `hypotheses`, and quantified
    /// `rewrite_rules`.
    #[allow(clippy::too_many_arguments)]
    pub fn grind(
        &self,
        goal_expr: &Expr,
        ctx: &SimpContext,
        simp_engine: Option<&SimpEngine>,
        hypotheses: &[GrindHypothesis],
        rewrite_rules: &[GrindRewriteRule],
        config: &GrindConfig,
        cancel: &mut dyn FnMut() -> bool,
    ) -> GrindOutcome {
        let mut steps_used = 0u64;
        let check_budget = |steps: &mut u64, cancel: &mut dyn FnMut() -> bool| -> bool {
            if cancel() {
                return false;
            }
            *steps = steps.saturating_add(1);
            *steps <= config.max_steps
        };

        if !check_budget(&mut steps_used, cancel) {
            return GrindOutcome::Inconclusive { steps_used };
        }

        let parsed = GrindGoal::from_expr(goal_expr);
        match parsed {
            GrindGoal::Proposition { ref prop } => {
                let mut subterms = Vec::new();
                let mut seen = BTreeMap::new();
                if !collect_subterms(
                    prop,
                    &mut seen,
                    &mut subterms,
                    &mut steps_used,
                    config.max_steps,
                    cancel,
                ) {
                    return GrindOutcome::Inconclusive { steps_used };
                }
                for hook in self.hooks.values() {
                    if !check_budget(&mut steps_used, cancel) {
                        return GrindOutcome::Inconclusive { steps_used };
                    }
                    match hook.propagate(&parsed, &subterms, ctx, cancel) {
                        TheoryHookResult::Closed { proof } => {
                            return GrindOutcome::Proved { proof };
                        }
                        TheoryHookResult::Inconclusive => {
                            return GrindOutcome::Inconclusive { steps_used };
                        }
                        TheoryHookResult::Propagated { .. } => {}
                    }
                }
                GrindOutcome::Stuck
            }
            GrindGoal::Equality {
                ref ty,
                ref lhs,
                ref rhs,
            } => {
                // Phase 1: Immediate syntactic reflexivity.
                if lhs == rhs {
                    return GrindOutcome::Proved {
                        proof: eq_refl_expr(&ty.level, &ty.ty, lhs),
                    };
                }

                // Phase 2: Optional `simp` preprocessing on LHS and RHS.
                let mut cur_lhs = lhs.clone();
                let mut cur_rhs = rhs.clone();
                let mut lhs_proof: Option<Expr> = None;
                let mut rhs_proof: Option<Expr> = None;

                if config.use_simp_preprocess
                    && let Some(simp) = simp_engine
                {
                    let lhs_sort_ok = ctx.infer_type(lhs).is_none_or(|inferred| inferred == *ty);
                    if lhs_sort_ok {
                        let mut lhs_simp_cfg = config.simp.clone();
                        lhs_simp_cfg.max_steps = lhs_simp_cfg
                            .max_steps
                            .min(config.max_steps.saturating_sub(steps_used));
                        match simp.simplify(lhs, ctx, &lhs_simp_cfg, cancel) {
                            SimpOutcome::Simplified {
                                result,
                                proof,
                                steps,
                            } => {
                                steps_used = steps_used.saturating_add(steps);
                                if ctx
                                    .infer_type(&result)
                                    .is_none_or(|inferred| inferred == *ty)
                                {
                                    cur_lhs = result;
                                    lhs_proof = Some(proof);
                                }
                            }
                            SimpOutcome::Unchanged => {}
                            SimpOutcome::Inconclusive { steps_used: s, .. } => {
                                return GrindOutcome::Inconclusive {
                                    steps_used: steps_used.saturating_add(s),
                                };
                            }
                        }
                    }
                    let rhs_sort_ok = ctx.infer_type(rhs).is_none_or(|inferred| inferred == *ty);
                    if rhs_sort_ok {
                        let mut rhs_simp_cfg = config.simp.clone();
                        rhs_simp_cfg.max_steps = rhs_simp_cfg
                            .max_steps
                            .min(config.max_steps.saturating_sub(steps_used));
                        match simp.simplify(rhs, ctx, &rhs_simp_cfg, cancel) {
                            SimpOutcome::Simplified {
                                result,
                                proof,
                                steps,
                            } => {
                                steps_used = steps_used.saturating_add(steps);
                                if ctx
                                    .infer_type(&result)
                                    .is_none_or(|inferred| inferred == *ty)
                                {
                                    cur_rhs = result;
                                    rhs_proof = Some(proof);
                                }
                            }
                            SimpOutcome::Unchanged => {}
                            SimpOutcome::Inconclusive { steps_used: s, .. } => {
                                return GrindOutcome::Inconclusive {
                                    steps_used: steps_used.saturating_add(s),
                                };
                            }
                        }
                    }
                    if steps_used > config.max_steps {
                        return GrindOutcome::Inconclusive { steps_used };
                    }
                    if cur_lhs == cur_rhs {
                        let proof = stitch_equality_proof(
                            ty, lhs, &cur_lhs, &cur_rhs, rhs, lhs_proof, None, rhs_proof,
                        );
                        return GrindOutcome::Proved { proof };
                    }
                }

                let reduced_goal = GrindGoal::Equality {
                    ty: ty.clone(),
                    lhs: cur_lhs.clone(),
                    rhs: cur_rhs.clone(),
                };

                // Phase 3: Collect subterms & run pluggable theory hooks in deterministic order.
                let mut subterms = Vec::new();
                let mut seen = BTreeMap::new();
                for root in [cur_lhs.clone(), cur_rhs.clone()]
                    .iter()
                    .chain(hypotheses.iter().flat_map(|h| [&h.lhs, &h.rhs]))
                {
                    if !collect_subterms(
                        root,
                        &mut seen,
                        &mut subterms,
                        &mut steps_used,
                        config.max_steps,
                        cancel,
                    ) {
                        return GrindOutcome::Inconclusive { steps_used };
                    }
                }

                let mut propagated_lemmas: Vec<TheoryLemma> = Vec::new();
                for hook in self.hooks.values() {
                    if !check_budget(&mut steps_used, cancel) {
                        return GrindOutcome::Inconclusive { steps_used };
                    }
                    match hook.propagate(&reduced_goal, &subterms, ctx, cancel) {
                        TheoryHookResult::Closed { proof: mid_proof } => {
                            let proof = stitch_equality_proof(
                                ty,
                                lhs,
                                &cur_lhs,
                                &cur_rhs,
                                rhs,
                                lhs_proof,
                                Some(mid_proof),
                                rhs_proof,
                            );
                            return GrindOutcome::Proved { proof };
                        }
                        TheoryHookResult::Propagated { lemmas } => {
                            propagated_lemmas.extend(lemmas);
                        }
                        TheoryHookResult::Inconclusive => {
                            return GrindOutcome::Inconclusive { steps_used };
                        }
                    }
                }

                // Phase 4: Lower all Exprs + hypotheses + theory lemmas + rewrite rules into
                // the congruence-closure & e-matching e-graph and synthesize a pure proof.
                let mut lowerer = ExprLowerer::new();
                lowerer.seed_fallback_atom(&cur_lhs, ty);
                lowerer.seed_fallback_atom(&cur_rhs, ty);
                for lemma in &propagated_lemmas {
                    if let Some(ref lty) = lemma.ty {
                        lowerer.seed_fallback_atom(&lemma.lhs, lty);
                        lowerer.seed_fallback_atom(&lemma.rhs, lty);
                    }
                }
                if !lowerer.propagate_hypothesis_types(
                    hypotheses,
                    ctx,
                    &mut steps_used,
                    config.max_steps,
                    cancel,
                ) {
                    return GrindOutcome::Inconclusive { steps_used };
                }

                let g_lhs = match lowerer.lower_ground(
                    &cur_lhs,
                    ctx,
                    &mut steps_used,
                    config.max_steps,
                    cancel,
                ) {
                    Ok(t) => t,
                    Err(LowerError::Inconclusive) => {
                        return GrindOutcome::Inconclusive { steps_used };
                    }
                    Err(LowerError::Unsupported) => {
                        return fallback_after_simp(
                            ty,
                            &cur_lhs,
                            &cur_rhs,
                            lhs_proof.is_some() || rhs_proof.is_some(),
                        );
                    }
                };
                let g_rhs = match lowerer.lower_ground(
                    &cur_rhs,
                    ctx,
                    &mut steps_used,
                    config.max_steps,
                    cancel,
                ) {
                    Ok(t) => t,
                    Err(LowerError::Inconclusive) => {
                        return GrindOutcome::Inconclusive { steps_used };
                    }
                    Err(LowerError::Unsupported) => {
                        return fallback_after_simp(
                            ty,
                            &cur_lhs,
                            &cur_rhs,
                            lhs_proof.is_some() || rhs_proof.is_some(),
                        );
                    }
                };

                let mut egraph_rules: Vec<EGraphRule> = Vec::new();
                for hyp in hypotheses {
                    if !check_budget(&mut steps_used, cancel) {
                        return GrindOutcome::Inconclusive { steps_used };
                    }
                    match (
                        lowerer.lower_ground(
                            &hyp.lhs,
                            ctx,
                            &mut steps_used,
                            config.max_steps,
                            cancel,
                        ),
                        lowerer.lower_ground(
                            &hyp.rhs,
                            ctx,
                            &mut steps_used,
                            config.max_steps,
                            cancel,
                        ),
                    ) {
                        (Ok(gl), Ok(gr)) => {
                            egraph_rules.push(EGraphRule::ground(
                                hyp.name.clone(),
                                gl,
                                gr,
                                Some(hyp.proof.clone()),
                            ));
                        }
                        (Err(LowerError::Inconclusive), _) | (_, Err(LowerError::Inconclusive)) => {
                            return GrindOutcome::Inconclusive { steps_used };
                        }
                        _ => {}
                    }
                }
                for lemma in &propagated_lemmas {
                    if !check_budget(&mut steps_used, cancel) {
                        return GrindOutcome::Inconclusive { steps_used };
                    }
                    match (
                        lowerer.lower_ground(
                            &lemma.lhs,
                            ctx,
                            &mut steps_used,
                            config.max_steps,
                            cancel,
                        ),
                        lowerer.lower_ground(
                            &lemma.rhs,
                            ctx,
                            &mut steps_used,
                            config.max_steps,
                            cancel,
                        ),
                    ) {
                        (Ok(gl), Ok(gr)) => {
                            egraph_rules.push(EGraphRule::ground(
                                lemma.name.clone(),
                                gl,
                                gr,
                                Some(lemma.proof.clone()),
                            ));
                        }
                        (Err(LowerError::Inconclusive), _) | (_, Err(LowerError::Inconclusive)) => {
                            return GrindOutcome::Inconclusive { steps_used };
                        }
                        _ => {}
                    }
                }
                for rule in rewrite_rules {
                    if !check_budget(&mut steps_used, cancel) {
                        return GrindOutcome::Inconclusive { steps_used };
                    }
                    match lowerer.lower_rewrite_rule(
                        rule,
                        ctx,
                        &mut steps_used,
                        config.max_steps,
                        cancel,
                    ) {
                        Ok(eg_rule) => egraph_rules.push(eg_rule),
                        Err(LowerError::Inconclusive) => {
                            return GrindOutcome::Inconclusive { steps_used };
                        }
                        Err(LowerError::Unsupported) => {}
                    }
                }

                match prove_equality_with_cancel(
                    &egraph_rules,
                    &g_lhs,
                    &g_rhs,
                    config.egraph,
                    cancel,
                ) {
                    EGraphProveOutcome::Proved {
                        certificate,
                        iterations,
                        ..
                    } => {
                        steps_used = steps_used.saturating_add(u64::from(iterations));
                        match synthesize_proof(
                            &egraph_rules,
                            &lowerer.signatures,
                            &g_lhs,
                            &g_rhs,
                            &certificate,
                            config.egraph,
                            cancel,
                        ) {
                            Ok(synth) => {
                                // Ensure the synthesized e-graph proof matches the goal's sort/level
                                // before stitching it into `Eq.trans`/`Eq.symm`.
                                if synth.ty != ty.ty || synth.level != ty.level {
                                    return fallback_after_simp(
                                        ty,
                                        &cur_lhs,
                                        &cur_rhs,
                                        lhs_proof.is_some() || rhs_proof.is_some(),
                                    );
                                }
                                let proof = stitch_equality_proof(
                                    ty,
                                    lhs,
                                    &cur_lhs,
                                    &cur_rhs,
                                    rhs,
                                    lhs_proof,
                                    Some(synth.proof),
                                    rhs_proof,
                                );
                                GrindOutcome::Proved { proof }
                            }
                            Err(crate::egraph::EGraphProofError::Certificate(
                                crate::egraph::EGraphCertificateError::Inconclusive(_),
                            )) => GrindOutcome::Inconclusive { steps_used },
                            Err(_) => fallback_after_simp(
                                ty,
                                &cur_lhs,
                                &cur_rhs,
                                lhs_proof.is_some() || rhs_proof.is_some(),
                            ),
                        }
                    }
                    EGraphProveOutcome::Inconclusive { iterations, .. } => {
                        GrindOutcome::Inconclusive {
                            steps_used: steps_used.saturating_add(u64::from(iterations)),
                        }
                    }
                    EGraphProveOutcome::Saturated { .. } => fallback_after_simp(
                        ty,
                        &cur_lhs,
                        &cur_rhs,
                        lhs_proof.is_some() || rhs_proof.is_some(),
                    ),
                }
            }
        }
    }
}

fn fallback_after_simp(
    ty: &TypedExpr,
    cur_lhs: &Expr,
    cur_rhs: &Expr,
    changed: bool,
) -> GrindOutcome {
    if changed {
        GrindOutcome::Simplified {
            new_goal: eq_prop_expr(&ty.level, &ty.ty, cur_lhs, cur_rhs),
        }
    } else {
        GrindOutcome::Stuck
    }
}

/// Stitch `lhs_proof : orig_lhs = mid_lhs`, `mid_proof : mid_lhs = mid_rhs`
/// (or `None` when `mid_lhs == mid_rhs`), and `rhs_proof : orig_rhs = mid_rhs`
/// into a proof of `orig_lhs = orig_rhs`.
#[allow(clippy::too_many_arguments)]
fn stitch_equality_proof(
    ty: &TypedExpr,
    orig_lhs: &Expr,
    mid_lhs: &Expr,
    mid_rhs: &Expr,
    orig_rhs: &Expr,
    lhs_proof: Option<Expr>,
    mid_proof: Option<Expr>,
    rhs_proof: Option<Expr>,
) -> Expr {
    // Combine `orig_lhs = mid_lhs` and `mid_lhs = mid_rhs` -> `orig_lhs = mid_rhs`.
    let left_to_mid_rhs = match (lhs_proof, mid_proof) {
        (None, None) => None,
        (Some(hl), None) => Some(hl),
        (None, Some(hm)) => Some(hm),
        (Some(hl), Some(hm)) => Some(eq_trans_expr(
            &ty.level, &ty.ty, orig_lhs, mid_lhs, mid_rhs, hl, hm,
        )),
    };

    // Combine `orig_lhs = mid_rhs` and `Eq.symm rhs_proof : mid_rhs = orig_rhs`.
    match (left_to_mid_rhs, rhs_proof) {
        (None, None) => eq_refl_expr(&ty.level, &ty.ty, orig_lhs),
        (Some(h), None) => h,
        (None, Some(hr)) => eq_symm_expr(&ty.level, &ty.ty, orig_rhs, mid_rhs, hr),
        (Some(h), Some(hr)) => {
            let hr_symm = eq_symm_expr(&ty.level, &ty.ty, orig_rhs, mid_rhs, hr);
            eq_trans_expr(&ty.level, &ty.ty, orig_lhs, mid_rhs, orig_rhs, h, hr_symm)
        }
    }
}

/// Collect unique subterms of `root` iteratively in deterministic preorder,
/// deduplicating across roots via a caller-maintained `seen` table.
fn collect_subterms(
    root: &Expr,
    seen: &mut BTreeMap<u64, Vec<Expr>>,
    out: &mut Vec<Expr>,
    steps: &mut u64,
    max_steps: u64,
    cancel: &mut dyn FnMut() -> bool,
) -> bool {
    let mut stack = vec![(root, 0usize)];
    while let Some((cur, depth)) = stack.pop() {
        if cancel() || depth > MAX_GRIND_DEPTH {
            return false;
        }
        *steps = steps.saturating_add(1);
        if *steps > max_steps {
            return false;
        }
        let cur = unwrap_mdata(cur);
        let bucket = seen.entry(cur.hash()).or_default();
        if bucket.iter().any(|e| e == cur) {
            continue;
        }
        bucket.push(cur.clone());
        out.push(cur.clone());
        match cur.node() {
            ExprNode::App { f, a } => {
                stack.push((a, depth + 1));
                stack.push((f, depth + 1));
            }
            ExprNode::Proj { expr, .. } => {
                stack.push((expr, depth + 1));
            }
            _ => {}
        }
    }
    true
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LowerError {
    Unsupported,
    Inconclusive,
}

/// Deterministic `Expr -> (GroundTerm / Pattern, SymbolSignature)` lowerer so
/// `grind` callers work exclusively with ordinary Lean `Expr`s.
struct ExprLowerer {
    /// Deterministic hash-bucketed map from `(Expr, arity)` to assigned symbol `Name`.
    symbol_map: BTreeMap<u64, Vec<(Expr, usize, Name)>>,
    /// Fallback atom types derived from goal equality, theory lemmas, and hypotheses.
    fallback_atoms: BTreeMap<u64, Vec<(Expr, TypedExpr)>>,
    pub(crate) signatures: BTreeMap<Name, SymbolSignature>,
    next_id: u64,
}

impl ExprLowerer {
    fn new() -> Self {
        Self {
            symbol_map: BTreeMap::new(),
            fallback_atoms: BTreeMap::new(),
            signatures: BTreeMap::new(),
            next_id: 0,
        }
    }

    fn seed_fallback_atom(&mut self, expr: &Expr, ty: &TypedExpr) -> bool {
        let cur = unwrap_mdata(expr);
        let bucket = self.fallback_atoms.entry(cur.hash()).or_default();
        if bucket.iter().any(|(e, _)| e == cur) {
            return false;
        }
        bucket.push((cur.clone(), ty.clone()));
        true
    }

    fn lookup_fallback_atom(&self, expr: &Expr) -> Option<TypedExpr> {
        let cur = unwrap_mdata(expr);
        self.fallback_atoms.get(&cur.hash()).and_then(|bucket| {
            bucket
                .iter()
                .find(|(e, _)| e == cur)
                .map(|(_, ty)| ty.clone())
        })
    }

    fn infer_atom_type(&self, expr: &Expr, ctx: &SimpContext) -> Option<TypedExpr> {
        ctx.infer_type(expr)
            .or_else(|| self.lookup_fallback_atom(expr))
    }

    fn propagate_hypothesis_types(
        &mut self,
        hypotheses: &[GrindHypothesis],
        ctx: &SimpContext,
        steps: &mut u64,
        max_steps: u64,
        cancel: &mut dyn FnMut() -> bool,
    ) -> bool {
        let mut changed = true;
        while changed {
            changed = false;
            for hyp in hypotheses {
                if cancel() {
                    return false;
                }
                *steps = steps.saturating_add(1);
                if *steps > max_steps {
                    return false;
                }
                let lhs_ty = self.infer_atom_type(&hyp.lhs, ctx);
                let rhs_ty = self.infer_atom_type(&hyp.rhs, ctx);
                match (lhs_ty, rhs_ty) {
                    (Some(ty), None) if self.seed_fallback_atom(&hyp.rhs, &ty) => {
                        changed = true;
                    }
                    (None, Some(ty)) if self.seed_fallback_atom(&hyp.lhs, &ty) => {
                        changed = true;
                    }
                    _ => {}
                }
            }
        }
        true
    }

    fn intern_head(&mut self, head: &Expr, arity: usize, sig: SymbolSignature) -> Name {
        let h = head.hash();
        let bucket = self.symbol_map.entry(h).or_default();
        if let Some((_, _, existing)) = bucket.iter().find(|(e, a, _)| e == head && *a == arity) {
            return existing.clone();
        }
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        let sym = Name::num(Name::from_components(["_grind_sym"]), id);
        bucket.push((head.clone(), arity, sym.clone()));
        self.signatures.insert(sym.clone(), sig);
        sym
    }

    fn lower_ground(
        &mut self,
        expr: &Expr,
        ctx: &SimpContext,
        steps: &mut u64,
        max_steps: u64,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<GroundTerm, LowerError> {
        enum Task {
            Visit(Expr, usize),
            Build(Name, usize),
        }
        let mut stack = vec![Task::Visit(expr.clone(), 0)];
        let mut out: Vec<GroundTerm> = Vec::new();
        while let Some(task) = stack.pop() {
            if cancel() {
                return Err(LowerError::Inconclusive);
            }
            *steps = steps.saturating_add(1);
            if *steps > max_steps {
                return Err(LowerError::Inconclusive);
            }
            match task {
                Task::Visit(raw, depth) => {
                    if depth > MAX_GRIND_DEPTH {
                        return Err(LowerError::Inconclusive);
                    }
                    let cur = unwrap_mdata(&raw).clone();
                    if let Some((sig, head, args)) = ctx.match_head_application(&cur) {
                        let sym = self.intern_head(
                            &head,
                            args.len(),
                            SymbolSignature::function(
                                head.clone(),
                                sig.arg_types.clone(),
                                sig.return_type.clone(),
                            ),
                        );
                        let arity = args.len();
                        stack.push(Task::Build(sym, arity));
                        for arg in args.into_iter().rev() {
                            stack.push(Task::Visit(arg, depth + 1));
                        }
                    } else {
                        let ty = self
                            .infer_atom_type(&cur, ctx)
                            .ok_or(LowerError::Unsupported)?;
                        let sym = self.intern_head(
                            &cur,
                            0,
                            SymbolSignature::atom(cur.clone(), ty.ty, ty.level),
                        );
                        out.push(GroundTerm::atom(sym));
                    }
                }
                Task::Build(head, arity) => {
                    let start = out.len() - arity;
                    let args = out.split_off(start);
                    out.push(GroundTerm::app(head, args));
                }
            }
        }
        out.pop().ok_or(LowerError::Unsupported)
    }

    fn lower_pattern(
        &mut self,
        expr: &Expr,
        ctx: &SimpContext,
        var_indices: &BTreeMap<Name, u32>,
        steps: &mut u64,
        max_steps: u64,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<Pattern, LowerError> {
        enum Task {
            Visit(Expr, usize),
            Build(Name, usize),
        }
        let mut stack = vec![Task::Visit(expr.clone(), 0)];
        let mut out: Vec<Pattern> = Vec::new();
        while let Some(task) = stack.pop() {
            if cancel() {
                return Err(LowerError::Inconclusive);
            }
            *steps = steps.saturating_add(1);
            if *steps > max_steps {
                return Err(LowerError::Inconclusive);
            }
            match task {
                Task::Visit(raw, depth) => {
                    if depth > MAX_GRIND_DEPTH {
                        return Err(LowerError::Inconclusive);
                    }
                    let cur = unwrap_mdata(&raw).clone();
                    if let ExprNode::MVar { id } = cur.node() {
                        let &v = var_indices.get(&id.0).ok_or(LowerError::Unsupported)?;
                        out.push(Pattern::Var(v));
                        continue;
                    }
                    if let Some((sig, head, args)) = ctx.match_head_application(&cur) {
                        let sym = self.intern_head(
                            &head,
                            args.len(),
                            SymbolSignature::function(
                                head.clone(),
                                sig.arg_types.clone(),
                                sig.return_type.clone(),
                            ),
                        );
                        let arity = args.len();
                        stack.push(Task::Build(sym, arity));
                        for arg in args.into_iter().rev() {
                            stack.push(Task::Visit(arg, depth + 1));
                        }
                    } else {
                        let ty = self
                            .infer_atom_type(&cur, ctx)
                            .ok_or(LowerError::Unsupported)?;
                        let sym = self.intern_head(
                            &cur,
                            0,
                            SymbolSignature::atom(cur.clone(), ty.ty, ty.level),
                        );
                        out.push(Pattern::constant(sym));
                    }
                }
                Task::Build(head, arity) => {
                    let start = out.len() - arity;
                    let args = out.split_off(start);
                    out.push(Pattern::app(head, args));
                }
            }
        }
        out.pop().ok_or(LowerError::Unsupported)
    }

    fn lower_rewrite_rule(
        &mut self,
        rule: &GrindRewriteRule,
        ctx: &SimpContext,
        steps: &mut u64,
        max_steps: u64,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Result<EGraphRule, LowerError> {
        let lhs_vars = collect_pattern_vars(&rule.lhs, steps, max_steps, cancel)?;
        let rhs_vars = collect_pattern_vars(&rule.rhs, steps, max_steps, cancel)?;
        let lhs_set: BTreeSet<Name> = lhs_vars.iter().cloned().collect();
        if !rhs_vars.iter().all(|v| lhs_set.contains(v)) {
            return Err(LowerError::Unsupported);
        }
        let mut var_indices = BTreeMap::new();
        for (i, name) in lhs_vars.iter().enumerate() {
            var_indices.insert(
                name.clone(),
                u32::try_from(i).map_err(|_| LowerError::Unsupported)?,
            );
        }
        let lhs = self.lower_pattern(&rule.lhs, ctx, &var_indices, steps, max_steps, cancel)?;
        let rhs = self.lower_pattern(&rule.rhs, ctx, &var_indices, steps, max_steps, cancel)?;
        Ok(EGraphRule {
            name: rule.name.clone(),
            var_count: u32::try_from(lhs_vars.len()).map_err(|_| LowerError::Unsupported)?,
            lhs,
            rhs,
            proof_head: Some(rule.proof_head.clone()),
            bidirectional: rule.bidirectional,
        })
    }
}

fn collect_pattern_vars(
    expr: &Expr,
    steps: &mut u64,
    max_steps: u64,
    cancel: &mut dyn FnMut() -> bool,
) -> Result<Vec<Name>, LowerError> {
    let mut visited_nodes: BTreeSet<usize> = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    let mut stack = vec![(expr, 0usize)];
    while let Some((raw, depth)) = stack.pop() {
        if cancel() || depth > MAX_GRIND_DEPTH {
            return Err(LowerError::Inconclusive);
        }
        *steps = steps.saturating_add(1);
        if *steps > max_steps {
            return Err(LowerError::Inconclusive);
        }
        let cur = unwrap_mdata(raw);
        let ptr = std::ptr::from_ref(cur.node()) as usize;
        if !visited_nodes.insert(ptr) {
            continue;
        }
        match cur.node() {
            ExprNode::MVar { id } => {
                if seen.insert(id.0.clone()) {
                    order.push(id.0.clone());
                }
            }
            ExprNode::App { f, a } => {
                stack.push((a, depth + 1));
                stack.push((f, depth + 1));
            }
            ExprNode::Proj { expr, .. } => {
                stack.push((expr, depth + 1));
            }
            ExprNode::Lam { .. } | ExprNode::ForallE { .. } | ExprNode::LetE { .. } => {
                return Err(LowerError::Unsupported);
            }
            _ => {}
        }
    }
    Ok(order)
}

#[cfg(test)]
mod tests {
    use fln_core::expr::{FVarId, Literal, MVarId, NatLit};

    use super::*;

    fn n(parts: &[&str]) -> Name {
        Name::from_components(parts.iter().copied())
    }

    fn c(parts: &[&str]) -> Expr {
        Expr::const_(n(parts), Vec::new())
    }

    fn app(f: Expr, a: Expr) -> Expr {
        Expr::app(f, a)
    }

    fn app2(f: Expr, a: Expr, b: Expr) -> Expr {
        app(app(f, a), b)
    }

    fn nat(v: u64) -> Expr {
        Expr::lit(Literal::Nat(NatLit::from_u64(v)))
    }

    fn mv(name: &str) -> Expr {
        Expr::mvar(MVarId(n(&[name])))
    }

    #[test]
    fn grind_fuses_norm_num_hook_with_egraph_congruence_and_local_hypotheses() {
        let nat_ty = c(&["Nat"]);
        let t_nat = TypedExpr::new(nat_ty.clone(), Level::one());
        let f = Expr::fvar(FVarId(n(&["f"])));
        let a = Expr::fvar(FVarId(n(&["a"])));
        let b = Expr::fvar(FVarId(n(&["b"])));
        let h = Expr::fvar(FVarId(n(&["h"])));

        let mut ctx = SimpContext::new();
        ctx.add_head(
            c(&["Nat", "add"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat.clone(),
        );
        ctx.add_head(
            c(&["Nat", "mul"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat.clone(),
        );
        ctx.add_head(f.clone(), vec![t_nat.clone()], t_nat.clone());
        ctx.add_atom(a.clone(), nat_ty.clone(), Level::one());
        ctx.add_atom(b.clone(), nat_ty.clone(), Level::one());

        // Goal: `f a + (2 * 3 + 1) = b + 7` given `h : f (a + 0) = b` and `Nat.add_zero`.
        let lhs = app2(
            c(&["Nat", "add"]),
            app(f.clone(), a.clone()),
            app2(
                c(&["Nat", "add"]),
                app2(c(&["Nat", "mul"]), nat(2), nat(3)),
                nat(1),
            ),
        );
        let rhs = app2(c(&["Nat", "add"]), b.clone(), nat(7));
        let goal = eq_prop_expr(&Level::one(), &nat_ty, &lhs, &rhs);

        let hyps = vec![GrindHypothesis {
            name: n(&["h"]),
            lhs: app(f, app2(c(&["Nat", "add"]), a, nat(0))),
            rhs: b,
            proof: h,
        }];
        let rules = vec![GrindRewriteRule {
            name: n(&["Nat", "add_zero"]),
            lhs: app2(c(&["Nat", "add"]), mv("n"), nat(0)),
            rhs: mv("n"),
            proof_head: c(&["Nat", "add_zero"]),
            bidirectional: false,
        }];

        let grind = GrindEngine::with_default_hooks();
        assert_eq!(
            grind.hook_ids(),
            vec![TheoryHookId(n(&["fln", "grind", "norm_num"]))]
        );
        let outcome = grind.grind(
            &goal,
            &ctx,
            None,
            &hyps,
            &rules,
            &GrindConfig::default(),
            &mut || false,
        );
        assert!(
            matches!(outcome, GrindOutcome::Proved { .. }),
            "expected hybrid norm_num + egraph grind Proved, got {outcome:?}"
        );
    }

    #[test]
    fn grind_omega_hook_closes_contradiction_and_respects_cancellation() {
        use fln_bignum::int::BigInt;

        let goal = eq_prop_expr(&Level::one(), &c(&["Nat"]), &nat(0), &nat(1));
        let mut grind = GrindEngine::empty();
        // Contradictory linear system: x <= 0 and -x <= -1 (i.e. x >= 1).
        let constraints = vec![
            LinearConstraint {
                coeffs: vec![BigInt::from_i64(1)],
                bound: BigInt::from_i64(0),
            },
            LinearConstraint {
                coeffs: vec![BigInt::from_i64(-1)],
                bound: BigInt::from_i64(-1),
            },
        ];
        grind.register_hook(Box::new(OmegaLinearHook {
            constraints,
            limits: OmegaLimits::default(),
            proof_builder: |_cs, _cert, _goal| Some(c(&["omega_contradiction_witness"])),
        }));

        let outcome = grind.grind(
            &goal,
            &SimpContext::new(),
            None,
            &[],
            &[],
            &GrindConfig::default(),
            &mut || false,
        );
        assert_eq!(
            outcome,
            GrindOutcome::Proved {
                proof: c(&["omega_contradiction_witness"])
            }
        );

        // Cancellation returns typed Inconclusive.
        assert!(matches!(
            grind.grind(
                &goal,
                &SimpContext::new(),
                None,
                &[],
                &[],
                &GrindConfig::default(),
                &mut || true,
            ),
            GrindOutcome::Inconclusive { .. }
        ));
    }

    #[test]
    fn grind_returns_simplified_when_simp_progresses_but_egraph_saturates() {
        let nat_ty = c(&["Nat"]);
        let t_nat = TypedExpr::new(nat_ty.clone(), Level::one());
        let a = Expr::fvar(FVarId(n(&["a"])));
        let b = Expr::fvar(FVarId(n(&["b"])));
        let mut ctx = SimpContext::new();
        ctx.add_head(
            c(&["Nat", "add"]),
            vec![t_nat.clone(), t_nat.clone()],
            t_nat,
        );
        ctx.add_atom(a.clone(), nat_ty.clone(), Level::one());
        ctx.add_atom(b.clone(), nat_ty.clone(), Level::one());

        let mut set = crate::simp::SimpSet::new();
        set.insert(crate::simp::SimpRule {
            name: n(&["Nat", "add_zero"]),
            level_params: Vec::new(),
            lhs: app2(c(&["Nat", "add"]), mv("n"), nat(0)),
            rhs: mv("n"),
            proof: c(&["Nat", "add_zero"]),
            priority: 1000,
        });
        let simp = SimpEngine::compile(&set).expect("compile simp");

        // `a + 0 = b` cannot be closed, so `grind` simplifies it to `a = b`.
        let goal = eq_prop_expr(
            &Level::one(),
            &nat_ty,
            &app2(c(&["Nat", "add"]), a.clone(), nat(0)),
            &b,
        );
        let expected_new_goal = eq_prop_expr(&Level::one(), &nat_ty, &a, &b);
        let grind = GrindEngine::with_default_hooks();
        let outcome = grind.grind(
            &goal,
            &ctx,
            Some(&simp),
            &[],
            &[],
            &GrindConfig::default(),
            &mut || false,
        );
        assert_eq!(
            outcome,
            GrindOutcome::Simplified {
                new_goal: expected_new_goal
            }
        );
    }

    #[test]
    fn grind_handles_empty_context_transitivity_and_shared_dag_without_blowup() {
        let nat_ty = c(&["Nat"]);
        let a = Expr::fvar(FVarId(n(&["a"])));
        let b = Expr::fvar(FVarId(n(&["b"])));
        let d = Expr::fvar(FVarId(n(&["d"])));
        let h1 = Expr::fvar(FVarId(n(&["h1"])));
        let h2 = Expr::fvar(FVarId(n(&["h2"])));

        // Transitivity `a = b`, `b = d` |- `a = d` with an empty SimpContext.
        let goal = eq_prop_expr(&Level::one(), &nat_ty, &a, &d);
        let hyps = vec![
            GrindHypothesis {
                name: n(&["h1"]),
                lhs: a,
                rhs: b.clone(),
                proof: h1,
            },
            GrindHypothesis {
                name: n(&["h2"]),
                lhs: b,
                rhs: d,
                proof: h2,
            },
        ];
        let grind = GrindEngine::empty();
        assert!(matches!(
            grind.grind(
                &goal,
                &SimpContext::new(),
                None,
                &hyps,
                &[],
                &GrindConfig::default(),
                &mut || false,
            ),
            GrindOutcome::Proved { .. }
        ));

        // Shared DAG of depth 32 has only 33 unique nodes (not 2^32).
        let mut dag = nat(1);
        for _ in 0..32 {
            dag = Expr::app(dag.clone(), dag);
        }
        let mut subterms = Vec::new();
        let mut seen = BTreeMap::new();
        let mut steps = 0u64;
        assert!(collect_subterms(
            &dag,
            &mut seen,
            &mut subterms,
            &mut steps,
            10_000,
            &mut || false
        ));
        assert_eq!(subterms.len(), 33);
        assert!(steps < 200, "shared DAG traversal blew up: steps={steps}");

        // Shared DAG pattern variable collection is also O(unique DAG nodes).
        let mut pat_dag = mv("x");
        for _ in 0..32 {
            pat_dag = Expr::app(pat_dag.clone(), pat_dag);
        }
        let mut pat_steps = 0u64;
        let vars = collect_pattern_vars(&pat_dag, &mut pat_steps, 10_000, &mut || false)
            .expect("collect_pattern_vars on shared DAG");
        assert_eq!(vars, vec![n(&["x"])]);
        assert!(
            pat_steps < 200,
            "shared DAG pattern var scan blew up: pat_steps={pat_steps}"
        );
    }

    #[test]
    fn grind_refuses_mismatched_head_return_sort_instead_of_emitting_ill_typed_proof() {
        let nat_ty = c(&["Nat"]);
        let bool_ty = c(&["Bool"]);
        let t_nat = TypedExpr::new(nat_ty.clone(), Level::one());
        let t_bool = TypedExpr::new(bool_ty, Level::one());
        let f = Expr::fvar(FVarId(n(&["f"])));
        let a = Expr::fvar(FVarId(n(&["a"])));
        let b = Expr::fvar(FVarId(n(&["b"])));
        let h = Expr::fvar(FVarId(n(&["h"])));

        // Deliberately misregister `f : Nat → Bool` while goal claims `@Eq Nat (f a) (f b)`.
        let mut ctx = SimpContext::new();
        ctx.add_head(f.clone(), vec![t_nat], t_bool);
        ctx.add_atom(a.clone(), nat_ty.clone(), Level::one());
        ctx.add_atom(b.clone(), nat_ty.clone(), Level::one());

        let goal = eq_prop_expr(
            &Level::one(),
            &nat_ty,
            &app(f.clone(), a.clone()),
            &app(f, b.clone()),
        );
        let hyps = vec![GrindHypothesis {
            name: n(&["h"]),
            lhs: a,
            rhs: b,
            proof: h,
        }];
        let outcome = GrindEngine::empty().grind(
            &goal,
            &ctx,
            None,
            &hyps,
            &[],
            &GrindConfig::default(),
            &mut || false,
        );
        assert_eq!(
            outcome,
            GrindOutcome::Stuck,
            "sort-mismatched synthesized proof must never be returned as Proved"
        );
    }
}
