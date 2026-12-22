//! **fln-kernel** — Crucible — the trusted kernel (plan §8, D6; bead
//! franken_lean-zht, K1 bootstrap slice). One authority, nothing else:
//!
//! ```text
//! check : Environment × Declaration × Budget → Outcome<Verdict>
//! ```
//!
//! Covenant posture (§8.1): `forbid(unsafe_code)`; dependencies exactly the
//! allow-direct set (fln-core, fln-env, fln-bignum here; fln-hash joins with the
//! receipt slice); zero I/O, zero threads, zero global mutable state,
//! zero plugin hooks; the ≤ 12 KLOC covenant is CI-enforced by structure-guard.
//!
//! K1 slice scope (beads franken_lean-zht + 5p2 + irm + ap6): typing
//! KR-100..112, whnf KR-200..205 with recursor computation — quotient
//! reduction KR-955, inductive iota KR-316, K conversion KR-317 — literal
//! acceleration KR-313/KR-314, defeq subset KR-300..315 + KR-903, admission
//! KR-970..977 for axioms/definitions (all safety levels)/theorems/opaques and
//! mutual non-safe definition blocks, inductive
//! BLOCK admission KR-600..608 with elimination universes KR-700..702 and
//! full recursor REGENERATION KR-800..803 (decoded rows are untrusted and
//! compared against the kernel's own generation), and quotient initialization
//! KR-950..954. Every
//! exhaustion is a typed [`fln_core::outcome::Outcome::Inconclusive`] carrying
//! bounded resource facts (FL-INV-07); an unimplemented reduction can only cause
//! a rejection, never an acceptance.

#![forbid(unsafe_code)]

pub mod capability;
pub mod council;
pub mod verdict;

mod admit;
mod tc;
mod terms;

use fln_core::diag::ResourceReason;
use fln_core::name::Name;
use fln_core::outcome::{Inconclusive, InternalFault, Outcome, ResourceUsage};
use fln_env::constants::{
    AxiomVal, ConstantInfo, DefinitionSafety, DefinitionVal, OpaqueVal, QuotVal, TheoremVal,
};
use fln_env::environment::Environment;

pub use crate::admit::InductiveBlock;
use crate::tc::{Stop, TypeChecker};
use crate::verdict::{Budget, RejectClass, Verdict};

/// The declaration envelope. Axioms, definitions (all safety levels), and
/// theorems check individually; an inductive block (types + constructors +
/// recursors, decoded and untrusted), a non-safe mutual definition block, and
/// the quotient initialization check as units. The block rules are
/// KR-6xx/7xx/8xx/95x and KR-977 (beads franken_lean-ap6 and
/// franken_lean-zht).
#[derive(Debug, Clone, PartialEq)]
pub enum Declaration {
    Axiom(AxiomVal),
    Defn(DefinitionVal),
    Thm(TheoremVal),
    Opaque(OpaqueVal),
    Mutual(Vec<DefinitionVal>),
    Inductive(InductiveBlock),
    Quotient(Vec<QuotVal>),
}

impl Declaration {
    fn name(&self) -> Option<&Name> {
        match self {
            Declaration::Axiom(v) => Some(&v.base.name),
            Declaration::Defn(v) => Some(&v.base.name),
            Declaration::Thm(v) => Some(&v.base.name),
            Declaration::Opaque(v) => Some(&v.base.name),
            Declaration::Mutual(_) | Declaration::Inductive(_) | Declaration::Quotient(_) => None,
        }
    }

    fn level_params(&self) -> &[Name] {
        match self {
            Declaration::Axiom(v) => &v.base.level_params,
            Declaration::Defn(v) => &v.base.level_params,
            Declaration::Thm(v) => &v.base.level_params,
            Declaration::Opaque(v) => &v.base.level_params,
            Declaration::Mutual(_) | Declaration::Inductive(_) | Declaration::Quotient(_) => &[],
        }
    }

    fn checking_safety(&self) -> DefinitionSafety {
        // Pin add_axiom permits unsafe references only in an unsafe axiom.
        // add_opaque deliberately uses a safe checker even for unsafe opaques;
        // non-safe definitions have their own admission paths below.
        match self {
            Declaration::Axiom(v) if v.is_unsafe => DefinitionSafety::Unsafe,
            _ => DefinitionSafety::Safe,
        }
    }
}

/// The kernel's one authority (§8.2b): checks the declaration against the
/// environment under the given budget. Nothing else in the program can admit a
/// constant (FL-INV-02); callers extend the environment only on `Accepted`.
pub fn check(env: &Environment, decl: &Declaration, budget: Budget) -> Outcome<Verdict> {
    if let Some(refusal) = refuse_uncalibrated_budget(budget) {
        return refusal;
    }
    // Block declarations own their freshness/level laws and their scratch
    // environments; they meter consumption themselves.
    match decl {
        Declaration::Inductive(block) => {
            let (outcome, consumption) = admit::check_inductive_block(env, block, budget);
            return check_result_to_outcome(outcome, consumption, budget);
        }
        Declaration::Quotient(decls) => {
            let (outcome, consumption) = admit::check_quotient_init(env, decls, budget);
            return check_result_to_outcome(outcome, consumption, budget);
        }
        Declaration::Mutual(definitions) => {
            return check_mutual_definitions(env, definitions, budget);
        }
        _ => {}
    }
    // Pin add_definition (environment.cpp:160-190): only an UNSAFE definition
    // checks its header against `env`, is added to a scratch environment (so it
    // may be recursive), and checks its body there under an unsafe checker. A
    // PARTIAL `defnDecl` takes the other branch, a default (safe) type checker
    // with no pre-add: the pin rejects it when it is self-recursive (unknown
    // constant) or references a partial constant. Partial recursion is admitted
    // only as a mutual block (`add_mutual`, above), which is how Lean adds
    // partial definitions and how the .olean planner presents them (fln-tio5).
    if let Declaration::Defn(v) = decl
        && v.safety == DefinitionSafety::Unsafe
    {
        return check_nonsafe_definition(env, v, budget);
    }
    let mut checker =
        TypeChecker::new_with_safety(env, decl.level_params(), budget, decl.checking_safety());
    let outcome = check_inner(env, decl, &mut checker);
    let consumption = checker.consumption();
    check_result_to_outcome(outcome, consumption, budget)
}

/// Non-authoritative unfold-count observation for differential diagnostics
/// (`fln-kernel-unfold-differential-tfvw`). Never mints admission tokens.
#[derive(Debug, Clone)]
pub struct UnfoldObservation {
    pub outcome: Outcome<Verdict>,
    pub steps_used: u64,
    pub unfolds: std::collections::BTreeMap<Name, u64>,
    pub cache_summary: String,
}

/// Check `decl` while recording every delta unfold and recursor/quotient
/// reduction into `unfolds` (mirroring Lean 4 `Kernel.Diagnostics.unfoldCounter`).
/// When `force_left_delta` is true, lazy delta always unfolds the left term first
/// (negative control proving the differential detects priority-order divergences).
pub fn observe_unfolds(
    env: &Environment,
    decl: &Declaration,
    budget: Budget,
    force_left_delta: bool,
) -> UnfoldObservation {
    if let Some(refusal) = refuse_uncalibrated_budget(budget) {
        return UnfoldObservation {
            outcome: refusal,
            steps_used: 0,
            unfolds: std::collections::BTreeMap::new(),
            cache_summary: String::new(),
        };
    }
    match decl {
        Declaration::Inductive(_) | Declaration::Quotient(_) | Declaration::Mutual(_) => {
            let outcome = check(env, decl, budget);
            let steps_used = match &outcome {
                Outcome::Complete(Verdict::Accepted { consumption, .. })
                | Outcome::Complete(Verdict::Rejected { consumption, .. }) => {
                    consumption.steps_used
                }
                _ => budget.steps,
            };
            UnfoldObservation {
                outcome,
                steps_used,
                unfolds: std::collections::BTreeMap::new(),
                cache_summary: String::new(),
            }
        }
        Declaration::Defn(v) if v.safety == DefinitionSafety::Unsafe => {
            let outcome = check_nonsafe_definition(env, v, budget);
            let steps_used = match &outcome {
                Outcome::Complete(Verdict::Accepted { consumption, .. })
                | Outcome::Complete(Verdict::Rejected { consumption, .. }) => {
                    consumption.steps_used
                }
                _ => budget.steps,
            };
            UnfoldObservation {
                outcome,
                steps_used,
                unfolds: std::collections::BTreeMap::new(),
                cache_summary: String::new(),
            }
        }
        _ => {
            let mut checker = TypeChecker::new_with_safety(
                env,
                decl.level_params(),
                budget,
                decl.checking_safety(),
            );
            checker.enable_unfold_observation(force_left_delta);
            let outcome = check_inner(env, decl, &mut checker);
            let consumption = checker.consumption();
            let unfolds = checker.take_unfold_counts();
            let cache_summary = checker.cache_diagnostic_summary();
            UnfoldObservation {
                outcome: check_result_to_outcome(outcome, consumption, budget),
                steps_used: consumption.steps_used,
                unfolds,
                cache_summary,
            }
        }
    }
}

fn add_consumption(total: &mut verdict::Consumption, increment: verdict::Consumption) {
    total.steps_used += increment.steps_used;
    total.max_depth = total.max_depth.max(increment.max_depth);
}

fn remaining_budget(budget: Budget, total: verdict::Consumption) -> Budget {
    budget.narrowed(budget.steps.saturating_sub(total.steps_used), budget.depth)
}

/// The only row a non-safe body checker needs in its private recursive
/// environment: name, universe parameters, type, hints, and safety.
///
/// K1 never delta-unfolds `unsafe` or `partial` definitions
/// (`TypeChecker::unfold_definition` admits only `DefinitionSafety::Safe`), so
/// retaining the untrusted body here would be semantically inert while making
/// the scratch environment's identity preflight traverse it *before* the
/// kernel's own budgeted body check. A tiny unreachable placeholder preserves
/// the exact observable header and keeps attacker-sized body work behind the
/// typed kernel budget. The mutual-membership list is metadata the pin says the
/// kernel does not use; it is likewise absent from this non-published scratch
/// row.
fn recursive_header(definition: &DefinitionVal) -> DefinitionVal {
    DefinitionVal {
        base: definition.base.clone(),
        value: fln_core::expr::Expr::sort(fln_core::level::Level::zero()),
        hints: definition.hints,
        safety: definition.safety,
        all: Vec::new(),
    }
}

/// Pin environment.cpp:163-178 (`add_definition`, unsafe branch): header
/// first (name/level laws + the type is a sort, under an unsafe checker), then
/// the body against a scratch env CONTAINING the definition, defeq to the
/// declared type. Unsafe definitions can be recursive — that is exactly why
/// the body checks after the add. A partial `Declaration::Defn` never comes
/// here (fln-tio5); partial recursion goes through `add_mutual`.
fn check_nonsafe_definition(
    env: &Environment,
    v: &DefinitionVal,
    budget: Budget,
) -> Outcome<Verdict> {
    let mut total = verdict::Consumption::default();
    let mut header = TypeChecker::new_with_safety(env, &v.base.level_params, budget, v.safety);
    let header_outcome = check_header(
        env,
        &v.base.name,
        &v.base.level_params,
        &v.base.type_,
        &mut header,
    );
    let c = header.consumption();
    drop(header);
    add_consumption(&mut total, c);
    if let Err(stop) = header_outcome {
        return stop_to_outcome(stop, total, budget);
    }
    // Bounded admission path (`fln-kernel-bounded-decl-admission-ukzx`). The
    // unbounded `add_decl` is gone from every production site in this crate;
    // see `admit::scratch_admit` for why the budget here is explicitly
    // UNBOUNDED rather than absent, and why a non-answer never becomes a
    // rejection.
    let scratch = match crate::admit::scratch_admit(
        env,
        ConstantInfo::Defn(recursive_header(v)),
        &v.base.name,
    ) {
        Ok(scratch) => scratch,
        Err(stop) => return stop_to_outcome(stop, total, budget),
    };
    let remaining = remaining_budget(budget, total);
    let mut body =
        TypeChecker::new_with_safety(&scratch, &v.base.level_params, remaining, v.safety);
    let outcome = (|| -> Result<(), Stop> {
        check_closed_declaration_expr(&v.value)?;
        let value_type = body.infer(&v.value, 0)?;
        if !body.def_eq_public(&value_type, &v.base.type_, 0)? {
            return Err(Stop::Reject(
                RejectClass::DefinitionTypeMismatch,
                format!(
                    "non-safe declaration body type does not match its declared type: body has `{}`, declared `{}`",
                    tc::brief_public(&value_type),
                    tc::brief_public(&v.base.type_)
                ),
            ));
        }
        Ok(())
    })();
    let c = body.consumption();
    add_consumption(&mut total, c);
    check_result_to_outcome(outcome, total, budget)
}

/// Pin `environment::add_mutual` (environment.cpp:224): a mutual definition
/// block is non-empty, uniformly `unsafe` or `partial`, checks every header
/// against the original environment, adds every definition to one private
/// scratch environment, and only then checks every body against that complete
/// block. The scratch value never escapes this function, so a failure in any
/// member publishes none of them.
fn check_mutual_definitions(
    env: &Environment,
    definitions: &[DefinitionVal],
    budget: Budget,
) -> Outcome<Verdict> {
    let mut total = verdict::Consumption::default();
    let outcome = (|| -> Result<(), Stop> {
        let Some(first) = definitions.first() else {
            return Err(Stop::Reject(
                RejectClass::BlockMismatch,
                "invalid empty mutual definition block".to_string(),
            ));
        };
        let safety = first.safety;
        if safety == DefinitionSafety::Safe {
            return Err(Stop::Reject(
                RejectClass::BlockMismatch,
                "mutual definitions must be tagged unsafe or partial".to_string(),
            ));
        }

        // Headers are checked against the ORIGINAL environment. No member is
        // visible while another member's type is checked, matching the pin.
        for definition in definitions {
            if definition.safety != safety {
                return Err(Stop::Reject(
                    RejectClass::BlockMismatch,
                    "mutual definitions must share one safety annotation".to_string(),
                ));
            }
            let remaining = remaining_budget(budget, total);
            let mut checker =
                TypeChecker::new_with_safety(env, &definition.base.level_params, remaining, safety);
            let result = check_header(
                env,
                &definition.base.name,
                &definition.base.level_params,
                &definition.base.type_,
                &mut checker,
            );
            add_consumption(&mut total, checker.consumption());
            result?;
        }

        // Build the complete block privately. `scratch_admit` propagates an
        // environment non-answer as a kernel InternalFault; it never turns one
        // into a rejection (FL-INV-07).
        let mut scratch = env.clone();
        for definition in definitions {
            scratch = crate::admit::scratch_admit(
                &scratch,
                ConstantInfo::Defn(recursive_header(definition)),
                &definition.base.name,
            )?;
        }

        // One shared step allowance across every body. Each checker may carry
        // distinct universe parameters, while the safety context is the
        // block's single annotation.
        for definition in definitions {
            let remaining = remaining_budget(budget, total);
            let mut checker = TypeChecker::new_with_safety(
                &scratch,
                &definition.base.level_params,
                remaining,
                safety,
            );
            let result = (|| -> Result<(), Stop> {
                check_closed_declaration_expr(&definition.value)?;
                let value_type = checker.infer(&definition.value, 0)?;
                if !checker.def_eq_public(&value_type, &definition.base.type_, 0)? {
                    return Err(Stop::Reject(
                        RejectClass::DefinitionTypeMismatch,
                        format!(
                            "mutual declaration `{}` body type does not match its declared type: \
                             body has `{}`, declared `{}`",
                            definition.base.name.to_display_string(),
                            tc::brief_public(&value_type),
                            tc::brief_public(&definition.base.type_)
                        ),
                    ));
                }
                Ok(())
            })();
            add_consumption(&mut total, checker.consumption());
            result?;
        }
        Ok(())
    })();
    check_result_to_outcome(outcome, total, budget)
}

/// Refuse, before the first descent, a budget whose derivation does not apply
/// to this engine in this process (bead `franken_lean-4o3n`).
///
/// This is a **precondition**, not a diagnosis. `Budget::depth` is the only
/// thing standing between a legitimately deep term and a native stack overflow,
/// and a stack overflow is the one exhaustion FL-INV-07 cannot convert into a
/// typed answer — it aborts the process uncatchably. So a ceiling derived from
/// another engine's frames, or for another build's frame sizes (the measured
/// dev/release gap is 9.3x for the identical depth number), has to be refused
/// before the descent starts. There is no "after the fact" in which to type it.
///
/// The refusal is an [`Outcome::Inconclusive`] with an
/// [`fln_core::outcome::InconclusiveCause::AuthorityIncomplete`] cause, which is
/// the precise thing that happened: the kernel could not establish authority
/// over one of its own inputs. FL-INV-07 then applies unchanged — it is never
/// an acceptance and never a rejection, and it mints no capability.
fn refuse_uncalibrated_budget(budget: Budget) -> Option<Outcome<Verdict>> {
    let objection = budget.objection_to_governing(verdict::EngineId::K1)?;
    Some(Outcome::Inconclusive(Inconclusive::authority_incomplete(
        objection.describe(),
    )))
}

fn check_result_to_outcome(
    result: Result<(), Stop>,
    consumption: verdict::Consumption,
    budget: Budget,
) -> Outcome<Verdict> {
    match result {
        Ok(()) => Outcome::complete(Verdict::Accepted { consumption }),
        Err(stop) => stop_to_outcome(stop, consumption, budget),
    }
}

fn stop_to_outcome(
    stop: Stop,
    consumption: verdict::Consumption,
    budget: Budget,
) -> Outcome<Verdict> {
    match stop {
        Stop::Reject(class, message) => Outcome::complete(Verdict::Rejected {
            class,
            message,
            consumption,
        }),
        Stop::Exhausted(reason) => exhaustion_outcome(reason, consumption, budget),
        // Never a Verdict. An internal fault is our accounting failing, and
        // FL-INV-07 forbids rendering it as acceptance OR rejection.
        Stop::Fault(what) => Outcome::InternalFault(fln_core::outcome::InternalFault::new(
            "kernel scratch admission",
            what,
        )),
        Stop::DeferredRecursor { .. } => {
            Outcome::InternalFault(fln_core::outcome::InternalFault::new(
                "kernel recursor continuation",
                "a private whnf recursor continuation escaped the type checker",
            ))
        }
    }
}

fn exhaustion_outcome(
    reason: verdict::ExhaustionReason,
    consumption: verdict::Consumption,
    budget: Budget,
) -> Outcome<Verdict> {
    let usage = match reason {
        verdict::ExhaustionReason::Steps => ResourceUsage {
            reason: ResourceReason::ExecutionSteps,
            allowed: budget.steps,
            observed: consumption.steps_used,
        },
        verdict::ExhaustionReason::Depth => ResourceUsage {
            reason: ResourceReason::RecursionDepth {
                limit: u64::from(budget.depth),
            },
            allowed: u64::from(budget.depth),
            observed: u64::from(consumption.max_depth),
        },
    };
    if usage.is_genuine_exhaustion() {
        Outcome::Inconclusive(Inconclusive::resource(usage))
    } else {
        Outcome::InternalFault(InternalFault::new(
            "FL-INV-07",
            format!(
                "kernel reported {reason:?} exhaustion without exceeding its allowance: \
                 allowed={}, observed={}",
                usage.allowed, usage.observed
            ),
        ))
    }
}

/// Pin `check_no_metavar_no_fvar`: an input declaration must not refer to
/// elaborator locals, including names that a checker will generate when it
/// opens binders. Check the constructor-maintained flags before opening any
/// telescope; rejecting free variables inside `infer` would also reject the
/// legitimate locals used by inductive checking and conversion queries.
fn check_closed_declaration_expr(expr: &fln_core::expr::Expr) -> Result<(), Stop> {
    if expr.has_expr_mvar() || expr.has_level_mvar() {
        return Err(Stop::Reject(
            RejectClass::MVarInKernel,
            "declaration contains metavariables".to_string(),
        ));
    }
    if expr.has_fvar() {
        return Err(Stop::Reject(
            RejectClass::UnknownFVar,
            "declaration contains free variables".to_string(),
        ));
    }
    Ok(())
}

/// The shared header laws (KR-970/971/972) for a single-constant declaration.
fn check_header(
    env: &Environment,
    name: &Name,
    level_params: &[Name],
    type_: &fln_core::expr::Expr,
    checker: &mut TypeChecker<'_>,
) -> Result<(), Stop> {
    if env.contains(name) {
        return Err(Stop::Reject(
            RejectClass::AlreadyDeclared,
            format!("`{}` is already declared", name.to_display_string()),
        ));
    }
    for (i, p) in level_params.iter().enumerate() {
        if level_params[..i].contains(p) {
            return Err(Stop::Reject(
                RejectClass::DuplicateLevelParams,
                format!(
                    "duplicate universe level parameter `{}`",
                    p.to_display_string()
                ),
            ));
        }
    }
    check_closed_declaration_expr(type_)?;
    let type_sort = checker.infer(type_, 0)?;
    let type_sort = checker.whnf_public(&type_sort, 0)?;
    if !matches!(type_sort.node(), fln_core::expr::ExprNode::Sort { .. }) {
        return Err(Stop::Reject(
            RejectClass::SortExpected,
            "declaration type is not a sort".to_string(),
        ));
    }
    Ok(())
}

fn check_inner(
    env: &Environment,
    decl: &Declaration,
    checker: &mut TypeChecker<'_>,
) -> Result<(), Stop> {
    // KR-970: one name, one constant.
    if let Some(name) = decl.name()
        && env.contains(name)
    {
        return Err(Stop::Reject(
            RejectClass::AlreadyDeclared,
            format!("`{}` is already declared", name.to_display_string()),
        ));
    }
    // KR-971: distinct level parameters.
    let params = decl.level_params();
    for (i, p) in params.iter().enumerate() {
        if params[..i].contains(p) {
            return Err(Stop::Reject(
                RejectClass::DuplicateLevelParams,
                format!(
                    "duplicate universe level parameter `{}`",
                    p.to_display_string()
                ),
            ));
        }
    }
    // KR-972: the type checks to a sort.
    let (type_, body): (&fln_core::expr::Expr, Option<&fln_core::expr::Expr>) = match decl {
        Declaration::Axiom(v) => (&v.base.type_, None),
        Declaration::Defn(v) => (&v.base.type_, Some(&v.value)),
        Declaration::Thm(v) => (&v.base.type_, Some(&v.value)),
        Declaration::Opaque(v) => (&v.base.type_, Some(&v.value)),
        // Dispatched to admit.rs before this path; nothing to do here.
        Declaration::Mutual(_) | Declaration::Inductive(_) | Declaration::Quotient(_) => {
            return Ok(());
        }
    };
    check_closed_declaration_expr(type_)?;
    let type_sort = checker.infer(type_, 0)?;
    let type_sort = checker.whnf_public(&type_sort, 0)?;
    if !matches!(type_sort.node(), fln_core::expr::ExprNode::Sort { .. }) {
        return Err(Stop::Reject(
            RejectClass::SortExpected,
            "declaration type is not a sort".to_string(),
        ));
    }
    // KR-974 (theorems): the type must be a proposition.
    if matches!(decl, Declaration::Thm(_)) {
        let is_prop = matches!(
            type_sort.node(),
            fln_core::expr::ExprNode::Sort { level } if level.is_equiv(&fln_core::level::Level::zero())
        );
        if !is_prop {
            return Err(Stop::Reject(
                RejectClass::TheoremNotProp,
                "theorem type must be a proposition".to_string(),
            ));
        }
    }
    // KR-974 (bodies): the inferred body type must be defeq to the declared type.
    if let Some(body) = body {
        check_closed_declaration_expr(body)?;
        let body_type = checker.infer(body, 0)?;
        if !checker.def_eq_public(&body_type, type_, 0)? {
            return Err(Stop::Reject(
                RejectClass::DefinitionTypeMismatch,
                format!(
                    "declaration body type does not match its declared type: body has `{}`, declared `{}`",
                    tc::brief_public(&body_type),
                    tc::brief_public(type_)
                ),
            ));
        }
    }
    Ok(())
}

/// A standalone defeq query under the same budget discipline (the K2/Tribunal
/// cross-check surface). Verdict semantics match [`check`].
pub fn check_def_eq(
    env: &Environment,
    lparams: &[Name],
    t: &fln_core::expr::Expr,
    s: &fln_core::expr::Expr,
    budget: Budget,
) -> Outcome<Verdict> {
    def_eq_query(env, lparams, t, s, budget, None)
}

/// Delta restrictions for one conversion query. The borrowed set is immutable
/// for the whole query, including its private normalization caches.
/// Restrictions cannot grant declaration authority or enable any reduction
/// unavailable to the ordinary kernel.
#[derive(Debug, Clone, Copy)]
pub struct DefEqUnfolding<'a> {
    pub opaque_definitions: &'a std::collections::BTreeSet<Name>,
    pub unfold_theorems: bool,
    pub allow_unsafe: bool,
}

/// An equality query with caller-selected delta restrictions. Elaboration uses
/// this to preserve its reducibility settings while retaining the kernel's
/// conversion rules. [`check`], [`check_def_eq`] and declaration admission keep
/// their ordinary unfolding policy. The supplied budget is used unchanged.
pub fn check_def_eq_with_unfolding(
    env: &Environment,
    lparams: &[Name],
    t: &fln_core::expr::Expr,
    s: &fln_core::expr::Expr,
    budget: Budget,
    unfolding: DefEqUnfolding<'_>,
) -> Outcome<Verdict> {
    def_eq_query(env, lparams, t, s, budget, Some(unfolding))
}

/// Check a term at an expected type under one query's delta restrictions.
/// Both the original term and its expected type are inferred under the policy;
/// an application cannot hide a forbidden argument conversion behind an equal
/// result type. This query admits no declaration and uses the supplied budget
/// unchanged. Ordinary declaration checking retains its own unfolding policy.
pub fn check_type_with_unfolding(
    env: &Environment,
    lparams: &[Name],
    value: &fln_core::expr::Expr,
    expected: &fln_core::expr::Expr,
    budget: Budget,
    unfolding: DefEqUnfolding<'_>,
) -> Outcome<Verdict> {
    if let Some(refusal) = refuse_uncalibrated_budget(budget) {
        return refusal;
    }
    let mut checker = TypeChecker::new_for_def_eq(env, lparams, budget, Some(unfolding));
    let outcome = (|| {
        let type_sort = checker.infer(expected, 0)?;
        let type_sort = checker.whnf_public(&type_sort, 0)?;
        if !matches!(type_sort.node(), fln_core::expr::ExprNode::Sort { .. }) {
            return Err(Stop::Reject(
                RejectClass::SortExpected,
                "expected type is not a sort".to_string(),
            ));
        }
        let inferred = checker.infer(value, 0)?;
        checker.def_eq_public(&inferred, expected, 0)
    })();
    conversion_query_outcome(outcome, checker.consumption(), budget)
}

/// Advisory Hindsight witness conversion query (`FLNWIT01`, FL-INV-06).
pub fn check_def_eq_with_witness(
    env: &Environment,
    lparams: &[Name],
    declaration: &str,
    t: &fln_core::expr::Expr,
    s: &fln_core::expr::Expr,
    budget: Budget,
    witness_budget: fln_core::arena::WitnessBudget,
) -> (Outcome<Verdict>, fln_core::arena::ConversionWitnessLog) {
    let mut log = fln_core::arena::ConversionWitnessLog::new(declaration, witness_budget);
    if let Some(refusal) = refuse_uncalibrated_budget(budget) {
        return (refusal, log);
    }
    let mut checker = TypeChecker::new_for_def_eq(env, lparams, budget, None);
    checker.set_witness_log(log);
    let outcome = checker.def_eq_public(t, s, 0);
    log = checker
        .take_witness_log()
        .unwrap_or_else(|| fln_core::arena::ConversionWitnessLog::new(declaration, witness_budget));
    (
        conversion_query_outcome(outcome, checker.consumption(), budget),
        log,
    )
}

fn def_eq_query(
    env: &Environment,
    lparams: &[Name],
    t: &fln_core::expr::Expr,
    s: &fln_core::expr::Expr,
    budget: Budget,
    unfolding: Option<DefEqUnfolding<'_>>,
) -> Outcome<Verdict> {
    if let Some(refusal) = refuse_uncalibrated_budget(budget) {
        return refusal;
    }
    let mut checker = TypeChecker::new_for_def_eq(env, lparams, budget, unfolding);
    let outcome = checker.def_eq_public(t, s, 0);
    conversion_query_outcome(outcome, checker.consumption(), budget)
}

fn conversion_query_outcome(
    outcome: Result<bool, Stop>,
    consumption: verdict::Consumption,
    budget: Budget,
) -> Outcome<Verdict> {
    match outcome {
        Ok(true) => Outcome::complete(Verdict::Accepted { consumption }),
        Ok(false) => Outcome::complete(Verdict::Rejected {
            class: RejectClass::NotDefEq,
            message: "terms are not definitionally equal".to_string(),
            consumption,
        }),
        Err(Stop::Reject(class, message)) => Outcome::complete(Verdict::Rejected {
            class,
            message,
            consumption,
        }),
        Err(Stop::Fault(what)) => Outcome::InternalFault(fln_core::outcome::InternalFault::new(
            "kernel scratch admission",
            what,
        )),
        Err(Stop::DeferredRecursor { .. }) => {
            Outcome::InternalFault(fln_core::outcome::InternalFault::new(
                "kernel recursor continuation",
                "a private whnf recursor continuation escaped the type checker",
            ))
        }
        Err(Stop::Exhausted(reason)) => exhaustion_outcome(reason, consumption, budget),
    }
}
