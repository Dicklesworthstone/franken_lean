//! Proof-producing simplification with explicit and immutable registered rules.
//! Rules are tried deterministically and re-instantiated for every application.
//! An unsuccessful alternative restores its complete elaboration state while
//! retaining spent work. Every productive step is ordinary Eq.rec transport.

mod ac;
mod aclt;
mod arith;
mod auto_unfold;
mod binders;
mod conditional;
mod config;
mod congr;
mod decide;
mod dsimp;
mod index_config;
mod key_filter;
mod locations;
mod norm_cast;
mod rule_changes;
mod simpa;
mod simproc;
mod suggest;
mod unfold;
pub(super) use arith::SimpArgKind;
pub(in crate::source::tactics) use arith::expr_lt as ac_expr_lt;

use super::matching::RigidTypeHead;
use super::*;
use crate::lctx::LocalContext;
use crate::ordered::OrdSet;
use aclt::{SimpPlace, SimpReach, SimpRewrite};
use auto_unfold::AutoUnfold;
pub(in crate::source) use config::SimpConfig;
use fln_core::expr::BinderInfo;
use fln_core::fast_map::{FastMap, FastSet};
use fln_env::environment::Environment;
use rule_changes::{MovedRun, RuleChanges};
use simproc::NatSimprocs;
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex, PoisonError};
use unfold::UnfoldResult;

const MAX_SIMPLIFICATION_STEPS: usize = 256;
const MAX_DISCHARGER_FRAMES: usize = 8;

type NamedSimpSelection = (Vec<scope::simp::SimpEntry>, BTreeSet<Name>);

struct SimpaCompletion {
    evidence: Typed,
    deferred_evidence: Option<Typed>,
    holes: Vec<MVarId>,
    prior_holes: HashSet<MVarId>,
    use_reducible: bool,
    tactic_start: usize,
}

/// Registered names are resolved once by the attribute command. They must not
/// be reparsed or captured by a same-named local or a later namespace scope.
#[derive(Clone)]
pub(in crate::source) struct PreelaboratedSimpRule {
    pub(super) level_params: Vec<Name>,
    pub(super) term: Typed,
    pub(super) keys: [Option<SimpKey>; 2],
    pub(super) fvars: Vec<FVarId>,
}

fn collect_expr_fvars(roots: &[&Expr]) -> Vec<FVarId> {
    let mut found = Vec::new();
    let mut seen_fvars = HashSet::new();
    let mut visited = HashSet::new();
    let mut pending: Vec<&Expr> = roots.to_vec();
    while let Some(expr) = pending.pop() {
        if !visited.insert(expr.allocation_identity()) {
            continue;
        }
        match expr.node() {
            ExprNode::FVar { id } => {
                if seen_fvars.insert(id.clone()) {
                    found.push(id.clone());
                }
            }
            ExprNode::App { f, a } => {
                pending.push(a);
                pending.push(f);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                pending.push(body);
                pending.push(binder_type);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                pending.push(body);
                pending.push(value);
                pending.push(type_);
            }
            ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => {
                pending.push(expr);
            }
            ExprNode::BVar { .. }
            | ExprNode::MVar { .. }
            | ExprNode::Sort { .. }
            | ExprNode::Const { .. }
            | ExprNode::Lit { .. } => {}
        }
    }
    found
}

#[derive(Clone)]
pub(in crate::source) enum SimpRule<'a> {
    Explicit(RewriteRule<'a>),
    /// A registered rule. The default set's lie in the list that all calls share
    /// ([`SimpRuleStore`]): a call goes through thousands and rewrites with a few.
    Global(Cow<'a, scope::simp::SimpEntry>),
    /// The pin tries named theorem sets after the initial set, comparing priorities
    /// only within each set. This is a boundary, never a rewrite candidate. Its
    /// erasures also constrain automatic unfolding across all selected sets.
    SetBoundary(Arc<BTreeSet<Name>>),
    /// A wildcard selects a proof by local identity, not its display spelling.
    /// Location simplification remaps this identity when replacing the local.
    Local(FVarId),
    /// A per-call proof procedure, never a rewrite candidate. The pin replaces
    /// its default discharger when this syntax is present.
    Discharger(&'a Syntax),
    /// Discharger-only rule for `norm_cast`: searches local assumptions by defeq
    /// without rewriting with them (`Lean.Elab.Tactic.NormCast.prove`).
    LocalAssumption,
    /// The AC tactic's class-directed normalization. It is never part of the
    /// ordinary simp set and selects no user or registered simp theorems.
    Ac,
    /// `+arith`'s linear normalization (`arith.rs`), always the last rule: the pin's
    /// `simpArith` runs after `rewritePost` (`Rewrite.lean:542-546`). It rewrites; it never
    /// closes a goal by itself.
    Arith,
    /// `+decide`'s decision of closed propositions (`decide.rs`), a pre-step: the
    /// pin's `simpUsingDecide` ends `preDefault` (`Rewrite.lean:536-540`), which runs at a node
    /// before its post rewrites.
    Decide,
    /// The `reduceIte`/`reduceDIte` pre-simprocs (default on `simp`, selectable via
    /// `↓reduceIte`/`↓reduceDIte` in `simp only`, erasable via `-reduceIte`/`-reduceDIte`).
    /// The depth travels with recursive condition simplification, never in shared state.
    Conditional {
        depth: usize,
        ite: bool,
        dite: bool,
    },
    /// The default numeral simplification procedures the call runs (`simproc.rs`), after every
    /// theorem and before `+arith`'s normalization: the pin's `userPostSimprocs` follows
    /// `rewritePost` and precedes `simpArith` (`Rewrite.lean:542-546`).
    Simprocs(NatSimprocs),
    /// `autoUnfold`'s branch-selecting reduction, including structural smart unfolding.
    AutoUnfold(Arc<AutoUnfold>),
}

pub(in crate::source::tactics::rewrite) struct FailedDischargeCache<'a> {
    pub(super) failed_discharges: &'a mut HashMap<(usize, Expr), usize>,
    pub(super) no_match_entries: &'a HashSet<(usize, Expr, bool)>,
    pub(super) scope: usize,
}
impl<'a> FailedDischargeCache<'a> {
    pub(super) fn reborrow(&mut self) -> FailedDischargeCache<'_> {
        FailedDischargeCache {
            failed_discharges: &mut *self.failed_discharges,
            no_match_entries: self.no_match_entries,
            scope: self.scope,
        }
    }
}
type SimpTargetStep = (usize, (ProofGoal, Expr));

/// Keeps the registered sets that the rules of one call lie in.
#[derive(Default)]
pub(in crate::source) struct SimpRuleStore(
    std::cell::OnceCell<Box<(Arc<scope::simp::SimpSelection>, SimpRuleStore)>>,
);

impl SimpRuleStore {
    fn hold(&self, set: Arc<scope::simp::SimpSelection>) -> &scope::simp::SimpSelection {
        let mut store = self;
        while let Some(held) = store.0.get() {
            store = &held.1;
        }
        &store.0.get_or_init(|| Box::new((set, Self::default()))).0
    }
}

struct SimpRuleSelection<'a> {
    rules: Vec<SimpRule<'a>>,
    erased: HashSet<Name>,
    cond_ite: bool,
    cond_dite: bool,
}
impl SimpRule<'_> {
    fn registered(entry: scope::simp::SimpEntry) -> Self {
        Self::Global(Cow::Owned(entry))
    }

    fn post(&self) -> bool {
        match self {
            Self::Explicit(rule) => rule.post,
            Self::Global(rule) => rule.post,
            Self::Conditional { .. } => false,
            _ => true,
        }
    }

    pub(super) fn is_cleared_local(&self) -> bool {
        matches!(self, Self::Local(id) if id.0.is_anonymous())
    }

    fn reverse(&self) -> bool {
        match self {
            Self::Explicit(rule) => rule.reverse,
            Self::Global(rule) => rule.reverse,
            Self::Local(_)
            | Self::SetBoundary(_)
            | Self::Discharger(_)
            | Self::LocalAssumption
            | Self::Ac
            | Self::Arith
            | Self::Decide
            | Self::Conditional { .. }
            | Self::Simprocs(_)
            | Self::AutoUnfold(_) => false,
        }
    }
}

enum SimpRuleRewriteFilter {
    Impossible,
    Unfiltered,
    RigidProp(RigidTypeHead),
}

impl Context {
    /// Expand explicitly selected definitions for the `unfold` tactic.
    /// Resolution, safety and local-shadowing semantics are shared with explicit
    /// simp unfolding; callers decide which proof-state locations are replaced.
    pub(in crate::source) fn unfold_tactic_expression(
        &mut self,
        names: &[Syntax],
        target: &Expr,
    ) -> Result<(Expr, bool), NatDefinitionElabError> {
        let mut current = target.clone();
        let mut changed = false;
        for syntax in names {
            self.tick()?;
            self.unfold_tactic = true;
            let unfolded = self.with_unfold_tactic_reduction_config(|this| {
                this.unfold_simp_term(syntax, false, &current)
            });
            self.unfold_tactic = false;
            match unfolded? {
                UnfoldResult::NotDefinition => {
                    let name = match syntax {
                        Syntax::Ident { val, .. } => val.clone(),
                        _ => return Err(error(TacticError::MalformedScript)),
                    };
                    return Err(error(TacticError::UnfoldFailed(name)));
                }
                UnfoldResult::Unchanged => {}
                UnfoldResult::Changed(next) => {
                    current = next;
                    changed = true;
                }
            }
        }
        Ok((current, changed))
    }

    /// Recognize a refutation only when the antecedent is known to be a
    /// proposition. An unknown sort is not permission to guess Prop.
    pub(super) fn simp_negated_proposition(
        &mut self,
        type_: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.tick()?;
        // `¬ p` itself: simp prepares its facts at reducible transparency, which keeps `Not`
        // folded, and the pin's `preprocess` reads it as `p = False` (`Expr.not?`).
        if let ExprNode::App { f, a } = type_.node()
            && matches!(f.node(), ExprNode::Const { name, levels }
                if name == &Name::from_components(["Not"]) && levels.is_empty())
        {
            return Ok(Some(a.clone()));
        }
        // `a ≠ b`: `Ne.{u} α a b` unfolds definitionally to `Not (Eq.{u} α a b)`.
        let (head, args) = simp_key_spine(type_);
        if let ExprNode::Const { name, levels } = head.node()
            && *name == Name::from_components(["Ne"])
            && levels.len() == 1
            && args.len() == 3
        {
            return Ok(Some(equality::equation(
                levels[0].clone(),
                args[0].clone(),
                args[1].clone(),
                args[2].clone(),
            )));
        }
        let ExprNode::ForallE {
            binder_type, body, ..
        } = type_.node()
        else {
            return Ok(None);
        };
        if !matches!(body.node(), ExprNode::Const { name, levels }
            if name == &Name::from_components(["False"]) && levels.is_empty())
        {
            return Ok(None);
        }
        let Some(sort) = self.known_type(binder_type)? else {
            return Ok(None);
        };
        let sort = self.whnf(&sort)?;
        Ok(
            matches!(sort.node(), ExprNode::Sort { level } if level.is_always_zero())
                .then(|| binder_type.clone()),
        )
    }

    /// A selected proof of P rewrites P to True; a selected refutation rewrites
    /// P to False. Build an actual equivalence, retaining the original evidence,
    /// then use the same explicit propext/transport path as Iff rewrite rules.
    pub(super) fn simp_proposition_rewrite_rule(
        &mut self,
        rule: Typed,
        reverse: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        if equality_target(&rule.type_).is_some() {
            return Ok(rule);
        }
        self.tick()?;
        let Some(sort) = self.known_type(&rule.type_)? else {
            return Ok(rule);
        };
        let sort = self.whnf(&sort)?;
        if sort.has_expr_mvar()
            || sort.has_level_mvar()
            || !self.proof_types_match(&sort, &Expr::sort(Level::zero()))?
        {
            return Ok(rule);
        }
        // Reversing a fact's generated True/False rule is not an orientation
        // request on an equality. Keep that unsupported form a typed refusal.
        if reverse {
            return Err(error(TacticError::ExpectedEquality));
        }
        let lambda = |domain, body| Expr::lam(Name::anonymous(), domain, body, BinderInfo::Default);
        let (left, right, forward, backward) = if let Some(proposition) =
            self.simp_negated_proposition(&rule.type_)?
        {
            // Mirror `SimpTheorems.preprocess` (`Lean/Meta/Tactic/Simp/SimpTheorems.lean:360-377`):
            // `¬(lhs = true)` / `lhs ≠ true` rewrites `lhs` to `false` via `Bool.of_not_eq_true`,
            // and `¬(lhs = false)` / `lhs ≠ false` rewrites `lhs` to `true` via `Bool.of_not_eq_false`.
            if let Some((level, alpha, lhs, rhs)) = equality_target(&proposition)
                && level.normalize() == Level::one()
                && matches!(alpha.node(), ExprNode::Const { name, levels }
                        if name == &Name::from_components(["Bool"]) && levels.is_empty())
            {
                let bool_true = Name::from_components(["Bool", "true"]);
                let bool_false = Name::from_components(["Bool", "false"]);
                let of_not_eq_true = Name::from_components(["Bool", "of_not_eq_true"]);
                let of_not_eq_false = Name::from_components(["Bool", "of_not_eq_false"]);
                if matches!(rhs.node(), ExprNode::Const { name, levels } if *name == bool_true && levels.is_empty())
                    && simp_has_bool_of_not_eq(&self.txn.env, &of_not_eq_true)
                {
                    let helper = self.constant(&of_not_eq_true)?.value;
                    let target_rhs = Expr::const_(bool_false, Vec::new());
                    return Ok(Typed {
                        value: app(helper, [lhs.clone(), rule.value]),
                        type_: equality::equation(level, alpha, lhs, target_rhs),
                    });
                }
                if matches!(rhs.node(), ExprNode::Const { name, levels } if *name == bool_false && levels.is_empty())
                    && simp_has_bool_of_not_eq(&self.txn.env, &of_not_eq_false)
                {
                    let helper = self.constant(&of_not_eq_false)?.value;
                    let target_rhs = Expr::const_(bool_true, Vec::new());
                    return Ok(Typed {
                        value: app(helper, [lhs.clone(), rule.value]),
                        type_: equality::equation(level, alpha, lhs, target_rhs),
                    });
                }
            }
            let false_ = self.constant(&Name::from_components(["False"]))?.value;
            let recursor =
                Expr::const_(Name::from_components(["False", "rec"]), vec![Level::zero()]);
            let motive = lambda(false_.clone(), proposition.clone());
            let from_false = lambda(
                false_.clone(),
                app(recursor, [motive, Expr::bvar(0).expect("zero index")]),
            );
            (proposition, false_, rule.value, from_false)
        } else {
            let true_ = self.constant(&Name::from_components(["True"]))?.value;
            let intro = self
                .constant(&Name::from_components(["True", "intro"]))?
                .value;
            let to_true = lambda(rule.type_.clone(), intro);
            let from_true = lambda(true_.clone(), rule.value);
            (rule.type_, true_, to_true, from_true)
        };
        let iff = self.constant(&Name::from_components(["Iff"]))?.value;
        let intro = self
            .constant(&Name::from_components(["Iff", "intro"]))?
            .value;
        Ok(Typed {
            value: app(intro, [left.clone(), right.clone(), forward, backward]),
            type_: app(iff, [left, right]),
        })
    }

    /// An erasure names a global declaration, even when a local has the same
    /// spelling. Hypothesis erasure belongs to the separate `[*]` profile.
    fn simp_erasure_name(&mut self, name: &Name) -> Result<Name, NatDefinitionElabError> {
        for _ in 0..self
            .source_scope
            .opened
            .len()
            .saturating_add(
                scope::components(&self.source_scope.namespace)
                    .map_err(|e| failure(SourceInferenceError::NameScope(e)))?
                    .len(),
            )
            .saturating_add(1)
            .saturating_mul(self.source_scope.import_all_modules.len().saturating_add(1))
        {
            self.tick()?;
        }
        self.source_scope
            .resolve(name, |candidate| self.txn.env.contains(candidate))
            .map_err(|e| failure(SourceInferenceError::NameScope(e)))?
            .ok_or_else(|| failure(SourceInferenceError::UnknownConstant(name.clone())))
    }

    /// `resolveSimpIdTheorem?` (Lean/Elab/Tactic/Simp.lean) first resolves an
    /// identifier as a term, then looks up its macro-scope-erased spelling as a
    /// simp extension. Parenthesized terms and names captured by locals, globals,
    /// namespaces or explicit quotation metadata must keep ordinary term meaning.
    fn simp_named_set(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<NamedSimpSelection>, NatDefinitionElabError> {
        let Syntax::Ident { val, .. } = syntax else {
            return Ok(None);
        };
        let set = val.erase_macro_scopes();
        if !scope::simp::named::is_set(&set) {
            return Ok(None);
        }
        self.tick()?;
        // The pin also falls back to the extension after ambiguous term lookup.
        // Resource limits and unsupported captured references still propagate.
        if self
            .resolve_unambiguous_identifier_name(syntax)?
            .0
            .is_some()
        {
            return Ok(None);
        }
        let (entries, erased) = self.cached_named_simp_set(&set)?;
        for _ in entries.iter() {
            self.tick()?;
        }
        Ok(Some((
            entries.iter().map(|entry| entry.rule.clone()).collect(),
            erased,
        )))
    }

    /// Keep the origin of a bare global selection while assembling this call's
    /// rule set. Applied lemmas have their own expression origin: erasing the
    /// global does not erase an explicitly instantiated proof. Only a bare
    /// identifier selects a global: the pin's `resolveSimpIdTheorem?` matches
    /// `$id:ident`, so `(f)` is an ordinary term rule (bead `franken_lean-jxw`'s
    /// `native_default_simp` row). Local shadowing follows ordinary term lookup.
    fn simp_rule_global(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        self.tick()?;
        let Syntax::Ident { val, .. } = syntax else {
            return self.simp_cdot_function_alias(syntax);
        };
        // A local, or a field of one (`h.symm`, `v.property`): the pin resolves a dotted name
        // whose head is a local as a projection of that local before any global name, so it
        // is elaborated as a term, not looked up as a constant.
        let mut head = val.clone();
        while !head.parent().is_anonymous() {
            head = head.parent();
        }
        if self.txn.lctx.find_by_user_name(val).is_some()
            || self.txn.lctx.find_by_user_name(&head).is_some()
        {
            return Ok(None);
        }
        let Some(resolved) = self.resolve_source_name(val)? else {
            // A dotted identifier whose prefix resolves to a value/theorem constant
            // (e.g. `dvd_iff_mod_eq_zero.mp`, `eq_comm.mp`, `Nat.le_refl.symm`) is
            // generalized field notation; mirror `elabSimpArgs` by returning `None`
            // so term elaboration resolves the projection instead of refusing it as
            // an unknown constant. Type formers (`Nat.bogus`, `List.bogus`) stay
            // refused here.
            let mut prefix = val.parent();
            while !prefix.is_anonymous() {
                self.tick()?;
                if let Some(base) = self.resolve_source_name(&prefix)?
                    && let Some(info) = self.txn.env.find(&base)
                {
                    let mut result = &info.constant_val().type_;
                    while let ExprNode::ForallE { body, .. } = result.node() {
                        result = body;
                    }
                    if !matches!(result.node(), ExprNode::Sort { .. }) {
                        return Ok(None);
                    }
                }
                prefix = prefix.parent();
            }
            return Err(failure(SourceInferenceError::UnknownConstant(val.clone())));
        };
        let global = self.txn.lctx.find_by_user_name(&resolved).is_none()
            && self.txn.env.contains(&resolved);
        // `resolveSimpIdTheorem?` resolves it with `Term.resolveId?`, which checks it.
        if global {
            self.note_deprecated_identifier(&resolved, syntax)?;
        }
        Ok(global.then_some(resolved))
    }

    /// Mirror `Term.elabCDotFunctionAlias?` (`Lean/Elab/BuiltinNotation.lean:379-408`) for
    /// simp arguments such as `·∘·`, `(·∘·)`, `·+·`, `!·`: when every argument of an
    /// operator/application is a `·` placeholder (or a permutation of `expand_cdot_node`'s
    /// synthesized binders for a parenthesized cdot function), resolve the head identifier
    /// as a global constant to unfold or apply.
    pub(super) fn simp_cdot_function_alias(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        let mut current = syntax;
        while let Some(inner) = parenthesized_inner(current)? {
            self.tick()?;
            current = inner;
        }
        let mut owned: Option<Syntax> = None;
        if let Some(name) = self.simp_cdot_builtin_alias(current)? {
            if self.txn.lctx.find_by_user_name(&name).is_none() && self.txn.env.contains(&name) {
                self.note_deprecated(&name, super::super::super::deprecated::syntax_span(current))?;
                return Ok(Some(name));
            }
            return Ok(None);
        }
        if let Some(provider) = self.source_scope.tactic_macros.clone() {
            // Inside `by ...` tactics the source macro pass stops at `Term.byTactic`,
            // so user/imported notation macros (e.g. `«term_∘_»` if overridden) may
            // still be unexpanded here; mirror `elabCDotFunctionAlias?`'s `expandMacros`.
            let mut cursor = current.clone();
            let mut expanded_any = false;
            for _ in 0..8 {
                self.tick()?;
                let Some(next) = provider
                    .0
                    .expand_term(
                        &cursor,
                        self.tactic_macro_depth,
                        &self.txn.env,
                        &self.source_scope,
                    )
                    .map_err(|err| failure(SourceInferenceError::TacticMacro(err)))?
                else {
                    break;
                };
                cursor = next;
                expanded_any = true;
            }
            if expanded_any {
                owned = Some(cursor);
            }
        }
        let target = owned.as_ref().unwrap_or(current);
        if let Some(name) = self.simp_cdot_builtin_alias(target)? {
            if self.txn.lctx.find_by_user_name(&name).is_none() && self.txn.env.contains(&name) {
                self.note_deprecated(&name, super::super::super::deprecated::syntax_span(current))?;
                return Ok(Some(name));
            }
            return Ok(None);
        }
        let is_binary_op = |kind: &Name| {
            *kind == parser_kind(&["Term", "binop"])
                || *kind == parser_kind(&["Term", "binop_lazy"])
                || *kind == parser_kind(&["Term", "leftact"])
                || *kind == parser_kind(&["Term", "rightact"])
                || *kind == parser_kind(&["Term", "binrel"])
                || *kind == parser_kind(&["Term", "binrel_no_prop"])
        };
        let is_unary_op = |kind: &Name| *kind == parser_kind(&["Term", "unop"]);
        let head_ident = if let Syntax::Node { kind, args, .. } = target
            && *kind == parser_kind(&["Term", "fun"])
            && args.len() == 2
            && let Syntax::Node {
                kind: body_kind,
                args: body_args,
                ..
            } = &args[1]
            && *body_kind == parser_kind(&["Term", "basicFun"])
            && body_args.len() == 4
            && let Ok(binders) = expect_null_args(&body_args[0], "cdot alias binders")
            && !binders.is_empty()
            && binders.iter().all(|binder| {
                matches!(binder, Syntax::Ident { val, .. } if cdot::is_generated_cdot_binder(val))
            })
        {
            let binder_names: Vec<&Name> = binders
                .iter()
                .filter_map(|binder| match binder {
                    Syntax::Ident { val, .. } => Some(val),
                    _ => None,
                })
                .collect();
            let same_perm = |candidate: &[&Syntax]| -> bool {
                if candidate.len() != binder_names.len() {
                    return false;
                }
                let mut used = vec![false; binder_names.len()];
                for arg in candidate {
                    let Syntax::Ident { val, .. } = arg else {
                        return false;
                    };
                    let Some(pos) = binder_names
                        .iter()
                        .enumerate()
                        .position(|(i, b)| !used[i] && *b == val)
                    else {
                        return false;
                    };
                    used[pos] = true;
                }
                true
            };
            match &body_args[3] {
                Syntax::Node {
                    kind: app_kind,
                    args: app_args,
                    ..
                } if *app_kind == parser_kind(&["Term", "app"]) && app_args.len() == 2 => {
                    match expect_null_args(&app_args[1], "cdot alias app args") {
                        Ok(call_args) => {
                            let refs: Vec<&Syntax> = call_args.iter().collect();
                            same_perm(&refs).then_some(&app_args[0])
                        }
                        Err(_) => None,
                    }
                }
                Syntax::Node {
                    kind: op_kind,
                    args: op_args,
                    ..
                } if is_binary_op(op_kind) && op_args.len() == 4 => {
                    same_perm(&[&op_args[2], &op_args[3]]).then_some(&op_args[1])
                }
                Syntax::Node {
                    kind: op_kind,
                    args: op_args,
                    ..
                } if is_unary_op(op_kind) && op_args.len() == 3 => {
                    same_perm(&[&op_args[2]]).then_some(&op_args[1])
                }
                _ => None,
            }
        } else {
            match target {
                Syntax::Node { kind, args, .. }
                    if *kind == parser_kind(&["Term", "app"]) && args.len() == 2 =>
                {
                    match expect_null_args(&args[1], "cdot alias app args") {
                        Ok(call_args)
                            if !call_args.is_empty() && call_args.iter().all(cdot::is_cdot) =>
                        {
                            Some(&args[0])
                        }
                        _ => None,
                    }
                }
                Syntax::Node { kind, args, .. } if is_binary_op(kind) && args.len() == 4 => {
                    (cdot::is_cdot(&args[2]) && cdot::is_cdot(&args[3])).then_some(&args[1])
                }
                Syntax::Node { kind, args, .. } if is_unary_op(kind) && args.len() == 3 => {
                    cdot::is_cdot(&args[2]).then_some(&args[1])
                }
                _ => None,
            }
        };
        let Some(head_syntax @ Syntax::Ident { .. }) = head_ident else {
            return Ok(None);
        };
        let (Some(resolved), _) = self.resolve_unambiguous_identifier_name(head_syntax)? else {
            return Ok(None);
        };
        if self.txn.lctx.find_by_user_name(&resolved).is_some() || !self.txn.env.contains(&resolved)
        {
            return Ok(None);
        }
        self.note_deprecated_identifier(&resolved, head_syntax)?;
        Ok(Some(resolved))
    }

    fn simp_cdot_builtin_alias(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<Name>, NatDefinitionElabError> {
        let Syntax::Node { kind, args, .. } = syntax else {
            return Ok(None);
        };
        if let Some(notation) = operators::pin_notation(kind) {
            let matches_cdots = match notation {
                operators::PinNotation::Unary(_) => args.len() == 2 && cdot::is_cdot(&args[1]),
                operators::PinNotation::Binary(..) | operators::PinNotation::Relation { .. } => {
                    args.len() == 3 && cdot::is_cdot(&args[0]) && cdot::is_cdot(&args[2])
                }
            };
            if matches_cdots && self.pin_notation_available(notation)? {
                return Ok(Some(notation.function()));
            }
        }
        if args.len() == 3
            && cdot::is_cdot(&args[0])
            && cdot::is_cdot(&args[2])
            && let Some(intrinsic) = crate::bounded_infix_intrinsic(kind, true)
            && intrinsic.spelled_by(&args[1])
        {
            let numeric = match crate::instances::numeric::notation(intrinsic.spelling()) {
                Some((class, method)) if self.has_numeric_class(class)? => {
                    Some(Name::from_components([class, method]))
                }
                _ => None,
            };
            let target = match (&intrinsic, numeric) {
                (crate::BoundedInfixIntrinsic::Fixed { intrinsic, .. }, None) => {
                    Some(intrinsic.clone())
                }
                (crate::BoundedInfixIntrinsic::Fixed { .. }, Some(name))
                | (crate::BoundedInfixIntrinsic::ScalarBeq, Some(name)) => Some(name),
                (crate::BoundedInfixIntrinsic::ScalarBeq, None) => {
                    Some(Name::from_components(["BEq", "beq"]))
                }
                (crate::BoundedInfixIntrinsic::Membership { negated: false }, None) => {
                    Some(Name::from_components(["Membership", "mem"]))
                }
                _ => None,
            };
            if let Some(name) = target {
                return Ok(Some(name));
            }
        }
        if args.len() == 2 && cdot::is_cdot(&args[1]) {
            if kind == &Name::str(Name::anonymous(), "term¬_") {
                return Ok(Some(Name::from_components(["Not"])));
            }
            if kind == &Name::str(Name::anonymous(), "term!_") {
                return Ok(Some(Name::from_components(["Bool", "not"])));
            }
            if kind == &Name::str(Name::anonymous(), "term~~~_") {
                return Ok(Some(Name::from_components(["Complement", "complement"])));
            }
            if kind == &Name::str(Name::anonymous(), "term-_") {
                return Ok(Some(Name::from_components(["Neg", "neg"])));
            }
        }
        if args.len() == 2
            && cdot::is_cdot(&args[0])
            && kind == &Name::str(Name::anonymous(), "term_⁻¹")
        {
            return Ok(Some(Name::from_components(["Inv", "inv"])));
        }
        Ok(None)
    }

    /// The pin elaborates a non-identifier simp argument as a theorem at once
    /// (`elabSimpTheorem`) and refuses it unless its type is a proposition under
    /// its binders (`checkTypeIsProp`: "Invalid simp theorem: Expected a
    /// proposition"). A pi type is a proposition exactly when its sort is `Prop`,
    /// so the sort of the term's type decides; a level that does not normalize to
    /// zero is not a proposition there either. A term this trial cannot elaborate
    /// keeps the per-use path, which refuses or skips it as before.
    fn syntax_contains_by_tactic(
        &mut self,
        syntax: &Syntax,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut pending = vec![syntax];
        while let Some(term) = pending.pop() {
            self.tick()?;
            if let Syntax::Node { kind, args, .. } = term {
                if kind == &parser_kind(&["Term", "byTactic"])
                    || kind == &parser_kind(&["Term", "byTactic'"])
                {
                    return Ok(true);
                }
                pending.extend(args);
            }
        }
        Ok(false)
    }

    fn check_simp_term_is_proposition(
        &mut self,
        syntax: &Syntax,
        reverse: bool,
    ) -> Result<Option<Arc<PreelaboratedSimpRule>>, NatDefinitionElabError> {
        let has_by = self.syntax_contains_by_tactic(syntax)?;
        if has_by && self.simp_discharge_depth >= MAX_DISCHARGER_FRAMES {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let mut trial = self.rewrite_trial();
        // Mirror Lean 4's `withoutModifyingElabMetaStateWithInfo` + `abstractMVars`:
        // prevent the isolated pre-elaboration trial from assigning outer universe
        // metavariables so fresh level holes created for polymorphic rules
        // (e.g. `ite_eq_right (by omega)`) can be abstracted into `level_params`.
        trial.txn.universes.restrict_assignments_to_new();
        if has_by {
            trial.simp_reductions = None;
            trial.simp_active_reductions = None;
            trial.simp_discharge_depth += 1;
            trial
                .txn
                .budget
                .enter_rec()
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        }
        let elaborated = (|| -> Result<Option<(Expr, Typed)>, NatDefinitionElabError> {
            let tactic_start = trial.postponed_tactics.len();
            let term = trial.term(syntax, None)?;
            trial.resolve_instances(false)?;
            trial.resume_postponed_eliminators(false)?;
            trial.flush(false)?;
            if trial.resume_postponed_tactics_from(tactic_start, false)? {
                trial.resolve_instances(false)?;
                trial.flush(false)?;
            }
            // Mirror Lean 4's `elabSimpTheorem` (`Lean/Elab/Tactic/Simp.lean:241`),
            // which runs default instances (`synthesizeSyntheticMVarsUsingDefault`)
            // and postponed synthetic tactics (`postpone := .no`) so numeral-polymorphic
            // terms and `‹_›` / `by ...` subterms resolve once instead of staying unindexed.
            trial.resolve_instances_with_defaults()?;
            trial.resume_postponed_eliminators(false)?;
            trial.flush(false)?;
            if trial.resume_postponed_tactics_from(tactic_start, true)? {
                trial.resolve_instances_with_defaults()?;
                trial.flush(false)?;
            }
            let value = trial.instantiate(&term.value)?;
            let type_ = trial.instantiate(&term.type_)?;
            let Some(sort) = trial.known_type(&type_)? else {
                return Ok(None);
            };
            let sort = trial.whnf(&sort)?;
            let sort = trial.instantiate(&sort)?;
            Ok(Some((sort, Typed { value, type_ })))
        })();
        self.charge_rewrite_trial(&trial);
        // The pin elaborates a term rule once (`elabSimpArgs`): this trial is that elaboration
        // for the deprecated constants it names, and [`Self::simp_rule_term`] checks none.
        if let Some(uses) = trial.deprecated_uses.get(self.deprecated_uses.len()..) {
            self.deprecated_uses.extend_from_slice(uses);
        }
        let (sort, term) = match elaborated {
            Ok(Some(pair)) => pair,
            Ok(None) => return Ok(None),
            Err(err) if !backtrack::recoverable(&err) => return Err(err),
            Err(_) => return Ok(None),
        };
        match sort.node() {
            ExprNode::Sort { level } if !level.normalize().is_zero() => {
                return Err(error(TacticError::InvalidSimpTheorem));
            }
            _ => {}
        }
        if !trial.equations.is_empty() || !trial.postponed_eliminators.is_empty() {
            return Ok(None);
        }
        // Mirror Lean 4's `elabSimpTheorem` (`abstractMVars`): abstract fresh
        // unassigned universe level metavariables (`paramNames`) and expression
        // placeholder metavariables (such as `_` in
        // `simp [(Nat.succ_ne_self _).symm]`, polymorphic `{α : Sort ?u}` in
        // `simp [ite_eq_right (by omega)]`, or dependent instance holes like
        // `[NeZero ?b]` in `simp [Int.mul_ediv_cancel _ (NeZero.ne _)]`) into
        // closed `level_params` and implicit/instance-implicit binders in
        // dependency order so the rule is closed, indexed by head in
        // `PostRuleIndex`, and never re-elaborated from syntax at every subterm.
        let mut level_params = Vec::new();
        let mut mvar_set = if term.value.has_expr_mvar() || term.type_.has_expr_mvar() {
            let mut set = trial.txn.mvars.collect_mvars(&term.type_);
            set.extend(trial.txn.mvars.collect_mvars(&term.value));
            let mut pending_collect: Vec<MVarId> = set.iter().cloned().collect();
            while let Some(id) = pending_collect.pop() {
                self.tick()?;
                if let Some(raw_ty) = trial.txn.mvars.get_decl(&id).map(|decl| decl.type_.clone()) {
                    let decl_ty = trial.instantiate(&raw_ty)?;
                    for dep in trial.txn.mvars.collect_mvars(&decl_ty) {
                        if set.insert(dep.clone()) {
                            pending_collect.push(dep);
                        }
                    }
                }
            }
            set
        } else {
            HashSet::new()
        };
        let mut lmvar_set = super::level_mvars(&term.value);
        lmvar_set.extend(super::level_mvars(&term.type_));
        for id in &mvar_set {
            self.tick()?;
            if let Some(raw_ty) = trial.txn.mvars.get_decl(id).map(|decl| decl.type_.clone()) {
                let decl_ty = trial.instantiate(&raw_ty)?;
                lmvar_set.extend(super::level_mvars(&decl_ty));
            }
        }
        let mut term = term;
        if !lmvar_set.is_empty() {
            let mut lmvars: Vec<LMVarId> = lmvar_set.into_iter().collect();
            lmvars.sort_by(|a, b| a.0.cmp(&b.0));
            for id in lmvars {
                self.tick()?;
                if !trial.txn.universes.assignment_permitted(&id) {
                    return Ok(None);
                }
                let param = trial.fresh_name()?;
                trial.txn.universes.assign(id, Level::param(param.clone()));
                level_params.push(param);
            }
            term.value = trial.instantiate(&term.value)?;
            term.type_ = trial.instantiate(&term.type_)?;
        }
        let term = if !mvar_set.is_empty() {
            let mut remaining: Vec<MVarId> = std::mem::take(&mut mvar_set).into_iter().collect();
            remaining.sort_by(|a, b| a.0.cmp(&b.0));
            let mut binders: Vec<(FVarId, Name, Expr, BinderInfo)> = Vec::new();
            let mut abstracted_fvars: HashSet<FVarId> = HashSet::new();
            while !remaining.is_empty() {
                self.tick()?;
                let mut next_remaining = Vec::new();
                let mut progressed = false;
                for id in remaining {
                    self.tick()?;
                    if self.txn.mvars.get_decl(&id).is_some() {
                        return Ok(None);
                    }
                    let Some(decl) = trial.txn.mvars.get_decl(&id).cloned() else {
                        return Ok(None);
                    };
                    let is_instance = trial.instance_goals.contains(&id);
                    if (decl.kind == MetavarKind::SyntheticOpaque && !is_instance)
                        || decl.delayed.is_some()
                    {
                        return Ok(None);
                    }
                    let mvar_type = trial.instantiate(&decl.type_)?;
                    if mvar_type.has_level_mvar() {
                        return Ok(None);
                    }
                    if mvar_type.has_expr_mvar() {
                        next_remaining.push(id);
                        continue;
                    }
                    if !collect_expr_fvars(&[&mvar_type]).iter().all(|fvar| {
                        self.txn.lctx.find(fvar).is_some() || abstracted_fvars.contains(fvar)
                    }) {
                        return Ok(None);
                    }
                    let binder_info = if is_instance {
                        BinderInfo::InstImplicit
                    } else {
                        BinderInfo::Implicit
                    };
                    let fresh = FVarId(trial.fresh_name()?);
                    if trial
                        .txn
                        .assign_mvar(
                            id,
                            Expr::fvar(fresh.clone()),
                            AssignmentJustification::Tactic {
                                tactic_name: Name::from_components(["simp_abstract_mvars"]),
                            },
                        )
                        .is_err()
                    {
                        return Ok(None);
                    }
                    abstracted_fvars.insert(fresh.clone());
                    binders.push((fresh, decl.user_name, mvar_type, binder_info));
                    progressed = true;
                }
                if !progressed {
                    return Ok(None);
                }
                remaining = next_remaining;
            }
            let mut value = trial.instantiate(&term.value)?;
            let mut type_ = trial.instantiate(&term.type_)?;
            for (fresh, user_name, mvar_type, binder_info) in binders.into_iter().rev() {
                let Ok(abs_val) = value.abstract_fvar(&fresh, 0) else {
                    return Ok(None);
                };
                let Ok(abs_ty) = type_.abstract_fvar(&fresh, 0) else {
                    return Ok(None);
                };
                value = Expr::lam(user_name.clone(), mvar_type.clone(), abs_val, binder_info);
                type_ = Expr::forall_e(user_name, mvar_type, abs_ty, binder_info);
            }
            if value.has_expr_mvar()
                || value.has_level_mvar()
                || type_.has_expr_mvar()
                || type_.has_level_mvar()
            {
                return Ok(None);
            }
            Typed { value, type_ }
        } else {
            if term.value.has_expr_mvar()
                || term.value.has_level_mvar()
                || term.type_.has_expr_mvar()
                || term.type_.has_level_mvar()
            {
                return Ok(None);
            }
            term
        };
        let Ok(table) = crate::reducibility::table(&self.txn.env) else {
            return Ok(None);
        };
        // Mirror Lean 4's `mkSimpTheoremFromExpr` (`SimpTheorems.lean:502`):
        // non-constant proof expressions are indexed with `noIndexAtArgs := true`,
        // keeping head and arity while leaving all argument positions as wildcards
        // so explicit/local rules match through definitional argument reductions
        // (Lean 4 issue #2670) and take DiscrTree precedence over more-specific
        // global `@[simp]` rules (e.g. `simp [mod_eq_of_lt h']` vs `Nat.mod_add_mod`).
        let mut keys = simp_type_keys(&self.txn.env, &table, &term.type_, reverse, true);
        for key in keys.iter_mut().flatten() {
            key.leave_arguments_open();
        }
        let fvars = collect_expr_fvars(&[&term.value, &term.type_]);
        Ok(Some(Arc::new(PreelaboratedSimpRule {
            level_params,
            term,
            keys,
            fvars,
        })))
    }

    pub(super) fn preelaborated_simp_rule_valid(&self, pre: &PreelaboratedSimpRule) -> bool {
        pre.fvars.iter().all(|id| self.txn.lctx.find(id).is_some())
    }

    /// Read the admitted type before allocating a fresh instance of the proof.
    /// Unknown metadata remains an ordinary elaboration candidate.
    fn registered_simp_type(
        &mut self,
        rule: &SimpRule<'_>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let SimpRule::Global(rule) = rule else {
            return Ok(None);
        };
        self.tick()?;
        Ok(self
            .txn
            .env
            .find(rule.proof.as_ref().unwrap_or(&rule.declaration))
            .map(|info| info.constant_val().type_.clone()))
    }

    /// Reject only stable, different outer types. Selected-definition expansion
    /// cannot change an admitted inductive, Sort, or forall into another head.
    fn simp_rule_may_prove(
        &mut self,
        rule: &SimpRule<'_>,
        target: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        if matches!(
            rule,
            SimpRule::Discharger(_) | SimpRule::LocalAssumption | SimpRule::SetBoundary(_)
        ) || rule.is_cleared_local()
            || matches!(
                rule,
                SimpRule::Local(id) if self.simp_excluded_local.as_ref() == Some(id)
            )
        {
            return Ok(false);
        }
        let Some(type_) = self.registered_simp_type(rule)? else {
            return Ok(true);
        };
        if matches!(
            self.rigid_rewrite_type_head(&type_)?,
            Some(RigidTypeHead::Inductive(ref name)) if name == &Name::from_components(["And"])
        ) {
            return Ok(true);
        }
        Ok(!self.rewrite_types_have_distinct_heads(&type_, target)?)
    }

    /// Classify a rule for rigid-proposition head filtering: `Impossible` for
    /// non-rewriting/cleared entries, `Unfiltered` for `Eq`/`Iff`/`And`/non-rigid
    /// rules, or `RigidProp(head)` for a global propositional fact whose admitted
    /// type has a rigid inductive head.
    fn simp_rule_rigid_prop_head(
        &mut self,
        rule: &SimpRule<'_>,
    ) -> Result<SimpRuleRewriteFilter, NatDefinitionElabError> {
        if matches!(
            rule,
            SimpRule::Discharger(_) | SimpRule::LocalAssumption | SimpRule::SetBoundary(_)
        ) || rule.is_cleared_local()
            || matches!(
                rule,
                SimpRule::Local(id) if self.simp_excluded_local.as_ref() == Some(id)
            )
        {
            return Ok(SimpRuleRewriteFilter::Impossible);
        }
        let SimpRule::Global(entry) = rule else {
            return Ok(SimpRuleRewriteFilter::Unfiltered);
        };
        self.tick()?;
        let Some(info) = self
            .txn
            .env
            .find(entry.proof.as_ref().unwrap_or(&entry.declaration))
        else {
            return Ok(SimpRuleRewriteFilter::Unfiltered);
        };
        // A definition selects its body, rather than a rewrite of its type.
        // Keep unsupported reversed facts on the existing typed-refusal path.
        if entry.reverse
            || entry.proof.is_none() && matches!(info, fln_env::constants::ConstantInfo::Defn(_))
        {
            return Ok(SimpRuleRewriteFilter::Unfiltered);
        }
        let type_ = info.constant_val().type_.clone();
        let Some(head @ RigidTypeHead::Inductive(_)) = self.rigid_rewrite_type_head(&type_)? else {
            return Ok(SimpRuleRewriteFilter::Unfiltered);
        };
        if matches!(&head, RigidTypeHead::Inductive(name)
            if name == &Name::from_components(["Eq"])
                || name == &Name::from_components(["Iff"])
                || name == &Name::from_components(["And"]))
        {
            return Ok(SimpRuleRewriteFilter::Unfiltered);
        }
        Ok(SimpRuleRewriteFilter::RigidProp(head))
    }

    fn simp_node_matches_rigid_prop_head(
        &mut self,
        term: &Expr,
        head: &RigidTypeHead,
    ) -> Result<bool, NatDefinitionElabError> {
        if let Some(actual) = self.rigid_rewrite_type_head(term)?
            && actual != *head
        {
            return Ok(false);
        }
        let cannot_be_type = match term.node() {
            ExprNode::Lit { .. } => true,
            ExprNode::FVar { id } => {
                let type_ = self.txn.lctx.find(id).map(|local| local.type_.clone());
                match type_ {
                    Some(type_) => self
                        .rigid_rewrite_type_head(&type_)?
                        .is_some_and(|head| head != RigidTypeHead::Sort),
                    None => false,
                }
            }
            _ => self
                .rigid_rewrite_constant_result(term)?
                .is_some_and(|head| head != RigidTypeHead::Sort),
        };
        Ok(!cannot_be_type)
    }

    /// Root-only variant of [`Self::simp_rule_may_rewrite`] for node-first
    /// matching (`instantiate_simp_rule_at_node`), checking only `term` itself
    /// in O(1) instead of descending into subtrees that root matching ignores.
    fn simp_rule_may_rewrite_at_root(
        &mut self,
        rule: &SimpRule<'_>,
        term: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        match self.simp_rule_rigid_prop_head(rule)? {
            SimpRuleRewriteFilter::Impossible => Ok(false),
            SimpRuleRewriteFilter::Unfiltered => Ok(true),
            SimpRuleRewriteFilter::RigidProp(head) => {
                self.simp_node_matches_rigid_prop_head(term, &head)
            }
        }
    }

    /// A registered fact P rewrites the proposition P, not its evidence.
    /// For a rigid admitted proposition, discard the rule only if every target
    /// occurrence has a distinct rigid head or cannot itself be a type. This
    /// runs before fresh universes, proof construction, or premise conversion.
    /// Equality, equivalence, parameters, aliases, and explicit/local rules keep
    /// the full matcher. No successful conversion is inferred by this filter.
    fn simp_rule_may_rewrite(
        &mut self,
        rule: &SimpRule<'_>,
        target: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let head = match self.simp_rule_rigid_prop_head(rule)? {
            SimpRuleRewriteFilter::Impossible => return Ok(false),
            SimpRuleRewriteFilter::Unfiltered => return Ok(true),
            SimpRuleRewriteFilter::RigidProp(head) => head,
        };
        let mut pending = vec![target];
        let mut visited = HashSet::new();
        while let Some(term) = pending.pop() {
            self.tick()?;
            if !visited.insert(term.allocation_identity()) {
                continue;
            }
            match term.node() {
                ExprNode::App { .. } => {
                    let (app_head, app_args) = simp_key_spine(term);
                    if let Some(proof_args) =
                        self.simp_application_proof_args(app_head, app_args.len())
                    {
                        for (arg, is_proof) in app_args.into_iter().zip(proof_args).rev() {
                            if !is_proof {
                                pending.push(arg);
                            }
                        }
                        pending.push(app_head);
                    } else {
                        pending.extend(children(term).into_iter().rev().flatten());
                    }
                }
                ExprNode::LetE {
                    non_dep: true,
                    type_,
                    body,
                    ..
                } if self.simp_arith_is_proof_type(type_, &[])
                    || (!type_.has_loose_bvars() && self.simp_known_proposition(type_)?) =>
                {
                    pending.push(body);
                    pending.push(type_);
                }
                _ => {
                    pending.extend(children(term).into_iter().rev().flatten());
                }
            }
            if self.simp_node_matches_rigid_prop_head(term, &head)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `rule` may match in the target `index` was built from. The pin's simp
    /// retrieves candidates from a discrimination tree keyed at reducible
    /// transparency and unifies only those; trying all of `Init`'s ~10,000
    /// registered rules at every step exhausted the elaboration budget on ordinary
    /// files (fln-simp-default-set-a4nb). A rule's key is memoized per environment
    /// and charges nothing: it reads only the rule's admitted type. A term or local
    /// rule, an unfolded definition and every shape not keyed here may match.
    fn simp_rule_admitted(
        &self,
        rule: &SimpRule<'_>,
        index: Option<&SimpTargetIndex>,
        side: SimpKeySide,
    ) -> bool {
        if matches!(
            rule,
            SimpRule::Discharger(_) | SimpRule::LocalAssumption | SimpRule::SetBoundary(_)
        ) || rule.is_cleared_local()
        {
            return false;
        }
        if matches!(
            rule,
            SimpRule::Arith
                | SimpRule::Ac
                | SimpRule::Decide
                | SimpRule::Conditional { .. }
                | SimpRule::Simprocs(_)
                | SimpRule::AutoUnfold(_)
        ) {
            return matches!(side, SimpKeySide::Rewrite);
        }
        let Some(index) = index else {
            return true;
        };
        if let Some(entry) = simp_rule_entry(rule) {
            return self.with_simp_key(&entry, &index.environment, &index.table, side, |key| {
                key.is_none_or(|key| index.admits(key))
            });
        }
        if matches!(side, SimpKeySide::Rewrite)
            && let Some(key) = self.simp_local_rule_key(rule, &index.table, side)
        {
            return index.admits(&key);
        }
        true
    }

    /// For an unkeyed rule whose syntactic conclusion is an equality `@Eq α lhs rhs`
    /// with a closed, rigid carrier type `α`, return that carrier's [`RigidTypeHead`].
    /// Hoists the exact check already performed inside `match_rewrite_occurrence` before
    /// cloning a trial context and allocating metavariables on every unrelated node.
    fn simp_unkeyed_carrier_head(
        &mut self,
        rule: &SimpRule<'_>,
    ) -> Result<Option<RigidTypeHead>, NatDefinitionElabError> {
        let type_ = match rule {
            SimpRule::Global(entry) => {
                let name = entry.proof.as_ref().unwrap_or(&entry.declaration);
                if entry.proof.is_none() && self.txn.env.is_defn(name) == Some(true) {
                    return Ok(None);
                }
                let Some(statement) = self.txn.env.statement(name) else {
                    return Ok(None);
                };
                statement.type_.clone()
            }
            SimpRule::Local(id) => {
                let Some(local) = self.txn.lctx.find(id) else {
                    return Ok(None);
                };
                let type_ = if local.type_.has_expr_mvar() {
                    self.txn.mvars.instantiate(&local.type_)
                } else {
                    local.type_.clone()
                };
                if type_.has_expr_mvar() {
                    return Ok(None);
                }
                type_
            }
            SimpRule::Explicit(RewriteRule {
                preelaborated: Some(pre),
                ..
            }) if self.preelaborated_simp_rule_valid(pre) => pre.term.type_.clone(),
            _ => return Ok(None),
        };
        let mut body = &type_;
        while let ExprNode::ForallE { body: inner, .. } | ExprNode::MData { expr: inner, .. } =
            body.node()
        {
            body = inner;
        }
        let Some((_, alpha, _, _)) = equality_target(body) else {
            return Ok(None);
        };
        if alpha.has_loose_bvars() || alpha.has_expr_mvar() {
            return Ok(None);
        }
        self.rigid_rewrite_type_head(&alpha)
    }

    fn simp_rule_flexible_arity(
        &self,
        rule: &SimpRule<'_>,
        table: &crate::reducibility::ReducibilityTable,
    ) -> usize {
        if let Some(entry) = simp_rule_entry(rule) {
            let name = entry.proof.as_ref().unwrap_or(&entry.declaration);
            return self.txn.env.statement(name).map_or(0, |statement| {
                simp_flexible_pattern_arity(&self.txn.env, table, &statement.type_, entry.reverse)
            });
        }
        if let SimpRule::Explicit(RewriteRule {
            preelaborated: Some(pre),
            reverse,
            ..
        }) = rule
            && self.preelaborated_simp_rule_valid(pre)
        {
            return simp_flexible_pattern_arity(&self.txn.env, table, &pre.term.type_, *reverse);
        }
        let (local, reverse) = match rule {
            SimpRule::Local(id) => match self.txn.lctx.find(id) {
                Some(local) => (local, false),
                None => return 0,
            },
            SimpRule::Explicit(RewriteRule {
                global: None,
                syntax: Syntax::Ident { val, .. },
                reverse,
                ..
            }) => {
                if self
                    .induction_specializations
                    .iter()
                    .any(|(raw, _)| raw == val)
                {
                    return 0;
                }
                match self.txn.lctx.find_by_user_name(val) {
                    Some(local) => (local, *reverse),
                    None => return 0,
                }
            }
            _ => return 0,
        };
        let type_ = if local.type_.has_expr_mvar() {
            self.txn.mvars.instantiate(&local.type_)
        } else {
            local.type_.clone()
        };
        if type_.has_expr_mvar() {
            return 0;
        }
        simp_flexible_pattern_arity(&self.txn.env, table, &type_, reverse)
    }

    fn simp_local_rule_key(
        &self,
        rule: &SimpRule<'_>,
        table: &crate::reducibility::ReducibilityTable,
        side: SimpKeySide,
    ) -> Option<SimpKey> {
        if let SimpRule::Explicit(RewriteRule {
            preelaborated: Some(pre),
            ..
        }) = rule
            && self.preelaborated_simp_rule_valid(pre)
        {
            return pre.keys[side as usize].clone();
        }
        let (local, reverse) = match rule {
            SimpRule::Local(id) => (self.txn.lctx.find(id)?, false),
            SimpRule::Explicit(RewriteRule {
                global: None,
                syntax: Syntax::Ident { val, .. },
                reverse,
                ..
            }) => {
                if self
                    .induction_specializations
                    .iter()
                    .any(|(raw, _)| raw == val)
                {
                    return None;
                }
                (self.txn.lctx.find_by_user_name(val)?, *reverse)
            }
            _ => return None,
        };
        let type_ = if local.type_.has_expr_mvar() {
            self.txn.mvars.instantiate(&local.type_)
        } else {
            local.type_.clone()
        };
        if type_.has_expr_mvar() {
            return None;
        }
        // Mirror `mkSimpTheoremFromExpr` (`SimpTheorems.lean:502`,
        // `noIndexAtArgs := true`) for unquantified local hypotheses (`h : lhs = rhs`):
        // wildcard argument keys let ground hypotheses match through projections and
        // reducible arguments (Lean 4 issue #2670). Universally quantified local lemmas
        // (e.g. `bind_assoc`, `pure_bind`, `autoParam` fields in `LawfulMonad.mk'`)
        // retain their argument keys so they do not misfire on every unrelated node.
        let mut inner = &type_;
        loop {
            match inner.node() {
                ExprNode::MData { expr, .. } => inner = expr,
                ExprNode::App { f, .. } => {
                    let mut head = f;
                    let mut args = Vec::new();
                    while let ExprNode::App { f: hf, a } = head.node() {
                        args.push(a);
                        head = hf;
                    }
                    if args.len() == 1
                        && matches!(
                            head.node(),
                            ExprNode::Const { name, .. }
                                if *name == Name::from_components(["autoParam"])
                                    || *name == Name::from_components(["optParam"])
                        )
                    {
                        inner = args[0];
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        let mut key =
            simp_type_keys(&self.txn.env, table, &type_, reverse, true)[side as usize].clone();
        if !matches!(inner.node(), ExprNode::ForallE { .. })
            && let Some(key) = &mut key
        {
            key.leave_arguments_open();
        }
        key
    }

    /// If `rule` is an unquantified local or explicit equality/iff/negation/fact
    /// whose rewrite LHS is a bare non-let, non-proof `FVarId` (e.g. `h : a = -1`),
    /// return that `FVarId` so `PostRuleIndex::by_fvar` avoids trying `rule` on
    /// every unrelated subterm in `post_index.unkeyed`.
    fn simp_local_fvar_lhs(&self, rule: &SimpRule<'_>) -> Option<FVarId> {
        let (type_, reverse, allow_bare_prop) = match rule {
            SimpRule::Local(id) => {
                let local = self.txn.lctx.find(id)?;
                (local.type_.clone(), false, true)
            }
            SimpRule::Explicit(RewriteRule {
                preelaborated: Some(pre),
                reverse,
                ..
            }) if self.preelaborated_simp_rule_valid(pre) => {
                (pre.term.type_.clone(), *reverse, false)
            }
            SimpRule::Explicit(RewriteRule {
                global: None,
                syntax: Syntax::Ident { val, .. },
                reverse,
                ..
            }) => {
                if self
                    .induction_specializations
                    .iter()
                    .any(|(raw, _)| raw == val)
                {
                    return None;
                }
                let local = self.txn.lctx.find_by_user_name(val)?;
                (local.type_.clone(), *reverse, false)
            }
            _ => return None,
        };
        let type_ = if type_.has_expr_mvar() {
            self.txn.mvars.instantiate(&type_)
        } else {
            type_
        };
        if type_.has_expr_mvar() {
            return None;
        }
        // Only unquantified rules: peel MData and autoParam/optParam, never ForallE.
        let named = |text: &[&str]| Name::from_components(text.iter().copied());
        let mut inner = &type_;
        loop {
            match inner.node() {
                ExprNode::MData { expr, .. } => inner = expr,
                ExprNode::App { .. } => {
                    let (head, args) = simp_key_spine(inner);
                    if args.len() == 2
                        && matches!(head.node(), ExprNode::Const { name, .. }
                            if *name == named(&["autoParam"]) || *name == named(&["optParam"]))
                    {
                        inner = args[0];
                        continue;
                    }
                    break;
                }
                _ => break,
            }
        }
        let (head, args) = simp_key_spine(inner);
        let pattern = match head.node() {
            ExprNode::Const { name, .. } if *name == named(&["Eq"]) && args.len() == 3 => {
                if reverse { args[2] } else { args[1] }
            }
            ExprNode::Const { name, .. } if *name == named(&["Iff"]) && args.len() == 2 => {
                if reverse {
                    args[1]
                } else {
                    args[0]
                }
            }
            ExprNode::Const { name, .. }
                if !reverse && *name == named(&["Not"]) && args.len() == 1 =>
            {
                if let Some(lhs) = simp_bool_negated_eq_lhs(&self.txn.env, args[0]) {
                    lhs
                } else {
                    args[0]
                }
            }
            ExprNode::FVar { .. } if allow_bare_prop && !reverse && args.is_empty() => inner,
            _ => return None,
        };
        let pattern = strip_outer_mdata(pattern);
        if let ExprNode::FVar { id } = pattern.node()
            && let Some(decl) = self.txn.lctx.find(id)
            && decl.value.is_none()
            && simp_type_is_definitely_non_prop(&self.txn.env, &decl.type_)
        {
            Some(id.clone())
        } else {
            None
        }
    }

    /// Read a registered rule's memoized key in the environment `environment`
    /// identifies, computing it on first use. Borrowed, not cloned: admission
    /// reads one key per registered rule at every step.
    fn with_simp_key<R>(
        &self,
        entry: &scope::simp::SimpEntry,
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
        side: SimpKeySide,
        read: impl FnOnce(Option<&SimpKey>) -> R,
    ) -> R {
        let cache = Arc::clone(&self.simp_key_cache.0);
        let mut memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
        let keys = memo.rule_keys(environment, table, entry);
        read(keys[side as usize].as_ref())
    }

    /// The key `rule` rewrites at. The pin's simp retrieves a rule at a node only when
    /// the node's own key matches, so the occurrence search tries no other node: before
    /// this, every admitted rule inferred the type of, and unified against, every
    /// subterm of the target. `None` (every node) for term and local rules, unfolded
    /// definitions and every shape not keyed here.
    pub(super) fn simp_rule_node_key(
        &mut self,
        rule: &SimpRule<'_>,
    ) -> Result<Option<SimpKey>, NatDefinitionElabError> {
        if let Some(entry) = simp_rule_entry(rule) {
            self.tick()?;
            let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?;
            let environment = simp_key_environment(&self.txn.env);
            return Ok(self.with_simp_key(
                &entry,
                &environment,
                &table,
                SimpKeySide::Rewrite,
                |key| key.cloned(),
            ));
        }
        if let SimpRule::Explicit(RewriteRule {
            preelaborated: Some(pre),
            ..
        }) = rule
            && self.preelaborated_simp_rule_valid(pre)
        {
            return Ok(pre.keys[SimpKeySide::Rewrite as usize].clone());
        }
        if matches!(
            rule,
            SimpRule::Local(_)
                | SimpRule::Explicit(RewriteRule {
                    global: None,
                    syntax: Syntax::Ident { .. },
                    ..
                })
        ) {
            self.tick()?;
            let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?;
            return Ok(self.simp_local_rule_key(rule, &table, SimpKeySide::Rewrite));
        }
        Ok(None)
    }

    /// Whether a rule keyed `key` may match at `node` itself. A node whose head the pin's
    /// key path may reduce (a reducible or non-constant head, a projection, a binder) is
    /// not filtered, so this skips only nodes the pin's retrieval cannot return the rule
    /// for.
    pub(super) fn simp_node_admits(
        &mut self,
        key: &SimpKey,
        node: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        self.simp_node_admits_with_table(key, node, &table)
    }

    /// Zero-allocation node admission against a pre-fetched reducibility table,
    /// mathematically identical to `simp_root_index(node)?.is_none_or(|idx| idx.admits(key))`.
    pub(in crate::source::tactics::rewrite) fn simp_node_admits_with_table(
        &mut self,
        key: &SimpKey,
        node: &Expr,
        table: &crate::reducibility::ReducibilityTable,
    ) -> Result<bool, NatDefinitionElabError> {
        let env = &self.txn.env;
        let (head, args) = simp_key_spine(node);
        if let ExprNode::FVar { id } = head.node()
            && let Some(value) = self.txn.lctx.find(id).and_then(|local| local.value.clone())
        {
            self.tick()?;
            let unfolded = args.iter().fold(value, |function, argument| {
                Expr::app(function, (*argument).clone())
            });
            let unfolded = self.head_beta(unfolded)?;
            return self.simp_node_admits_with_table(key, &unfolded, table);
        }
        let rigid = match head.node() {
            ExprNode::Lit { .. } | ExprNode::Sort { .. } => args.is_empty(),
            ExprNode::FVar { id } => self
                .txn
                .lctx
                .find(id)
                .is_some_and(|local| local.value.is_none()),
            _ => false,
        };
        if rigid {
            return Ok(false);
        }
        match head.node() {
            ExprNode::ForallE {
                binder_type, body, ..
            } if args.is_empty() => {
                if key.head != simp_arrow_key() || key.arity > 2 {
                    return Ok(false);
                }
                let domain_ok = key.args.first().is_none_or(|rule| {
                    rule.admits(&simp_target_arg_key(
                        env,
                        table,
                        &self.txn.lctx,
                        binder_type,
                        0,
                    ))
                });
                let body_ok = domain_ok
                    && key.args.get(1).is_none_or(|rule| {
                        rule.admits(&simp_target_arg_key(env, table, &self.txn.lctx, body, 0))
                    });
                return Ok(body_ok);
            }
            ExprNode::Lam { .. } if args.is_empty() => {
                return Ok(key.head == simp_other_key() && key.arity == 0);
            }
            ExprNode::LetE { .. } if args.is_empty() => {
                return Ok((key.head == simp_arrow_key() && key.arity <= 2)
                    || (key.head == simp_other_key() && key.arity == 0));
            }
            ExprNode::MVar { id } if !self.txn.mvars.is_assigned(id) => {
                return Ok(key.head == simp_other_key() && key.arity == 0);
            }
            _ => {}
        }
        if let ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } = head.node()
            && let Ok(idx) = usize::try_from(*idx)
            && let Some(projection) = self.simp_projection_function(struct_name, idx)
            && let Some(ConstantInfo::Induct(structure)) = env.find(struct_name)
        {
            let params = structure.num_params as usize;
            let prefix = params + 1;
            if projection != key.head || prefix + args.len() < key.arity {
                return Ok(false);
            }
            if let Some(receiver_rule) = key.args.get(params)
                && !receiver_rule.admits(&simp_target_arg_key(env, table, &self.txn.lctx, expr, 0))
            {
                return Ok(false);
            }
            return Ok(key
                .args
                .iter()
                .skip(prefix)
                .zip(args.iter())
                .all(|(rule, arg)| {
                    rule.admits(&simp_target_arg_key(env, table, &self.txn.lctx, arg, 0))
                }));
        }
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(true);
        };
        let reduced;
        let (name, args) = if simp_key_unfolds(env, table, name) {
            let Some(unfolded) = simp_key_unfold_reducible(env, table, node) else {
                return Ok(true);
            };
            reduced = unfolded;
            let (head, args) = simp_key_spine(&reduced);
            match head.node() {
                ExprNode::Const { name, .. } if simp_key_unfolds(env, table, name) => (name, args),
                _ => {
                    self.tick()?;
                    return self.simp_node_admits_with_table(key, &reduced, table);
                }
            }
        } else {
            (name, args)
        };
        if name != &key.head || args.len() < key.arity {
            return Ok(false);
        }
        Ok(key.args.iter().zip(args.iter()).all(|(rule, arg)| {
            rule.admits(&simp_target_arg_key(env, table, &self.txn.lctx, arg, 0))
        }))
    }

    /// Whether `rule` is a registered definition that occurs nowhere in the target `index`
    /// was built from. The pin's simp unfolds a definition at the nodes it heads; here each
    /// one walked and rebuilt the whole target, once per registered definition per step.
    /// The goal loop's own normalization step (`simp_normalize`) now does the beta and zeta
    /// reduction that walk used to supply.
    fn simp_definition_absent(&self, rule: &SimpRule<'_>, index: Option<&SimpTargetIndex>) -> bool {
        let (Some(index), SimpRule::Global(entry)) = (index, rule) else {
            return false;
        };
        entry.proof.is_none()
            && !entry.reverse
            && matches!(
                self.txn.env.find(&entry.declaration),
                Some(ConstantInfo::Defn(_))
            )
            && !index.contains_definition(&entry.declaration)
    }

    /// Whether `rule` cannot unfold anything in `index` during `simp_premise_target`
    /// (which only performs definition unfolding, never theorem rewriting).
    fn simp_premise_unfold_absent(
        &self,
        rule: &SimpRule<'_>,
        index: Option<&SimpTargetIndex>,
    ) -> bool {
        if self.simp_definition_absent(rule, index) {
            return true;
        }
        let (Some(index), SimpRule::Explicit(explicit)) = (index, rule) else {
            return false;
        };
        if explicit.reverse {
            return false;
        }
        let Some(declaration) = explicit.global.as_ref() else {
            return false;
        };
        if matches!(explicit.syntax, Syntax::Ident { val, .. } if self.txn.lctx.find_by_user_name(val).is_some())
        {
            return false;
        }
        !index.contains_head(declaration)
    }

    /// Every application a candidate rule's key may need to find in `target`: the
    /// target's own, closed over the values of definitions the key path may unfold at
    /// reducible or instance transparency, plus each primitive projection's function
    /// with any arguments. A superset of what a reducible key lookup reaches, so the
    /// filter only skips rules that cannot match. A numeral is a literal key, as in the
    /// pin's `DiscrTree`, so it never supplies a `Nat.succ` root: when it did, a match
    /// that unifies offsets let `Nat.succ_eq_add_one` rewrite `3` to `2 + 1`, then `2`
    /// to `1 + 1`, at every step. `None` (no filtering) past its work bound.
    fn simp_target_index(
        &mut self,
        target: &Expr,
    ) -> Result<Option<SimpTargetIndex>, NatDefinitionElabError> {
        self.simp_target_index_core(target, false)
    }

    /// Target index restricted to subterms reachable by post-order `simp`
    /// (skipping fixed, instance, and proof arguments and binder domains that
    /// theorem matching and binder simplification never visit), while tracking
    /// all reachable constant names for `simp_definition_absent`.
    fn simp_visited_target_index(
        &mut self,
        target: &Expr,
    ) -> Result<Option<SimpTargetIndex>, NatDefinitionElabError> {
        self.simp_target_index_core(target, true)
    }

    fn simp_target_index_core(
        &mut self,
        target: &Expr,
        only_visited: bool,
    ) -> Result<Option<SimpTargetIndex>, NatDefinitionElabError> {
        const MAX_KEY_NODES: usize = 1 << 16;
        self.tick()?;
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let has_forall_prop_congr_dom = only_visited && self.has_canonical_forall_prop_congr_dom();
        let has_exists_prop_congr_dom = only_visited && self.has_canonical_exists_prop_congr_dom();
        let env = &self.txn.env;
        let mut closed_applications: FastMap<Name, Vec<Vec<SimpArgKey>>> = FastMap::default();
        let mut binder_applications: FastMap<Name, Vec<Vec<SimpArgKey>>> = FastMap::default();
        let mut has_binder = false;
        let mut unfolded = FastSet::default();
        let mut visited = FastSet::default();
        // Only whole applications are entries: a spine's function prefixes would
        // admit every rule on its head while comparing no argument.
        // Track whether we have entered a `LetE` body (or unfolded a definition
        // body): outside `LetE` bodies, every `BVar` is a rigid `Lam`/`ForallE`
        // parameter (`SimpArgKey::Other`), preventing quantified goals like
        // `∃ b c, x = b ∧ y = c ∧ ...` from wildcard-matching hundreds of
        // unrelated `Eq` simp lemmas. Also track `in_binder` to partition closed
        // top-level candidates from binder-internal candidates in one pass.
        let mut pending = vec![(target.clone(), false, false)];
        while let Some((term, in_let_body, in_binder)) = pending.pop() {
            if !visited.insert((term.allocation_identity(), in_let_body, in_binder)) {
                continue;
            }
            if visited.len() > MAX_KEY_NODES {
                return Ok(None);
            }
            let bvar_rigid = !in_let_body;
            let has_loose = term.has_loose_bvars();
            let record_closed = !has_loose || in_let_body;
            let record_binder = in_binder || has_loose;
            let mut record = |name: Name, keys: Vec<SimpArgKey>| {
                if record_closed && record_binder {
                    closed_applications
                        .entry(name.clone())
                        .or_default()
                        .push(keys.clone());
                    binder_applications.entry(name).or_default().push(keys);
                } else if record_closed {
                    closed_applications.entry(name).or_default().push(keys);
                } else if record_binder {
                    binder_applications.entry(name).or_default().push(keys);
                }
            };
            let (head, args) = simp_key_spine(&term);
            let mut reducible_unfolded_conservatively = false;
            match head.node() {
                ExprNode::Const { name, .. } => {
                    let keys = args
                        .iter()
                        .map(|arg| {
                            simp_target_arg_key_with_bvar(
                                env,
                                &table,
                                &self.txn.lctx,
                                arg,
                                0,
                                bvar_rigid,
                            )
                        })
                        .collect();
                    record(name.clone(), keys);
                    if simp_key_unfolds(env, &table, name) {
                        if let Some(reduced) = simp_key_unfold_reducible(env, &table, &term) {
                            pending.push((reduced, in_let_body, in_binder));
                        } else {
                            reducible_unfolded_conservatively = true;
                            if unfolded.insert(name.clone())
                                && let Some(ConstantInfo::Defn(definition)) = env.find(name)
                            {
                                pending.push((definition.value.clone(), true, in_binder));
                            }
                        }
                    }
                }
                ExprNode::Proj {
                    struct_name,
                    idx,
                    expr,
                } => {
                    if let Ok(idx) = usize::try_from(*idx)
                        && let Some(projection) = self.simp_projection_function(struct_name, idx)
                        && let Some(ConstantInfo::Induct(structure)) = env.find(struct_name)
                    {
                        let mut keys = vec![SimpArgKey::Any; structure.num_params as usize];
                        keys.push(simp_target_arg_key_with_bvar(
                            env,
                            &table,
                            &self.txn.lctx,
                            expr,
                            0,
                            bvar_rigid,
                        ));
                        keys.extend(args.iter().map(|arg| {
                            simp_target_arg_key_with_bvar(
                                env,
                                &table,
                                &self.txn.lctx,
                                arg,
                                0,
                                bvar_rigid,
                            )
                        }));
                        record(projection, keys);
                    }
                }
                ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    let keys = if args.is_empty() {
                        vec![
                            simp_target_arg_key_with_bvar(
                                env,
                                &table,
                                &self.txn.lctx,
                                binder_type,
                                0,
                                bvar_rigid,
                            ),
                            simp_target_arg_key_with_bvar(
                                env,
                                &table,
                                &self.txn.lctx,
                                body,
                                0,
                                bvar_rigid,
                            ),
                        ]
                    } else {
                        vec![SimpArgKey::Any, SimpArgKey::Any]
                    };
                    record(simp_arrow_key(), keys);
                }
                ExprNode::Lam { .. } => {
                    record(simp_other_key(), Vec::new());
                }
                // A `let` is keyed as both: the pin keys what its zeta reduction leaves.
                ExprNode::LetE { .. } => {
                    record(simp_arrow_key(), vec![SimpArgKey::Any, SimpArgKey::Any]);
                    record(simp_other_key(), Vec::new());
                }
                ExprNode::MVar { .. } => {
                    record(simp_other_key(), Vec::new());
                }
                _ => {}
            }
            if only_visited {
                if !args.is_empty() {
                    if !reducible_unfolded_conservatively
                        && let Some(visit) = self.simp_application_argument_kinds(head, &args)
                    {
                        for (arg, vis) in args.into_iter().zip(visit) {
                            if vis {
                                pending.push((arg.clone(), in_let_body, in_binder));
                            }
                        }
                    } else {
                        pending.extend(
                            args.into_iter()
                                .map(|arg| (arg.clone(), in_let_body, in_binder)),
                        );
                    }
                    if has_exists_prop_congr_dom
                        && let Some((exists_domain, _)) =
                            binders::quantifiers::exists_prop_app(&term)
                    {
                        has_binder = true;
                        pending.push((exists_domain.clone(), in_let_body, true));
                    }
                    if !matches!(head.node(), ExprNode::Const { .. } | ExprNode::FVar { .. }) {
                        pending.push((head.clone(), in_let_body, in_binder));
                    }
                } else {
                    match term.node() {
                        ExprNode::Lam { body, .. } => {
                            has_binder = true;
                            pending.push((body.clone(), in_let_body, true));
                        }
                        ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            has_binder = true;
                            pending.push((body.clone(), in_let_body, true));
                            if !body.has_loose_bvar(0)
                                || (has_forall_prop_congr_dom
                                    && simp_domain_may_be_prop(env, binder_type))
                            {
                                pending.push((binder_type.clone(), in_let_body, true));
                            }
                        }
                        ExprNode::LetE {
                            non_dep,
                            type_,
                            value,
                            body,
                            ..
                        } => {
                            if !(*non_dep && self.simp_arith_is_proof_type(type_, &[])) {
                                pending.push((value.clone(), in_let_body, in_binder));
                            }
                            if *non_dep {
                                has_binder = true;
                                pending.push((body.clone(), true, true));
                            } else {
                                pending.push((body.clone(), true, in_binder));
                            }
                        }
                        _ => {
                            pending.extend(
                                self.simp_visited_children(&term)
                                    .into_iter()
                                    .map(|child| (child.clone(), in_let_body, in_binder)),
                            );
                        }
                    }
                }
            } else {
                pending.extend(
                    args.into_iter()
                        .map(|arg| (arg.clone(), in_let_body, in_binder)),
                );
                if !matches!(head.node(), ExprNode::Const { .. }) {
                    match head.node() {
                        ExprNode::Lam {
                            binder_type, body, ..
                        } => {
                            has_binder = true;
                            pending.push((binder_type.clone(), in_let_body, in_binder));
                            pending.push((body.clone(), in_let_body, true));
                        }
                        ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            has_binder = true;
                            pending.push((binder_type.clone(), in_let_body, true));
                            pending.push((body.clone(), in_let_body, true));
                        }
                        ExprNode::LetE {
                            non_dep,
                            type_,
                            value,
                            body,
                            ..
                        } => {
                            pending.push((type_.clone(), in_let_body, in_binder));
                            pending.push((value.clone(), in_let_body, in_binder));
                            if *non_dep {
                                has_binder = true;
                                pending.push((body.clone(), true, true));
                            } else {
                                pending.push((body.clone(), true, in_binder));
                            }
                        }
                        _ => {
                            pending.extend(
                                children(head)
                                    .into_iter()
                                    .flatten()
                                    .map(|child| (child.clone(), in_let_body, in_binder)),
                            );
                        }
                    }
                }
            }
        }
        let all_consts = if only_visited {
            let mut consts = FastSet::default();
            let mut seen = FastSet::default();
            let mut unfolded_consts = FastSet::default();
            let mut scan = vec![target.clone()];
            while let Some(term) = scan.pop() {
                if !seen.insert(term.allocation_identity()) {
                    continue;
                }
                if seen.len() > MAX_KEY_NODES {
                    return Ok(None);
                }
                match term.node() {
                    ExprNode::Const { name, .. } => {
                        consts.insert(name.clone());
                        if simp_key_unfolds(env, &table, name)
                            && unfolded_consts.insert(name.clone())
                            && let Some(ConstantInfo::Defn(definition)) = env.find(name)
                        {
                            scan.push(definition.value.clone());
                        }
                    }
                    ExprNode::App { .. } => {
                        let (app_head, app_args) = simp_key_spine(&term);
                        if let Some(proof_args) =
                            self.simp_application_proof_args(app_head, app_args.len())
                        {
                            scan.push(app_head.clone());
                            for (arg, is_proof) in app_args.into_iter().zip(proof_args) {
                                if !is_proof {
                                    scan.push(arg.clone());
                                }
                            }
                        } else {
                            scan.extend(children(&term).into_iter().flatten().cloned());
                        }
                    }
                    ExprNode::LetE {
                        non_dep: true,
                        type_,
                        body,
                        ..
                    } if self.simp_arith_is_proof_type(type_, &[]) => {
                        scan.push(type_.clone());
                        scan.push(body.clone());
                    }
                    _ => {
                        scan.extend(children(&term).into_iter().flatten().cloned());
                    }
                }
            }
            Some(consts)
        } else {
            None
        };
        Ok(Some(SimpTargetIndex {
            closed_applications,
            binder_applications,
            has_binder,
            all_consts,
            environment: simp_key_environment(env),
            table,
        }))
    }

    /// Exact index of closed nodes visited at post-order positions `1..=limit`
    /// under `matching.rs`'s inside-out traversal. Used by `simp_first_rewrite`
    /// once a candidate at `SimpReach::Node(pos)` is chosen so remaining rules
    /// whose keys only exist at positions `>= pos` are skipped in O(1) before
    /// cloning a trial context or opening their telescope.
    pub(super) fn simp_post_order_prefix_index(
        &mut self,
        target: &Expr,
        limit: usize,
    ) -> Result<Option<SimpTargetIndex>, NatDefinitionElabError> {
        const MAX_KEY_NODES: usize = 1 << 16;
        self.tick()?;
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let mut applications: FastMap<Name, Vec<Vec<SimpArgKey>>> = FastMap::default();
        let mut pending = vec![(target, false, false)];
        let mut visited = FastSet::default();
        let mut position = 0usize;
        while let Some((term, exit, prefix_only)) = pending.pop() {
            if exit {
                position += 1;
                if position > limit {
                    break;
                }
                if !term.has_loose_bvars()
                    && !self.simp_root_index_into(term, &table, &mut applications)?
                {
                    return Ok(None);
                }
                continue;
            }
            if !visited.insert((term.allocation_identity(), prefix_only)) {
                continue;
            }
            if visited.len() > MAX_KEY_NODES {
                return Ok(None);
            }
            pending.push((term, true, prefix_only));
            if !prefix_only {
                if matches!(term.node(), ExprNode::App { .. }) {
                    let mut head = term;
                    let mut spine = Vec::new();
                    while let ExprNode::App { f, a } = head.node() {
                        spine.push((head, a));
                        head = f;
                    }
                    let forward_args: Vec<&Expr> = spine.iter().rev().map(|(_, a)| *a).collect();
                    let visit = self
                        .simp_application_argument_kinds(head, &forward_args)
                        .unwrap_or_else(|| vec![true; spine.len()]);
                    for (index, (prefix, argument)) in spine.iter().enumerate() {
                        if index != 0 {
                            pending.push((prefix, false, true));
                        }
                        if visit[spine.len() - 1 - index] {
                            pending.push((argument, false, false));
                        }
                    }
                    pending.push((head, false, false));
                } else {
                    pending.extend(
                        self.simp_visited_children(term)
                            .into_iter()
                            .rev()
                            .map(|child| (child, false, false)),
                    );
                }
            }
        }
        Ok(Some(SimpTargetIndex {
            closed_applications: applications,
            binder_applications: FastMap::default(),
            has_binder: false,
            all_consts: None,
            environment: simp_key_environment(&self.txn.env),
            table,
        }))
    }

    fn simp_root_index_into(
        &mut self,
        node: &Expr,
        table: &crate::reducibility::ReducibilityTable,
        applications: &mut FastMap<Name, Vec<Vec<SimpArgKey>>>,
    ) -> Result<bool, NatDefinitionElabError> {
        let env = &self.txn.env;
        let (head, args) = simp_key_spine(node);
        if let ExprNode::FVar { id } = head.node()
            && let Some(value) = self.txn.lctx.find(id).and_then(|local| local.value.clone())
        {
            self.tick()?;
            let unfolded = args.iter().fold(value, |function, argument| {
                Expr::app(function, (*argument).clone())
            });
            let unfolded = self.head_beta(unfolded)?;
            return self.simp_root_index_into(&unfolded, table, applications);
        }
        let rigid = match head.node() {
            ExprNode::Lit { .. } | ExprNode::Sort { .. } => args.is_empty(),
            ExprNode::FVar { id } => self
                .txn
                .lctx
                .find(id)
                .is_some_and(|local| local.value.is_none()),
            _ => false,
        };
        if rigid {
            return Ok(true);
        }
        match head.node() {
            ExprNode::ForallE {
                binder_type, body, ..
            } if args.is_empty() => {
                applications.entry(simp_arrow_key()).or_default().push(vec![
                    simp_target_arg_key(env, table, &self.txn.lctx, binder_type, 0),
                    simp_target_arg_key(env, table, &self.txn.lctx, body, 0),
                ]);
                return Ok(true);
            }
            ExprNode::Lam { .. } if args.is_empty() => {
                applications
                    .entry(simp_other_key())
                    .or_default()
                    .push(Vec::new());
                return Ok(true);
            }
            ExprNode::LetE { .. } if args.is_empty() => {
                applications
                    .entry(simp_arrow_key())
                    .or_default()
                    .push(vec![SimpArgKey::Any, SimpArgKey::Any]);
                applications
                    .entry(simp_other_key())
                    .or_default()
                    .push(Vec::new());
                return Ok(true);
            }
            ExprNode::MVar { id } if !self.txn.mvars.is_assigned(id) => {
                applications
                    .entry(simp_other_key())
                    .or_default()
                    .push(Vec::new());
                return Ok(true);
            }
            _ => {}
        }
        if let ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } = head.node()
            && let Ok(idx) = usize::try_from(*idx)
            && let Some(projection) = self.simp_projection_function(struct_name, idx)
            && let Some(ConstantInfo::Induct(structure)) = env.find(struct_name)
        {
            let mut keys = vec![SimpArgKey::Any; structure.num_params as usize];
            keys.push(simp_target_arg_key(env, table, &self.txn.lctx, expr, 0));
            keys.extend(
                args.iter()
                    .map(|arg| simp_target_arg_key(env, table, &self.txn.lctx, arg, 0)),
            );
            applications.entry(projection).or_default().push(keys);
            return Ok(true);
        }
        if let ExprNode::Const { name, .. } = head.node() {
            let keys = args
                .iter()
                .map(|arg| simp_target_arg_key(env, table, &self.txn.lctx, arg, 0))
                .collect();
            applications.entry(name.clone()).or_default().push(keys);
            if simp_key_unfolds(env, table, name) {
                let Some(unfolded) = simp_key_unfold_reducible(env, table, node) else {
                    return Ok(false);
                };
                let (uhead, uargs) = simp_key_spine(&unfolded);
                match uhead.node() {
                    ExprNode::Const { name: uname, .. } if uname == name => {}
                    ExprNode::Const { name: uname, .. } if simp_key_unfolds(env, table, uname) => {
                        let ukeys = uargs
                            .iter()
                            .map(|arg| simp_target_arg_key(env, table, &self.txn.lctx, arg, 0))
                            .collect();
                        applications.entry(uname.clone()).or_default().push(ukeys);
                    }
                    _ => {
                        self.tick()?;
                        return self.simp_root_index_into(&unfolded, table, applications);
                    }
                }
            }
            return Ok(true);
        }
        Ok(false)
    }

    /// The index of `node`'s own application, for a rule that must match at `node` itself
    /// (dsimp rewrites one node at a time). `None` (no filtering) where the pin's key path
    /// may reduce the node: a let-bound local, a projection or a beta redex at the head.
    pub(super) fn simp_root_index(
        &mut self,
        node: &Expr,
    ) -> Result<Option<SimpTargetIndex>, NatDefinitionElabError> {
        self.tick()?;
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let mut applications = FastMap::default();
        if self.simp_root_index_into(node, &table, &mut applications)? {
            Ok(Some(SimpTargetIndex {
                closed_applications: applications,
                binder_applications: FastMap::default(),
                has_binder: false,
                all_consts: None,
                environment: simp_key_environment(&self.txn.env),
                table,
            }))
        } else {
            Ok(None)
        }
    }

    /// The projection function behind a primitive projection: the structure's
    /// constructor field name at `idx`, after its parameters.
    fn simp_projection_function(&self, structure: &Name, idx: usize) -> Option<Name> {
        simp_projection_function_in(&self.txn.env, structure, idx)
    }

    fn selected_simp_term(&mut self, rule: &SimpRule<'_>) -> Result<Typed, NatDefinitionElabError> {
        match rule {
            SimpRule::Explicit(rule) => {
                // `elabSimpArgs` -> `SimpTheorems.addConst`: a bare global constant enters the
                // simp set as the constant itself without running term elaboration's eager
                // `autoParam`/`optParam` synthesis (upstream `tests/elab/3257.lean`).
                if let Some(name) = &rule.global {
                    return self.constant(name);
                }
                if let Some(pre) = &rule.preelaborated
                    && self.preelaborated_simp_rule_valid(pre)
                {
                    if pre.level_params.is_empty() {
                        return Ok(pre.term.clone());
                    }
                    let mut levels = Vec::with_capacity(pre.level_params.len());
                    for _ in &pre.level_params {
                        levels.push(self.level()?);
                    }
                    return Ok(Typed {
                        value: self.instantiate_params(
                            &pre.term.value,
                            &pre.level_params,
                            &levels,
                        )?,
                        type_: self.instantiate_params(
                            &pre.term.type_,
                            &pre.level_params,
                            &levels,
                        )?,
                    });
                }
                self.simp_rule_term(rule.syntax)
            }
            SimpRule::Global(rule) => {
                self.constant(rule.proof.as_ref().unwrap_or(&rule.declaration))
            }
            SimpRule::Local(id) => {
                self.tick()?;
                let local = self
                    .txn
                    .lctx
                    .find(id)
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                Ok(Typed {
                    value: Expr::fvar(id.clone()),
                    type_: local.type_.clone(),
                })
            }
            // Arithmetic normalization, decision and the procedures have no single proof term
            // to select.
            SimpRule::Arith
            | SimpRule::SetBoundary(_)
            | SimpRule::Discharger(_)
            | SimpRule::LocalAssumption
            | SimpRule::Ac
            | SimpRule::Decide
            | SimpRule::Conditional { .. }
            | SimpRule::Simprocs(_)
            | SimpRule::AutoUnfold(_) => Err(error(TacticError::MalformedScript)),
        }
    }

    /// A bare, explicitly selected induction hypothesis can use its checked
    /// companion without changing the public hypothesis's application API.
    /// Both declarations must still be in this branch. Following only direct
    /// local aliases preserves annotations and local shadowing; ordinary term
    /// applications continue to elaborate the full conditional hypothesis.
    ///
    /// A rule is elaborated at each use here, where the pin elaborates it once while reading the
    /// arguments; that reading reported its deprecated constants (`simp_rules`), so none is
    /// reported again.
    fn simp_rule_term(&mut self, syntax: &Syntax) -> Result<Typed, NatDefinitionElabError> {
        // The pin elaborates arguments before entering `withSimpMetaConfig`.
        // This engine elaborates lazily at each use, so restore that same scope.
        let previous = self.simp_reductions.take();
        let term = self.simp_rule_term_unconfigured(syntax);
        self.simp_reductions = previous;
        term
    }

    fn simp_rule_term_unconfigured(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Typed, NatDefinitionElabError> {
        if let Some(term) = self.specialized_induction_rule(syntax)? {
            return Ok(term);
        }
        let has_by = self.syntax_contains_by_tactic(syntax)?;
        if has_by {
            if self.simp_discharge_depth >= MAX_DISCHARGER_FRAMES {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            self.txn
                .budget
                .enter_rec()
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
            self.simp_discharge_depth += 1;
        }
        let tactic_start = self.postponed_tactics.len();
        let check = std::mem::replace(&mut self.check_deprecated, false);
        let term = (|| -> Result<Typed, NatDefinitionElabError> {
            let term = self.term(syntax, None)?;
            if self.postponed_tactics.len() > tactic_start {
                self.resolve_instances(false)?;
                self.resume_postponed_eliminators(false)?;
                self.flush(false)?;
                if self.resume_postponed_tactics_from(tactic_start, false)? {
                    self.resolve_instances(false)?;
                    self.flush(false)?;
                }
                if self.resume_postponed_tactics_from(tactic_start, true)? {
                    self.resolve_instances(false)?;
                    self.flush(false)?;
                }
                return Ok(Typed {
                    value: self.instantiate(&term.value)?,
                    type_: self.instantiate(&term.type_)?,
                });
            }
            Ok(term)
        })();
        self.check_deprecated = check;
        if has_by {
            self.simp_discharge_depth -= 1;
            self.txn.budget.exit_rec();
        }
        term
    }

    fn specialized_induction_rule(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        if let Syntax::Ident { val, .. } = syntax {
            let mut selected = self.txn.lctx.find_by_user_name(val).cloned();
            let mut seen = std::collections::HashSet::new();
            while let Some(local) = selected {
                self.tick()?;
                if !seen.insert(local.id.clone()) {
                    break;
                }
                if let Some((_, specialized)) = self
                    .induction_specializations
                    .iter()
                    .rev()
                    .find(|(raw, _)| raw == &local.user_name)
                    && let Some(companion) = self.txn.lctx.find_by_user_name(specialized)
                {
                    return Ok(Some(Typed {
                        value: Expr::fvar(companion.id.clone()),
                        type_: companion.type_.clone(),
                    }));
                }
                selected = match local.value.as_ref().map(Expr::node) {
                    Some(ExprNode::FVar { id }) => self.txn.lctx.find(id).cloned(),
                    _ => None,
                };
            }
        }
        Ok(None)
    }

    fn with_simp_config<T>(
        &mut self,
        config: SimpConfig,
        run: impl FnOnce(&mut Self) -> Result<T, NatDefinitionElabError>,
    ) -> Result<T, NatDefinitionElabError> {
        let previous =
            std::mem::replace(&mut self.simp_unfold_partial_app, config.unfold_partial_app);
        let previous_reductions = self.simp_reductions.replace(config.reductions);
        let previous_single_pass =
            std::mem::replace(&mut self.simp_single_pass, config.single_pass);
        let previous_frozen = std::mem::take(&mut self.simp_single_pass_frozen);
        let previous_contextual = std::mem::replace(&mut self.simp_contextual, config.contextual);
        let previous_dsimp = std::mem::replace(&mut self.simp_dsimp, config.dsimp);
        let result = run(self);
        self.simp_unfold_partial_app = previous;
        self.simp_reductions = previous_reductions;
        self.simp_single_pass = previous_single_pass;
        self.simp_single_pass_frozen = previous_frozen;
        self.simp_contextual = previous_contextual;
        self.simp_dsimp = previous_dsimp;
        result
    }

    /// The rules a `simp`, `simpa` or `dsimp` call's slots `args` select, with its configuration.
    /// `+decide`'s decision joins them first and `+arith`'s normalization last.
    fn simp_selection<'a>(
        &mut self,
        args: &'a [Syntax],
        store: &'a SimpRuleStore,
    ) -> Result<(Vec<SimpRule<'a>>, SimpConfig), NatDefinitionElabError> {
        self.tick()?;
        // `simp`'s six slots, or the pin's `simpa` (`"simpa" "?"? "!"? simpaArgsRest`), whose
        // arguments are `simpaArgsRest`'s first four slots and whose fifth is its evidence.
        let (keyword, config, discharger, only, arguments, location, bang) = match args {
            [keyword, config, discharger, only, arguments, location] => (
                keyword,
                config,
                discharger,
                only,
                arguments,
                Some(location),
                false,
            ),
            [keyword, rest] => {
                expect_atom(keyword, "simpa!", "automatic simplifying completion")?;
                let rest = expect_node(
                    rest,
                    &parser_kind(&["Tactic", "simpaArgsRest"]),
                    5,
                    "simpa arguments",
                )?;
                (keyword, &rest[0], &rest[1], &rest[2], &rest[3], None, true)
            }
            [keyword, question, bang, rest] => {
                expect_empty_null(question, "plain simpa")?;
                let bang = match expect_null_args(bang, "optional simpa bang")? {
                    [] => false,
                    [bang] => {
                        expect_atom(bang, "!", "simpa bang")?;
                        true
                    }
                    _ => return Err(error(TacticError::MalformedScript)),
                };
                let rest = match rest {
                    Syntax::Node { kind, args, .. }
                        if kind == &parser_kind(&["Tactic", "simpaArgsRest"])
                            && args.len() == 5 =>
                    {
                        args
                    }
                    Syntax::Node { kind, args, .. }
                        if kind == &parser_kind(&["Tactic", "simpaUsingBangArgsRest"])
                            && args.len() == 6 =>
                    {
                        args
                    }
                    _ => return Err(error(TacticError::MalformedScript)),
                };
                (keyword, &rest[0], &rest[1], &rest[2], &rest[3], None, bang)
            }
            _ => return Err(error(TacticError::MalformedScript)),
        };
        let simpa =
            matches!(keyword, Syntax::Atom { val, .. } if val == "simpa" || val == "simpa!");
        let simp_all =
            matches!(keyword, Syntax::Atom { val, .. } if val == "simp_all" || val == "simp_all!");
        let dsimp =
            matches!(keyword, Syntax::Atom { val, .. } if val == "dsimp" || val == "dsimp!");
        let push_cast = matches!(keyword, Syntax::Atom { val, .. } if val == "push_cast");
        let auto_unfold = bang
            || matches!(keyword, Syntax::Atom { val, .. } if val == "simp!" || val == "simp_all!" || val == "dsimp!");
        if !matches!(keyword, Syntax::Atom { val, .. } if matches!(val.as_str(), "simp" | "simp!" | "simp_all" | "simp_all!" | "dsimp" | "dsimp!" | "simpa" | "simpa!" | "push_cast"))
        {
            return Err(error(TacticError::MalformedScript));
        }
        let mut config = self.simp_config_with_default(config, dsimp, simp_all)?;
        // `Lean/Elab/Tactic/NormCast.lean:274`: `push_cast` always clears `failIfUnchanged`.
        if push_cast {
            config.fail_if_unchanged = false;
        }
        // The pin's bang macros append their setting after the user's config; `simpa!`
        // likewise sets it on the completed context. Even `-autoUnfold` cannot undo `!`.
        config.auto_unfold |= auto_unfold;
        // `dsimp` decides nothing here: its `decide` is not wired to its reductions.
        if dsimp && config.decide {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: "default simplification configuration",
            });
        }
        let discharger = if dsimp {
            expect_empty_null(discharger, "dsimp without a discharger")?;
            None
        } else {
            self.simp_discharger(discharger)?
        };
        if !simpa {
            let location = location.ok_or_else(|| error(TacticError::MalformedScript))?;
            self.rewrite_locations(location)?;
        }
        let SimpRuleSelection {
            mut rules,
            mut erased,
            cond_ite,
            cond_dite,
        } = self.simp_rule_selection(dsimp, push_cast, only, arguments, store)?;
        if config.auto_unfold {
            // Attribute re-registration does not un-erase its origin in the pin. Retain
            // default tombstones, including the validated equation origins erased with a
            // definition. An explicit theorem argument can un-erase its own origin, but
            // selecting a definition must not bypass the auto branch's erasure fallback.
            let mut named_set = false;
            rules.retain(|rule| {
                if matches!(rule, SimpRule::SetBoundary(_)) {
                    named_set = true;
                }
                // The initial set's erasures do not erase a named extension's
                // active entries; each extension was filtered by its own journal.
                if named_set {
                    return true;
                }
                let Some(entry) = simp_rule_entry(rule) else {
                    return true;
                };
                !erased.contains(&entry.declaration)
                    || !(matches!(rule, SimpRule::Global(_))
                        || matches!(
                            self.txn.env.find(&entry.declaration),
                            Some(fln_env::constants::ConstantInfo::Defn(_))
                        ))
            });
            // `SimpTheoremsArray.isErased` checks every set before automatic
            // unfolding, independently of each set's ordinary rewrite entries.
            for rule in &rules {
                if let SimpRule::SetBoundary(tombstones) = rule {
                    for name in tombstones.iter() {
                        self.tick()?;
                        erased.insert(name.clone());
                    }
                }
            }
            rules.insert(
                0,
                SimpRule::AutoUnfold(Arc::new(self.simp_auto_unfold(erased)?)),
            );
        }
        if config.decide {
            rules.insert(0, SimpRule::Decide);
        }
        // `mkSimpContext` starts `simp only` with an empty simproc set; `simp`
        // starts with both `reduceIte` and `reduceDIte`, which explicit
        // `↓reduceIte`/`↓reduceDIte` or `-reduceIte`/`-reduceDIte` arguments edit.
        let allow_ite = cond_ite
            && self
                .txn
                .env
                .contains(&Name::from_components(["ite_cond_eq_true"]));
        let allow_dite = cond_dite
            && self
                .txn
                .env
                .contains(&Name::from_components(["dite_cond_eq_true"]));
        if !dsimp
            && (allow_ite || allow_dite)
            && self
                .txn
                .options
                .get_bool(&Name::from_components(["simprocs"]), true)
        {
            rules.insert(
                0,
                SimpRule::Conditional {
                    depth: 0,
                    ite: allow_ite,
                    dite: allow_dite,
                },
            );
        }
        // `arith` is honoured as the pin's `updateArith` does: off while the environment lacks
        // `Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq`.
        if config.arith
            && self.txn.env.contains(&Name::from_components([
                "Nat",
                "Internal",
                "Linear",
                "ExprCnstr",
                "eq_of_toNormPoly_eq",
            ]))
        {
            rules.push(SimpRule::Arith);
        }
        if let Some(discharger) = discharger {
            rules.push(SimpRule::Discharger(discharger));
        }
        Ok((rules, config))
    }

    /// `mkDischargeWrapper` reads the tactic sequence in the fourth slot of
    /// `Tactic.discharger`; both admitted spellings have exactly that shape.
    fn simp_discharger<'a>(
        &mut self,
        syntax: &'a Syntax,
    ) -> Result<Option<&'a Syntax>, NatDefinitionElabError> {
        let [discharger] = expect_null_args(syntax, "optional simp discharger")? else {
            expect_empty_null(syntax, "optional simp discharger")?;
            return Ok(None);
        };
        let [open, spelling, assign, body, close] = expect_node(
            discharger,
            &parser_kind(&["Tactic", "discharger"]),
            5,
            "simp discharger",
        )?
        else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(open, "(", "simp discharger opening")?;
        expect_atom(assign, ":=", "simp discharger assignment")?;
        expect_atom(close, ")", "simp discharger closing")?;
        let [token] = expect_node(
            spelling,
            &Name::from_components(["patternIgnore"]),
            1,
            "simp discharger keyword",
        )?
        else {
            return Err(error(TacticError::MalformedScript));
        };
        let word = if token.kind() == Some(&Name::from_components(["token", "discharger"])) {
            "discharger"
        } else {
            "disch"
        };
        let [keyword] = expect_node(
            token,
            &Name::from_components(["token", word]),
            1,
            "simp discharger keyword",
        )?
        else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, word, "simp discharger keyword")?;
        Ok(Some(body))
    }

    /// The rules `simp_rules` selects, before `+arith`'s normalization joins them last.
    fn simp_rule_selection<'a>(
        &mut self,
        dsimp: bool,
        push_cast: bool,
        only: &'a Syntax,
        arguments: &'a Syntax,
        store: &'a SimpRuleStore,
    ) -> Result<SimpRuleSelection<'a>, NatDefinitionElabError> {
        let use_default = match expect_null_args(only, "optional explicit simp set")? {
            [] => true,
            [only] => {
                expect_atom(only, "only", "explicit-set simplification")?;
                false
            }
            _ => return Err(error(TacticError::MalformedScript)),
        };
        // Even `simp []` reads the default set; `simp only` never reads it. A
        // malformed registry therefore cannot silently become an empty success.
        let mut erased = HashSet::new();
        let mut default_decl_names: Option<OrdSet<Name>> = None;
        let mut defaults = if use_default && push_cast {
            let push_cast_set = Name::from_components([scope::simp::norm_cast::PUSH_CAST_SET]);
            let (entries, set_erased) = self.cached_named_simp_set(&push_cast_set)?;
            erased.extend(set_erased);
            let mut rules: Vec<_> = entries.iter().map(|entry| entry.rule.clone()).collect();
            let original_kinds = self.cached_original_const_kinds();
            rules
                .retain(|rule| !is_unexposed_simp_definition(&self.txn.env, &original_kinds, rule));
            rules.into_iter().map(SimpRule::registered).collect()
        } else if use_default && let Some(set) = self.unchanged_default_rules()? {
            let set = store.hold(set);
            default_decl_names = Some(set.origins.clone());
            erased.extend(set.erased.iter().cloned());
            let rules = set.rules.iter().map(Cow::Borrowed);
            rules.map(SimpRule::Global).collect()
        } else if use_default {
            let set = self.cached_default_simp_set()?;
            let set = store.hold(set);
            let mut rules: Vec<Cow<'a, scope::simp::SimpEntry>> =
                set.rules.iter().map(Cow::Borrowed).collect();
            let mut suppressed = Cow::Borrowed(&*set.suppressed);
            default_decl_names = Some(set.origins.clone());
            erased.extend(set.erased.iter().cloned());
            if !self.source_scope.local_simp_erased.is_empty() {
                rules.retain(|rule| {
                    !self
                        .source_scope
                        .local_simp_erased
                        .contains(&rule.declaration)
                });
                erased.extend(self.source_scope.local_simp_erased.iter().cloned());
            }
            if !self.source_scope.local_simp.is_empty() {
                let mut directions: BTreeSet<_> = rules
                    .iter()
                    .map(|rule| (rule.declaration.clone(), rule.reverse))
                    .collect();
                // The enclosing scope's `attribute [local simp]` rules, after the registered ones; a
                // rule already registered is not read twice.
                for local in &self.source_scope.local_simp {
                    let converse = (local.declaration.clone(), !local.reverse);
                    if directions.remove(&converse) {
                        suppressed.to_mut().insert(converse);
                    }
                    directions.insert((local.declaration.clone(), local.reverse));
                    let mut replaced = false;
                    rules.retain_mut(|rule| {
                        if rule.declaration != local.declaration {
                            return true;
                        }
                        if rule.reverse != local.reverse {
                            return false;
                        }
                        if rule.post != local.post {
                            return true;
                        }
                        if replaced {
                            return false;
                        }
                        *rule = Cow::Owned(local.clone());
                        replaced = true;
                        true
                    });
                    if !replaced {
                        rules.push(Cow::Owned(local.clone()));
                    }
                }
            }
            let suppressed: HashSet<_> = suppressed
                .iter()
                .map(|(declaration, reverse)| (declaration, *reverse))
                .collect();
            rules.retain(|rule| !suppressed.contains(&(&rule.declaration, rule.reverse)));
            let original_kinds = self.cached_original_const_kinds();
            rules
                .retain(|rule| !is_unexposed_simp_definition(&self.txn.env, &original_kinds, rule));
            rules.into_iter().map(SimpRule::Global).collect()
        } else if dsimp {
            Vec::new()
        } else {
            // The pin's `simp only` set starts as `eq_self` and `iff_self` (`simpOnlyBuiltins`,
            // `Lean/Elab/Tactic/Simp.lean:512,565`) before its arguments, so an erasure in them
            // applies. The default set has both as `@[simp]` (`Init/SimpLemmas.lean:36,272`).
            // An environment declaring neither (the source seed) keeps an empty set.
            let mut builtins = Vec::new();
            for name in [["eq_self"], ["iff_self"]] {
                self.tick()?;
                let declaration = Name::from_components(name);
                if self.txn.env.contains(&declaration) {
                    builtins.push(SimpRule::registered(scope::simp::SimpEntry {
                        declaration,
                        proof: None,
                        // `@[simp]`'s default priority.
                        priority: 1000,
                        reverse: false,
                        post: true,
                        order: 0,
                    }));
                }
            }
            builtins
        };
        // The default set's procedures; `simp only` and `dsimp only` start with none
        // (`mkSimpContext`, `Lean/Elab/Tactic/Simp.lean:568`).
        let mut procedures = if use_default {
            NatSimprocs::all()
        } else {
            NatSimprocs::default()
        };
        let mut cond_ite = use_default && !dsimp;
        let mut cond_dite = use_default && !dsimp;
        let mut arguments = expect_null_args(arguments, "optional simp rule list")?;
        // `simpa`'s rule list is its own `simpArgs` node (`simpaArgsRest`); `simp`'s is inline.
        if let [Syntax::Node { kind, args, .. }] = arguments
            && kind == &parser_kind(&["Tactic", "simpArgs"])
        {
            arguments = args.as_slice();
        }
        if arguments.is_empty() {
            return Ok(SimpRuleSelection {
                rules: self.simp_rules_with_procedures(defaults, procedures),
                erased,
                cond_ite,
                cond_dite,
            });
        }
        let [open, rows, close] = arguments else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(open, "[", "simp rule opener")?;
        expect_atom(close, "]", "simp rule closer")?;
        let rows = expect_null_args(rows, "simp rules")?;
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum ExplicitRuleTier {
            Unfold,
            LocalTheorem,
            GlobalTheorem,
            RecursiveEqn,
        }
        let mut rules: Vec<(Option<Name>, ExplicitRuleTier, SimpRule<'a>)> = Vec::new();
        // `elabSimpArgs` appends extensions to the theorem array. Explicit
        // arguments and erasures continue to edit only its initial set, even
        // when they appear after a named set in the argument list.
        let mut extensions = Vec::new();
        let mut wildcard_ids = std::collections::HashSet::new();
        let mut erased_defaults: HashSet<Name> = HashSet::new();
        let mut overridden_defaults: HashMap<Name, Vec<(bool, bool)>> = HashMap::new();
        for (index, row) in rows.iter().enumerate() {
            self.tick()?;
            if index % 2 == 1 {
                expect_atom(row, ",", "simp rule separator")?;
                continue;
            }
            if matches!(row, Syntax::Node { kind, .. } if kind == &parser_kind(&["Tactic", "simpStar"]))
            {
                if dsimp {
                    // The pin's dsimp argument category does not admit `[*]`.
                    return Err(error(TacticError::MalformedScript));
                }
                let parts = expect_node(
                    row,
                    &parser_kind(&["Tactic", "simpStar"]),
                    1,
                    "simp wildcard",
                )?;
                expect_atom(&parts[0], "*", "simp wildcard marker")?;
                // Work on an immutable snapshot: rule elaboration may allocate
                // holes, but never contributes synthetic premises to `[*]`.
                let locals = self.txn.lctx.decls().to_vec();
                for local in locals {
                    self.tick()?;
                    if self.is_matrix_hypothesis(&local) || !wildcard_ids.insert(local.id.clone()) {
                        continue;
                    }
                    let type_ = self.instantiate(&local.type_)?;
                    let Some(sort) = self.known_type(&type_)? else {
                        continue;
                    };
                    let sort = self.whnf(&sort)?;
                    if !sort.has_expr_mvar()
                        && !sort.has_level_mvar()
                        && self.proof_types_match(&sort, &Expr::sort(Level::zero()))?
                    {
                        rules.push((
                            None,
                            ExplicitRuleTier::LocalTheorem,
                            SimpRule::Local(local.id),
                        ));
                    }
                }
                continue;
            }
            if matches!(row, Syntax::Node { kind, .. } if kind == &parser_kind(&["Tactic", "simpErase"]))
            {
                let parts = expect_node(
                    row,
                    &parser_kind(&["Tactic", "simpErase"]),
                    2,
                    "simp erasure",
                )?;
                expect_atom(&parts[0], "-", "simp erasure marker")?;
                let Syntax::Ident { val, .. } = &parts[1] else {
                    return Err(error(TacticError::MalformedScript));
                };
                // `elabSimpArg`: a procedure's name erases the procedure (`.eraseSimproc`).
                if let Some(procedure) = self.simp_procedure_argument(val)? {
                    procedures.remove(procedure);
                    continue;
                }
                if let Some((is_ite, is_dite)) = self.simp_conditional_procedure_argument(val)? {
                    if is_ite {
                        cond_ite = false;
                    }
                    if is_dite {
                        cond_dite = false;
                    }
                    continue;
                }
                let name = self.simp_erasure_name(val)?;
                // The pin keeps declaration erasures for auto-unfolding even when a later
                // explicit argument re-adds an equation theorem for the same declaration.
                erased.insert(name.clone());
                for _ in 0..rules.len() {
                    self.tick()?;
                }
                rules.retain(|(origin, _, _)| origin.as_ref() != Some(&name));
                erased_defaults.insert(name);
                continue;
            }
            let parts = expect_node(row, &parser_kind(&["Tactic", "simpLemma"]), 3, "simp lemma")?;
            let reverse = match expect_null_args(&parts[1], "simp direction")? {
                [] => false,
                [Syntax::Atom { val, .. }] if val == "←" || val == "<-" => true,
                _ => return Err(error(TacticError::MalformedScript)),
            };
            if let Some((entries, tombstones)) = self.simp_named_set(&parts[2])? {
                // elabSimpArg checks inversion after name resolution. The
                // extension keeps the registered phase of each entry.
                if reverse {
                    return Err(error(TacticError::ReverseSimpExtension));
                }
                match expect_null_args(&parts[0], "named simp set phase")? {
                    [] => {}
                    [phase] => {
                        let (kind, marker) = match phase.kind() {
                            Some(kind) if kind == &parser_kind(&["Tactic", "simpPre"]) => {
                                ("simpPre", "↓")
                            }
                            Some(kind) if kind == &parser_kind(&["Tactic", "simpPost"]) => {
                                ("simpPost", "↑")
                            }
                            _ => return Err(error(TacticError::MalformedScript)),
                        };
                        let phase = expect_node(
                            phase,
                            &parser_kind(&["Tactic", kind]),
                            1,
                            "named simp set phase",
                        )?;
                        expect_atom(&phase[0], marker, "named simp set phase")?;
                    }
                    _ => return Err(error(TacticError::MalformedScript)),
                }
                let original_kinds = self.cached_original_const_kinds();
                extensions.push(SimpRule::SetBoundary(Arc::new(tombstones)));
                extensions.extend(
                    entries
                        .into_iter()
                        .filter(|entry| {
                            !is_unexposed_simp_definition(&self.txn.env, &original_kinds, entry)
                        })
                        .map(SimpRule::registered),
                );
                continue;
            }
            let mut post = scope::simp::post_phase(&parts[0])?;
            if let Syntax::Ident { val, .. } = &parts[2]
                && let Some(procedure) = self.simp_procedure_argument(val)?
            {
                if reverse {
                    return Err(error(TacticError::ReverseSimproc(val.clone())));
                }
                if !post {
                    return Err(error(TacticError::SimpSetUnsupported(
                        "pre-order simproc selection",
                    )));
                }
                procedures.insert(procedure);
                continue;
            }
            if let Syntax::Ident { val, .. } = &parts[2]
                && let Some((is_ite, is_dite)) = self.simp_conditional_procedure_argument(val)?
            {
                if reverse {
                    return Err(error(TacticError::ReverseSimproc(val.clone())));
                }
                let explicit_post = matches!(
                    expect_null_args(&parts[0], "conditional simproc phase")?,
                    [phase] if phase.kind() == Some(&parser_kind(&["Tactic", "simpPost"]))
                );
                if explicit_post {
                    return Err(error(TacticError::SimpSetUnsupported(
                        "post-order conditional simproc selection",
                    )));
                }
                if !dsimp {
                    cond_ite |= is_ite;
                    cond_dite |= is_dite;
                }
                continue;
            }
            // A simp rule containing a nested `by ...` proof script (e.g.
            // `simp [(by omega : i - b < c)]`) re-enters the proof driver; bound
            // host-stack nesting through `simp_discharge_depth` (`MAX_DISCHARGER_FRAMES`)
            // so source-controlled nesting can never overflow the Rust stack.
            if self.syntax_contains_by_tactic(&parts[2])?
                && self.simp_discharge_depth >= MAX_DISCHARGER_FRAMES
            {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            let origin = self.simp_rule_global(&parts[2])?;
            // A definition selects the shared unfolding set, which has no
            // theorem phase. `↓` and `↑` still apply to proof-valued terms.
            let is_unfold = if !post {
                let unfold = self
                    .simp_unfold_selection_for_term(&parts[2], reverse)?
                    .is_some();
                if unfold {
                    post = true;
                }
                unfold
            } else {
                !reverse
                    && self
                        .simp_unfold_selection_for_term(&parts[2], false)?
                        .is_some()
            };
            let mut rule_tier = if is_unfold {
                ExplicitRuleTier::Unfold
            } else if origin.is_none() {
                ExplicitRuleTier::LocalTheorem
            } else {
                ExplicitRuleTier::GlobalTheorem
            };
            let preelaborated = if origin.is_none()
                && !is_unfold
                && match &parts[2] {
                    Syntax::Ident { val, .. } => {
                        !val.parent().is_anonymous()
                            && self.txn.lctx.find_by_user_name(val).is_none()
                    }
                    _ => true,
                } {
                self.check_simp_term_is_proposition(&parts[2], reverse)?
            } else {
                None
            };
            if let Some(name) = &origin {
                // One selected direction per named rule. In particular,
                // `simp [← lemma]` must not retain the default forward rule.
                for _ in 0..rules.len() {
                    self.tick()?;
                }
                rules.retain(|(previous, _, rule)| {
                    previous.as_ref() != Some(name)
                        || (rule.reverse() == reverse && rule.post() != post)
                });
                overridden_defaults
                    .entry(name.clone())
                    .or_default()
                    .push((reverse, post));
                // The source request pass already realized these equations.
                // Keep them under the argument's origin for erasure and put
                // them before the fallback that expands the matcher itself.
                if !dsimp
                    && !reverse
                    && let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(name).cloned()
                {
                    // Mirror Lean 4's `Simp.unfoldEvenWithEqns` (`SimpTheorems.lean:550-588`):
                    // recursive definitions do not enter `toUnfold` ahead of default `@[simp]`
                    // theorems; their equation theorems run at low priority after defaults so
                    // conditional/equality simplifications (e.g. `dite_true`) collapse dead
                    // branches before recursive unfolding can spin inside them.
                    let is_recursive = scope::structurally_recursive(&self.txn.env, name)
                        || self.txn.env.contains(&Name::str(name.clone(), "_sunfold"))
                        || equation_theorems::mentions_well_founded(&definition.value);
                    if is_recursive {
                        rule_tier = ExplicitRuleTier::RecursiveEqn;
                    }
                    let admitted = scope::simp::equations::admitted_patterns(
                        &self.txn.env,
                        name,
                        self.kernel,
                    )?;
                    if !admitted.is_empty() {
                        // Mirror Lean 4's `mkSimpEntryOfDeclToUnfold` (`SimpTheorems.lean:581-585`):
                        // assign decreasing low priorities (`100 - i`, or `1`/`0` when > 100) so
                        // specific equations run before catch-all conditional equations (e.g.
                        // `Poly.tail.eq_1` before `Poly.tail.eq_2`) and below default priority 1000.
                        let count = admitted.len();
                        for (index, declaration) in admitted.into_iter().enumerate() {
                            self.tick()?;
                            let priority = if count > 100 {
                                if index + 1 == count { 0 } else { 1 }
                            } else {
                                100u32.saturating_sub(index as u32)
                            };
                            rules.push((
                                origin.clone(),
                                rule_tier,
                                SimpRule::registered(scope::simp::SimpEntry {
                                    declaration,
                                    proof: None,
                                    priority,
                                    reverse,
                                    post,
                                    order: 0,
                                }),
                            ));
                        }
                        if is_recursive {
                            continue;
                        }
                    } else if let Some(wf_rule) = self.wf_unfold_simp_rule(&definition)? {
                        rules.push((
                            origin.clone(),
                            ExplicitRuleTier::RecursiveEqn,
                            SimpRule::Explicit(RewriteRule {
                                syntax: &parts[2],
                                reverse,
                                post,
                                global: None,
                                occs: RewriteOccs::All,
                                preelaborated: Some(wf_rule),
                            }),
                        ));
                        continue;
                    }
                }
                // `elabDeclToUnfoldOrTheorem` (`Lean/Elab/Tactic/Simp.lean:270-284`):
                // a non-Prop constant other than a definition (`False`, `Nat`, `Nat.zero`, ...)
                // enters `.toUnfold` rather than the theorem set when not reversed, so it never
                // rewrites and does not fail as a non-equality proof (`tests/elab/12559.lean`).
                if !reverse
                    && let Some(
                        info @ (ConstantInfo::Induct(_)
                        | ConstantInfo::Ctor(_)
                        | ConstantInfo::Opaque(_)
                        | ConstantInfo::Rec(_)
                        | ConstantInfo::Quot(_)
                        | ConstantInfo::Axiom(_)),
                    ) = self.txn.env.find(name).cloned()
                {
                    let is_prop = self
                        .known_type(&info.constant_val().type_)?
                        .map(|sort| self.whnf(&sort))
                        .transpose()?
                        .is_some_and(|sort| {
                            matches!(sort.node(), ExprNode::Sort { level } if level.normalize().is_zero())
                        });
                    if !is_prop {
                        continue;
                    }
                }
            }
            rules.push((
                origin.clone(),
                rule_tier,
                SimpRule::Explicit(RewriteRule {
                    syntax: &parts[2],
                    reverse,
                    post,
                    global: origin,
                    occs: RewriteOccs::All,
                    preelaborated,
                }),
            ));
        }
        // Mirror Lean 4 (`Simp/Main.lean:208-252`, `mkSimpContext` -> `elabSimpArgs`,
        // `DiscrTree.insertVal` append order):
        // 1. Non-recursive explicit definition unfolds (`toUnfold`) run first in
        //    `reduceStep` so `simp [HAnd.hAnd, AndOp.and, land]` unfolds instead
        //    of cycling with `@[simp] Nat.land_eq`.
        // 2. Local hypotheses & proof expressions (`[*]`, `origin.is_none()`, e.g.
        //    `LawfulMonad.mk'`'s local `bind_assoc`/`pure_bind`/`← bind_pure_comp`
        //    and `simp [mod_eq_of_lt h']`) run ahead of global `@[simp]` defaults
        //    so matching local laws fire without wasted typeclass search on global
        //    laws sharing the same key.
        // 3. Default `@[simp]` / `@[local simp]` global theorems run before
        //    explicit global constant arguments (so `@[local simp] testBit_add_one`
        //    precedes explicit `testBit_eq_decide_div_mod_eq` in the shared
        //    `DiscrTree` bucket, and `dite_true`/`if_pos` collapse dead branches).
        // 4. Explicit global constant theorems (`origin.is_some()`) follow defaults.
        // 5. Recursive definition equation theorems follow so conditional/equality
        //    simplifications run before recursive unfolding can spin.
        // 6. Named simp extensions follow last as separate theorem sets.
        if !erased_defaults.is_empty() || !overridden_defaults.is_empty() {
            let needs_filter = match &default_decl_names {
                Some(default_names) => {
                    let in_defaults = |name: &Name| {
                        default_names.contains(name)
                            || self
                                .source_scope
                                .local_simp
                                .iter()
                                .any(|local| &local.declaration == name)
                    };
                    erased_defaults.iter().any(in_defaults)
                        || overridden_defaults.keys().any(in_defaults)
                }
                None => true,
            };
            if needs_filter {
                for _ in 0..defaults.len() {
                    self.tick()?;
                }
                defaults.retain(|rule| {
                    let SimpRule::Global(entry) = rule else {
                        return true;
                    };
                    if erased_defaults.contains(&entry.declaration) {
                        return false;
                    }
                    if let Some(overrides) = overridden_defaults.get(&entry.declaration)
                        && overrides
                            .iter()
                            .any(|&(rev, post)| entry.reverse != rev || entry.post == post)
                    {
                        return false;
                    }
                    true
                });
            }
        }
        let mut unfolds = Vec::new();
        let mut local_thms = Vec::new();
        let mut global_thms = Vec::new();
        let mut recursive_eqns = Vec::new();
        for (_, tier, rule) in rules {
            match tier {
                ExplicitRuleTier::Unfold => unfolds.push(rule),
                ExplicitRuleTier::LocalTheorem => local_thms.push(rule),
                ExplicitRuleTier::GlobalTheorem => global_thms.push(rule),
                ExplicitRuleTier::RecursiveEqn => recursive_eqns.push(rule),
            }
        }
        let rules = unfolds
            .into_iter()
            .chain(local_thms)
            .chain(defaults)
            .chain(global_thms)
            .chain(recursive_eqns)
            .chain(extensions)
            .collect();
        Ok(SimpRuleSelection {
            rules: self.simp_rules_with_procedures(rules, procedures),
            erased,
            cond_ite,
            cond_dite,
        })
    }

    /// `rules` followed by the call's procedures, where there are any and this environment
    /// declares what their results are built from (the source seed does not).
    fn simp_rules_with_procedures<'a>(
        &self,
        mut rules: Vec<SimpRule<'a>>,
        procedures: NatSimprocs,
    ) -> Vec<SimpRule<'a>> {
        if !procedures.is_empty()
            && self.simp_procedures_supported()
            && self
                .txn
                .options
                .get_bool(&Name::from_components(["simprocs"]), true)
        {
            rules.push(SimpRule::Simprocs(procedures));
        }
        rules
    }

    fn restore_simp_trial(&mut self, mut original: Self) {
        original.txn.budget.heartbeats_consumed = self.txn.budget.heartbeats_consumed;
        *self = original;
    }

    /// Only selected definitions participate in conversion of a side condition.
    fn simp_premise_target(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut target = target.clone();
        // A registered theorem never unfolds; only definitions take part here.
        let unfoldable: Vec<&SimpRule<'_>> = match post_index {
            Some(pi) if pi.groups.len() == rules.len() => {
                if pi.premise_unfold_rules.is_empty() {
                    return Ok(target);
                }
                pi.premise_unfold_rules
                    .iter()
                    .map(|&idx| &rules[idx])
                    .collect()
            }
            _ => rules
                .iter()
                .filter(|rule| self.simp_rule_may_unfold(rule))
                .collect(),
        };
        if unfoldable.is_empty() {
            return Ok(target);
        }
        for _ in 0..MAX_SIMPLIFICATION_STEPS {
            let mut changed = false;
            // A registered definition that occurs nowhere in `target` unfolds nothing, and its
            // walk only beta- and zeta-normalizes, as every walk does. Under the default set
            // each one walked every rule statement at every trial: simp on a `Prod.Lex` goal,
            // which the pin leaves unchanged at once, spent the whole work limit here.
            let index = self.simp_target_index(&target)?;
            let (mut walked, mut skipped) = (false, false);
            for rule in &unfoldable {
                if self.simp_premise_unfold_absent(rule, index.as_ref()) {
                    skipped = true;
                    continue;
                }
                self.tick()?;
                match self.unfold_simp_rule(rule, &target)? {
                    UnfoldResult::Changed(next) => {
                        target = next;
                        changed = true;
                        walked = true;
                    }
                    UnfoldResult::Unchanged => walked = true,
                    UnfoldResult::NotDefinition => {}
                }
            }
            if skipped && !walked {
                // The normalization the first skipped definition's walk performed.
                let normalized = self.simp_unfold_selected(&target, None)?;
                if !self.simp_same_up_to_ascriptions(&normalized, &target)? {
                    target = normalized;
                    changed = true;
                }
            }
            if !changed {
                return Ok(target);
            }
        }
        Err(failure(SourceInferenceError::ResourceLimit))
    }

    /// Read the registered default simp set for the current environment, reusing
    /// the decoded rows, erasures and converse masks from `SimpKeyCache` when the environment
    /// is unchanged. Malformed registries are never cached.
    fn cached_default_simp_set(&mut self) -> Result<DefaultSimpSet, NatDefinitionElabError> {
        self.tick()?;
        self.default_simp_set()
    }

    /// [`Self::cached_default_simp_set`] for a caller that charges for the rules itself.
    fn default_simp_set(&self) -> Result<DefaultSimpSet, NatDefinitionElabError> {
        let environment = simp_key_environment(&self.txn.env);
        let cache = Arc::clone(&self.simp_key_cache.0);
        let common = {
            let journal = scope::simp::journal_name();
            let memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(defaults) = Anchored::read(&memo.defaults, &environment, &[&journal]) {
                return Ok(Arc::clone(defaults));
            }
            Arc::clone(&memo.common)
        };
        let read = common
            .default_set(&environment)
            .map_err(|e| failure(SourceInferenceError::SimpSet(e)))?;
        let mut memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
        memo.defaults = Some(read.clone());
        Ok(read.value)
    }

    /// What [`Self::simp_rule_selection`] makes of the default set where the source has not
    /// changed it locally: the registered rules without the directions that were suppressed and
    /// the definitions that are not exposed. `None` where the call has to select them itself.
    fn unchanged_default_rules(
        &mut self,
    ) -> Result<Option<DefaultSimpSet>, NatDefinitionElabError> {
        let scope = &self.source_scope;
        if !scope.local_simp.is_empty() || !scope.local_simp_erased.is_empty() {
            return Ok(None);
        }
        let environment = simp_key_environment(&self.txn.env);
        let registered = scope::simp::journal_name();
        let kinds = crate::original_const_kinds::journal_name();
        let journals = [&registered, &kinds];
        let (known, common) = {
            let memo = self.simp_key_cache.lock();
            let known = Anchored::read(&memo.unchanged_defaults, &environment, &journals);
            (known.cloned(), Arc::clone(&memo.common))
        };
        let known = match known {
            Some(known) => known,
            None => {
                let table = &common.unchanged_defaults;
                let select = |before: Option<&Arc<UnchangedDefaults>>| {
                    self.select_unchanged_default_rules(&environment, before.map(|known| &**known))
                        .ok_or(())
                };
                let Ok(read) = table.get_or_change(&environment, &journals, &registered, select)
                else {
                    return Ok(None);
                };
                self.simp_key_cache.lock().unchanged_defaults = Some(read.clone());
                read.value
            }
        };
        self.tick()?;
        Ok(Some(Arc::clone(&known.selected)))
    }

    /// `None` if the set cannot be read or if the declaration of a rule could still be added.
    /// What is known about rules of the set `before` holds in `environment`.
    fn select_unchanged_default_rules(
        &self,
        environment: &SimpKeyEnvironment,
        before: Option<&UnchangedDefaults>,
    ) -> Option<Arc<UnchangedDefaults>> {
        let registered = self.default_simp_set().ok()?;
        let original_kinds = self.cached_original_const_kinds();
        let rules = &registered.rules;
        let (changes, known) = before
            .and_then(|before| {
                let changes = RuleChanges::between(&before.registered.rules, rules.iter())?;
                Some((changes, &before.exposed[..]))
            })
            .unwrap_or_else(|| (RuleChanges::all_new(rules.len()), &[]));
        let mut new = Vec::new();
        for rule in changes.added().flat_map(|added| &rules[added]) {
            if !environment.contains(&rule.declaration) {
                return None;
            }
            new.push(!is_unexposed_simp_definition(
                environment,
                &original_kinds,
                rule,
            ));
        }
        let exposed = changes.carry(known, new);
        let selected = if exposed.iter().all(|is_exposed| *is_exposed) {
            Arc::clone(&registered)
        } else {
            let rules = rules.iter().zip(&exposed);
            let rules = rules.filter(|(_, is_exposed)| **is_exposed);
            Arc::new(scope::simp::SimpSelection {
                rules: Arc::new(rules.map(|(rule, _)| rule.clone()).collect()),
                ..scope::simp::SimpSelection::clone(&registered)
            })
        };
        Some(Arc::new(UnchangedDefaults {
            registered,
            exposed,
            selected,
        }))
    }

    /// `rules` as a list of their own: the one that all calls share if they are all of it.
    fn listed_rules(&self, rules: &[&scope::simp::SimpEntry]) -> Arc<Vec<scope::simp::SimpEntry>> {
        if let Some(known) = &self.simp_key_cache.lock().unchanged_defaults {
            let shared = &known.value.selected.rules;
            let mut both = shared.iter().zip(rules);
            if shared.len() == rules.len() && both.all(|(known, rule)| std::ptr::eq(known, *rule)) {
                return Arc::clone(shared);
            }
        }
        Arc::new(rules.iter().map(|rule| (*rule).clone()).collect())
    }

    /// Read a named simp set for the current environment and `named_simp` scope,
    /// reusing the decoded entries and erasures from `SimpKeyCache` when both are
    /// unchanged. Malformed registries are never cached.
    fn cached_named_simp_set(
        &mut self,
        set: &Name,
    ) -> Result<
        (Arc<Vec<scope::simp::named::NamedSimpEntry>>, BTreeSet<Name>),
        NatDefinitionElabError,
    > {
        self.tick()?;
        let environment = simp_key_environment(&self.txn.env);
        let journal = scope::simp::named::journal_name();
        let cache = Arc::clone(&self.simp_key_cache.0);
        {
            let memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(cached) = memo.named_sets.get(set)
                && environment.preserves_extensions_from(&cached.anchor, &[&journal])
                && let (cached_scope, entries, erased) = &cached.value
                && *cached_scope == self.source_scope.named_simp
            {
                return Ok((Arc::clone(entries), erased.clone()));
            }
        }
        let (entries, erased) =
            scope::simp::named::read_with_erased(&self.txn.env, &self.source_scope, set)
                .map_err(|e| failure(SourceInferenceError::SimpSet(e)))?;
        let entries = Arc::new(entries);
        let mut memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
        memo.named_sets.insert(
            set.clone(),
            Anchored::new(
                environment,
                (
                    self.source_scope.named_simp.clone(),
                    Arc::clone(&entries),
                    erased.clone(),
                ),
            ),
        );
        Ok((entries, erased))
    }

    /// Read the strict reflexivity tag set (`Lean.defeqAttr`) for the current
    /// environment, reusing the decoded set from `SimpKeyCache` when the
    /// environment snapshot is unchanged. Malformed journals are never cached.
    pub(super) fn cached_defeq_tags(
        &mut self,
    ) -> Result<Arc<crate::ordered::OrdSet<Name>>, NatDefinitionElabError> {
        self.tick()?;
        let environment = simp_key_environment(&self.txn.env);
        let journal = scope::simp::defeq::journal_name();
        let cache = Arc::clone(&self.simp_key_cache.0);
        {
            let memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(tagged) = Anchored::read(&memo.defeq_tagged, &environment, &[&journal]) {
                return Ok(Arc::clone(tagged));
            }
        }
        let decoded = Arc::new(scope::simp::defeq::read(&environment, || Ok(()))?);
        let mut memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
        memo.defeq_tagged = Some(Anchored::new(environment, Arc::clone(&decoded)));
        Ok(decoded)
    }

    /// Read the `@[congr]` theorem journal for the current environment, reusing
    /// the decoded rows from `SimpKeyCache` when the environment snapshot is
    /// unchanged. Malformed journals are never cached.
    pub(super) fn cached_congr_journal(
        &self,
    ) -> Result<Arc<Vec<crate::congr::StoredCongrEntry>>, NatDefinitionElabError> {
        let environment = simp_key_environment(&self.txn.env);
        let journal = crate::congr::journal_name();
        let cache = Arc::clone(&self.simp_key_cache.0);
        {
            let memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(entries) = Anchored::read(&memo.congr_entries, &environment, &[&journal]) {
                return Ok(Arc::clone(entries));
            }
        }
        let decoded = Arc::new(crate::congr::read(&self.txn.env).map_err(|error| {
            if error == crate::congr::CongrRegistryError::Limit {
                failure(SourceInferenceError::ResourceLimit)
            } else {
                failure(SourceInferenceError::Congr(error))
            }
        })?);
        let mut memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
        memo.congr_entries = Some(Anchored::new(environment, Arc::clone(&decoded)));
        Ok(decoded)
    }

    pub(super) fn cached_original_const_kinds(
        &self,
    ) -> Arc<crate::original_const_kinds::OriginalConstKinds> {
        let environment = simp_key_environment(&self.txn.env);
        let cache = Arc::clone(&self.simp_key_cache.0);
        let common = {
            let journal = crate::original_const_kinds::journal_name();
            let memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(kinds) = Anchored::read(&memo.original_kinds, &environment, &[&journal]) {
                return Arc::clone(kinds);
            }
            Arc::clone(&memo.common)
        };
        let read = common.original_kinds(&environment);
        let mut memo = cache.lock().unwrap_or_else(PoisonError::into_inner);
        memo.original_kinds = Some(read.clone());
        read.value
    }

    fn simp_selected_proof(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let index = self.simp_target_index(target)?;
        let target_rigid_head = simp_strictly_rigid_const_head(&self.txn.env, target);
        let indexed = post_index
            .filter(|pi| pi.groups.len() == rules.len())
            .map(|pi| pi.prove_rules.as_slice());
        let count = indexed.map_or(rules.len(), <[usize]>::len);
        for pos in 0..count {
            let rule = match indexed {
                Some(list) => &rules[list[pos]],
                None => &rules[pos],
            };
            if rule.is_cleared_local()
                || matches!(
                    rule,
                    SimpRule::Local(id) if self.simp_excluded_local.as_ref() == Some(id)
                )
            {
                continue;
            }
            if !self.simp_rule_admitted(rule, index.as_ref(), SimpKeySide::Prove) {
                continue;
            }
            if let SimpRule::Local(id) = rule {
                let Some(local) = self.txn.lctx.find(id) else {
                    continue;
                };
                let stripped = strip_outer_mdata(&local.type_);
                // Quantifiers and negations (`Not`/`Ne`) are unconditionally skipped
                // below (matching `SimpTheorems.preprocess`); skip before running
                // `simp_premise_target` over every unfoldable definition.
                if matches!(stripped.node(), ExprNode::ForallE { .. }) {
                    continue;
                }
                let (lhead, largs) = simp_key_spine(stripped);
                if let ExprNode::Const { name, .. } = lhead.node() {
                    if (*name == Name::from_components(["Not"]) && largs.len() == 1)
                        || (*name == Name::from_components(["Ne"]) && largs.len() == 3)
                    {
                        continue;
                    }
                    if *name != Name::from_components(["And"])
                        && let Some(t_head) = target_rigid_head
                        && simp_strictly_rigid_const_head(&self.txn.env, stripped)
                            .is_some_and(|s_head| s_head != t_head)
                    {
                        continue;
                    }
                }
            }
            if let SimpRule::Global(entry) = rule
                && let Some(info) = self
                    .txn
                    .env
                    .find(entry.proof.as_ref().unwrap_or(&entry.declaration))
            {
                // Unfolding definitions inside a `∀` cannot remove the outer
                // quantifier, which line 1404 unconditionally rejects; skip
                // before instantiating or normalizing its type.
                let mut admitted = &info.constant_val().type_;
                while let ExprNode::MData { expr, .. } = admitted.node() {
                    admitted = expr;
                }
                if matches!(admitted.node(), ExprNode::ForallE { .. }) {
                    continue;
                }
            }
            self.tick()?;
            if !self.simp_rule_may_prove(rule, target)? {
                continue;
            }
            let selected = self.selected_simp_term(rule)?;
            let candidates = self
                .split_simp_conjunction(&selected)?
                .unwrap_or_else(|| vec![selected]);
            for selected in candidates {
                self.tick()?;
                let type_ = self.simp_premise_target(&selected.type_, rules, post_index)?;
                let reduced = self.whnf_with_transparency(
                    &type_,
                    UnificationTransparency::Abbreviations,
                    false,
                )?;
                // `SimpTheorems.preprocess` telescopes leading `∀`/implication binders into rule
                // parameters or side-condition premises and rewrites negated propositions to `False`,
                // never registering the unstripped statement as `statement = True`.
                if matches!(reduced.node(), ExprNode::ForallE { .. })
                    || self.simp_negated_proposition(&reduced)?.is_some()
                {
                    continue;
                }
                if self.simp_uses_global_index(&selected.value)? {
                    if !self.simp_global_index_proves(&reduced, target, rule.reverse())? {
                        continue;
                    }
                } else if self.simp_retained_redex(&selected.type_)?.is_some()
                    && !self.simp_keyed_other(target)?
                {
                    continue;
                }
                let Some(universe) = self.known_type(&type_)? else {
                    continue;
                };
                let universe = self.whnf(&universe)?;
                if !matches!(universe.node(), ExprNode::Sort { level } if level.is_always_zero()) {
                    continue;
                }
                let mut budget = UnificationBudget::new(self.kernel);
                budget.zeta_delta = self.simp_reductions.is_some_and(|c| c.zeta_delta);
                if self.proof_types_match_with_budget(&type_, target, budget)? {
                    let value = self.instantiate(&selected.value)?;
                    if !value.has_expr_mvar() && !value.has_level_mvar() {
                        return Ok(Some(value));
                    }
                }
            }
        }
        Ok(None)
    }

    pub(super) fn simp_discharge_premise(
        &mut self,
        id: &MVarId,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        mut failed_discharges: Option<FailedDischargeCache<'_>>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let matching_index = post_index.filter(|pi| pi.groups.len() == rules.len());
        let discharger = match matching_index {
            Some(pi) => pi.discharger_rule.and_then(|idx| match &rules[idx] {
                SimpRule::Discharger(body) => Some(*body),
                _ => None,
            }),
            None => rules.iter().find_map(|rule| match rule {
                SimpRule::Discharger(body) => Some(*body),
                _ => None,
            }),
        };
        if let Some(body) = discharger {
            // A custom discharger replaces `dischargeDefault?`. In particular,
            // a failing custom script cannot fall back to selected simp facts.
            return self.simp_tactic_discharge(body, target);
        }
        let saved_depth = self.simp_premise_depth;
        let raw_ground =
            !target.has_expr_mvar() && !target.has_level_mvar() && !target.has_loose_bvars();
        if raw_ground
            && let Some(ref cache) = failed_discharges
            && cache
                .failed_discharges
                .get(&(cache.scope, target.clone()))
                .is_some_and(|&d| d <= saved_depth)
        {
            return Ok(None);
        }
        let raw_target = target;
        let target = self.simp_premise_target(target, rules, post_index)?;
        let ground =
            !target.has_expr_mvar() && !target.has_level_mvar() && !target.has_loose_bvars();
        if ground
            && target != *raw_target
            && let Some(ref cache) = failed_discharges
            && cache
                .failed_discharges
                .get(&(cache.scope, target.clone()))
                .is_some_and(|&d| d <= saved_depth)
        {
            return Ok(None);
        }
        let has_local_assumption = match matching_index {
            Some(pi) => pi.has_local_assumption,
            None => rules
                .iter()
                .any(|rule| matches!(rule, SimpRule::LocalAssumption)),
        };
        if has_local_assumption && let Some(value) = self.find_local_assumption_proof(&target)? {
            return Ok(Some(value));
        }
        if let Some(value) = self.simp_selected_proof(&target, rules, post_index)? {
            return Ok(Some(value));
        }
        let goal = ProofGoal {
            id: id.clone(),
            target,
            lctx: self.txn.lctx.clone(),
            introduced: Vec::new(),
            no_implicit_lambda: false,
        };
        if let Some(value) = self.simp_reflexivity(&goal, rules)? {
            return Ok(Some(value));
        }
        if rules.is_empty() {
            return Ok(None);
        }
        // Mirror Lean 4's default `maxDischargeDepth = 2` (`Simp/Rewrite.lean:40`):
        // allow up to 2 levels of recursive premise discharging (e.g.
        // `Int.mul_ediv_cancel_left` -> `Int.ne_of_gt` -> local `0 < b`).
        const MAX_DEFAULT_DISCHARGE_DEPTH: usize = 2;
        if self.simp_premise_depth >= MAX_DEFAULT_DISCHARGE_DEPTH {
            return Ok(None);
        }
        self.simp_premise_depth = saved_depth + 1;
        let original = self.rewrite_trial();
        let value = self.rewrite_simp_premise(
            &goal.target,
            rules,
            post_index,
            failed_discharges
                .as_mut()
                .map(FailedDischargeCache::reborrow),
        );
        self.simp_premise_depth = saved_depth;
        let value = value?;
        if value.is_none() {
            self.restore_simp_trial(original);
            if let Some(cache) = failed_discharges {
                let record = |map: &mut HashMap<(usize, Expr), usize>, expr: Expr| {
                    let key = (cache.scope, expr);
                    if let Some(prev) = map.get_mut(&key) {
                        if saved_depth < *prev {
                            *prev = saved_depth;
                        }
                    } else if map.len() < 4096 {
                        map.insert(key, saved_depth);
                    }
                };
                if raw_ground && *raw_target != goal.target {
                    record(cache.failed_discharges, raw_target.clone());
                }
                if ground {
                    record(cache.failed_discharges, goal.target);
                }
            }
        }
        Ok(value)
    }

    /// The pin's `withNewMCtxDepth` makes enclosing metavariables rigid and
    /// clears pending unification; `withSynthesize` handles only synthetic
    /// obligations created by this callback. The discarded trial owns the scope.
    fn start_simp_discharge_scope(&mut self) {
        self.txn.mvars.restrict_assignments_to_new();
        self.txn.universes.restrict_assignments_to_new();
        self.equations.clear();
        self.stalled_flush = None;
        self.instance_goals.clear();
        self.instance_origins.clear();
        self.bound_metavars.clear();
        self.postponed_eliminators.clear();
        self.postponed_fields.clear();
        self.postponed_coercions.clear();
        self.postponed_substs.clear();
        self.postponed_application_errors.clear();
        self.pending_source_arguments = false;
    }

    /// `tacticToDischarge` runs one fresh synthetic-opaque goal and retains no
    /// temporary metavariables. Failed tactics leave the simplifier's semantic
    /// state alone, but their work remains charged and resource stops propagate.
    fn simp_tactic_discharge(
        &mut self,
        body: &Syntax,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.tick()?;
        if self.simp_discharge_depth >= MAX_DISCHARGER_FRAMES {
            return Err(failure(SourceInferenceError::ResourceLimit));
        }
        let mut trial = Box::new(self.rewrite_trial());
        // The pin scopes `withSimpMetaConfig` to theorem matching, then runs
        // user dischargers with ordinary elaboration and tactic reduction.
        trial.simp_reductions = None;
        trial.simp_active_reductions = None;
        trial.simp_discharge_depth += 1;
        trial.attempt_depth += 1;
        trial.start_simp_discharge_scope();
        let result = (|| {
            trial
                .txn
                .budget
                .enter_rec()
                .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
            let (root, goal) = trial.proof_goal(target.clone())?;
            trial
                .txn
                .mvars
                .set_kind(&goal.id, MetavarKind::SyntheticOpaque)
                .map_err(|reason| {
                    failure(SourceInferenceError::Unification(Box::new(
                        UnificationError::Metavariable(reason),
                    )))
                })?;
            trial.goal_tags.insert(
                goal.id.clone(),
                Name::from_components(["simp", "discharger"]),
            );
            let proof = ProofState {
                extent: trial.observation_extent(body)?.map(Box::new),
                saved: trial.txn.lctx.clone(),
                target: target.clone(),
                root,
                instructions: trial.proof_instructions(body)?,
                cursor: 0,
                work: vec![Work::Goal(goal)],
                controls: Vec::new(),
                owned_frame: None,
            };
            let term = trial.run_decreasing_proof(body, proof)?;
            let value = trial.instantiate(&term.value)?;
            if value.has_expr_mvar() || value.has_level_mvar() {
                return Ok(None);
            }
            // The pin runs a discharger under a fresh metavariable depth.
            // It may solve its own goals, never one belonging to the enclosing
            // simplification or an unrelated postponed source argument.
            for id in self.txn.mvars.decls().keys() {
                trial.tick()?;
                if trial.txn.mvars.assignments().get(id) != self.txn.mvars.assignments().get(id) {
                    return Ok(None);
                }
            }
            // `withNewMCtxDepth` also forbids assigning enclosing universe
            // metavariables, including ones that were previously unassigned.
            // Every source level comes from `level` / `fresh_name`; only IDs
            // allocated within this trial may acquire a new assignment.
            for (id, original) in self.txn.universes.assignments().iter() {
                trial.tick()?;
                if trial.txn.universes.get_assignment(id) != Some(original) {
                    return Ok(None);
                }
            }
            let assigned_levels: Vec<_> =
                trial.txn.universes.assignments().keys().cloned().collect();
            for id in assigned_levels {
                trial.tick()?;
                if self.txn.universes.is_assigned(&id) {
                    continue;
                }
                let fresh = matches!(id.0.leaf_view(), fln_core::name::LeafView::Num(index)
                    if self.next <= index && index < trial.next)
                    && !id.0.component_overflowed()
                    && id.0.parent() == Name::from_components(["_fln_source"]);
                if !fresh {
                    return Ok(None);
                }
            }
            Ok(Some(value))
        })();
        self.charge_rewrite_trial(&trial);
        match result {
            Ok(Some(value)) => {
                // `withoutModifyingElabMetaStateWithInfo` restores term/meta
                // state, while checked auxiliary declarations and observations
                // remain. The returned proof is fully instantiated above.
                self.txn.env = trial.txn.env;
                self.txn.messages = trial.txn.messages;
                self.txn.info_tree = trial.txn.info_tree;
                if !self.seldom.is_shared_with(&trial.seldom) {
                    let from = &mut *trial.seldom;
                    self.auxiliary_declarations = std::mem::take(&mut from.auxiliary_declarations);
                    self.aux_names = from.aux_names.take();
                    self.infos = std::mem::take(&mut from.infos);
                    self.inspection = from.inspection.take();
                    self.deprecated_uses = std::mem::take(&mut from.deprecated_uses);
                }
                self.aux_lemma_cache = trial.aux_lemma_cache;
                self.simp_arg_lints = trial.simp_arg_lints;
                self.next = trial.next;
                Ok(Some(value))
            }
            Ok(None) => Ok(None),
            Err(problem) if backtrack::recoverable(&problem) => Ok(None),
            Err(problem) => Err(problem),
        }
    }

    /// Construct a premise proof using the selected equalities and definitions.
    /// Parents live on the heap; rewriting a premise never recursively invokes
    /// the same selected set. Inner rules may discharge reflexive premises only.
    fn build_post_rule_index(
        &mut self,
        rules: &[SimpRule<'_>],
    ) -> Result<PostRuleIndex, NatDefinitionElabError> {
        let mut local_permutes: HashSet<usize> = HashSet::new();
        let has_set_boundary = rules
            .iter()
            .any(|rule| matches!(rule, SimpRule::SetBoundary(_)));
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let environment = simp_key_environment(&self.txn.env);
        // What the default set contributes is the same at every call. The rules of the call
        // itself come before and after it.
        let run = default_run(rules);
        let (mut index, run_permutes) =
            self.default_rule_index(rules, run.clone(), &environment, &table)?;
        let node_permute = run_permutes
            || self.simp_rules_have_perm_rule(&rules[..run.start])?
            || self.simp_rules_have_perm_rule(&rules[run.end..])?;
        let mut global_has_perm_rule = false;
        if node_permute {
            for (idx, rule) in rules.iter().enumerate() {
                if run.contains(&idx) {
                    global_has_perm_rule |= run_permutes;
                    continue;
                }
                if rule.is_cleared_local() || matches!(rule, SimpRule::SetBoundary(_)) {
                    continue;
                }
                if matches!(rule, SimpRule::Local(_)) {
                    if self.simp_rules_have_perm_rule(std::slice::from_ref(rule))? {
                        local_permutes.insert(idx);
                    }
                } else if !global_has_perm_rule
                    && self.simp_rules_have_perm_rule(std::slice::from_ref(rule))?
                {
                    global_has_perm_rule = true;
                }
            }
        }
        let global_permute = has_set_boundary || global_has_perm_rule;
        let permute = has_set_boundary || node_permute;
        if run.start > 0 {
            let mut before = PostRuleIndex::default();
            self.extend_rule_index(&mut before, &rules[..run.start], 0, &environment, &table)?;
            index.prepend(before);
        }
        self.extend_rule_index(&mut index, rules, run.end, &environment, &table)?;
        index.permute = permute;
        index.node_permute = node_permute;
        index.global_permute = global_permute;
        index.global_has_perm_rule = global_has_perm_rule;
        index.local_permutes = local_permutes;
        Ok(index)
    }

    /// The index of `rules[run]`, registered rules only, at their positions in `rules`, and
    /// whether one of them is a permutation. Both are functions of the run, of where it starts, of
    /// the declarations and of the reducibility journal. A repeated call copies the index and one
    /// with a few other rules changes it. Either is charged what building it costs.
    fn default_rule_index(
        &mut self,
        rules: &[SimpRule<'_>],
        run: std::ops::Range<usize>,
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
    ) -> Result<(PostRuleIndex, bool), NatDefinitionElabError> {
        if run.is_empty() {
            return Ok((PostRuleIndex::default(), false));
        }
        let registered = registered_entries(&rules[run.clone()]);
        let reducibility = crate::reducibility::extension_name();
        let is_this = |known: &&Anchored<Arc<DefaultRuleIndex>>| {
            known.holds_in(environment, &[&reducibility])
                && known.value.start == run.start
                && are_same_rules(&known.value.entries, &registered)
        };
        let (known, common) = {
            let memo = self.simp_key_cache.lock();
            (
                memo.default_indexes.iter().find(is_this).cloned(),
                Arc::clone(&memo.common),
            )
        };
        // What finding out about some of the rules has charged already.
        let mut charged = 0;
        let known = if let Some(known) = known {
            known
        } else {
            // One thread builds it and the others wait. Registered rules are read and nothing is
            // rewritten with them, so building the index does not ask for an index.
            let mut indexes = common
                .indexes
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            let known = if let Some(known) = indexes.iter().find(is_this) {
                self.adopt_rule_facts(&common, environment);
                known.clone()
            } else {
                let mut changed = None;
                for known in indexes.iter() {
                    if changed.is_none() && known.holds_in(environment, &[&reducibility]) {
                        self.adopt_rule_facts(&common, environment);
                        let known = &known.value;
                        changed = self.changed_default_rule_index(
                            known,
                            rules,
                            run.clone(),
                            &registered,
                            environment,
                            table,
                        )?;
                    }
                }
                let built = match changed {
                    Some(changed) => changed,
                    None => self.build_default_rule_index(
                        &common,
                        rules,
                        run.clone(),
                        &registered,
                        environment,
                        table,
                    )?,
                };
                let index;
                (index, charged) = built;
                // A declaration the environment lacks could be added later.
                if !index.is_complete {
                    for _ in charged..index.heartbeats {
                        self.tick()?;
                    }
                    return Ok((index.index, index.permutes));
                }
                let built = Anchored::new(environment.observed().0, Arc::new(index));
                keep_version(&mut indexes, built.clone(), DEFAULT_INDEXES);
                built
            };
            drop(indexes);
            keep_version(
                &mut self.simp_key_cache.lock().default_indexes,
                known.clone(),
                DEFAULT_INDEXES,
            );
            known
        };
        for _ in charged..known.value.heartbeats {
            self.tick()?;
        }
        Ok((known.value.index.clone(), known.value.permutes))
    }

    /// The index, and how much of its charge has been paid.
    fn build_default_rule_index(
        &mut self,
        common: &Common,
        rules: &[SimpRule<'_>],
        run: std::ops::Range<usize>,
        registered: &[&scope::simp::SimpEntry],
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
    ) -> Result<(DefaultRuleIndex, u64), NatDefinitionElabError> {
        let entries = self.listed_rules(registered);
        self.share_rule_facts(common, environment, table, &entries);
        let permutes = self.simp_rules_have_perm_rule(&rules[run.clone()])?;
        let before = self.txn.budget.heartbeats_consumed;
        let mut index = PostRuleIndex::default();
        self.extend_rule_index(&mut index, &rules[..run.end], run.start, environment, table)?;
        index.by_head.share(run.start);
        let heartbeats = self.txn.budget.heartbeats_consumed.saturating_sub(before);
        let index = DefaultRuleIndex {
            start: run.start,
            is_complete: registered
                .iter()
                .all(|entry| is_declared(environment, entry)),
            entries,
            index,
            permutes,
            heartbeats,
        };
        Ok((index, heartbeats))
    }

    /// The same made from `known`, the index of other registered rules, of which those that are
    /// still there need no second look. `None` if there are too many others.
    fn changed_default_rule_index(
        &mut self,
        known: &DefaultRuleIndex,
        rules: &[SimpRule<'_>],
        run: std::ops::Range<usize>,
        registered: &[&scope::simp::SimpEntry],
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
    ) -> Result<Option<(DefaultRuleIndex, u64)>, NatDefinitionElabError> {
        let new = registered.iter().copied();
        let Some(changes) = RuleChanges::between(&known.entries, new) else {
            return Ok(None);
        };
        let moved = MovedRun {
            changes: &changes,
            from: known.start,
            to: run.start,
        };
        if !known.index.keeps_charged_rules(&moved) {
            return Ok(None);
        }
        let mut permutes = known.permutes;
        if permutes && changes.gone().next().is_some() {
            permutes = self.simp_rules_have_perm_rule(&rules[run.clone()])?;
        }
        let before = self.txn.budget.heartbeats_consumed;
        let mut fresh = PostRuleIndex::default();
        let mut is_complete = true;
        for added in changes.added() {
            let new = &registered[added.clone()];
            is_complete &= new.iter().all(|entry| is_declared(environment, entry));
            let (start, end) = (run.start + added.start, run.start + added.end);
            permutes = permutes || self.simp_rules_have_perm_rule(&rules[start..end])?;
            self.extend_rule_index(&mut fresh, &rules[..end], start, environment, table)?;
        }
        let charged = self.txn.budget.heartbeats_consumed.saturating_sub(before);
        let index = DefaultRuleIndex {
            start: run.start,
            is_complete,
            entries: self.listed_rules(registered),
            index: known.index.changed(&moved, fresh),
            permutes,
            heartbeats: known.heartbeats + charged,
        };
        Ok(Some((index, charged)))
    }

    /// Have the facts about the registered rules `entries` found out once for all threads, unless
    /// they have some already, and start this thread's from them.
    fn share_rule_facts(
        &self,
        common: &Common,
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
        entries: &[scope::simp::SimpEntry],
    ) {
        let facts = common.rule_facts(environment, table, entries);
        self.simp_key_cache.lock().rules.adopt(facts);
    }

    /// Start this thread's rule facts from those that all threads share, if there are any.
    fn adopt_rule_facts(&self, common: &Common, environment: &SimpKeyEnvironment) {
        let reducibility = crate::reducibility::extension_name();
        if let Some(facts) = common.rules.known(environment, &[&reducibility]) {
            self.simp_key_cache.lock().rules.adopt(facts);
        }
    }

    /// Add the rules from `start` on, in order. Positions are positions in `rules`.
    fn extend_rule_index(
        &mut self,
        index: &mut PostRuleIndex,
        rules: &[SimpRule<'_>],
        start: usize,
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
    ) -> Result<(), NatDefinitionElabError> {
        let PostRuleIndex {
            by_head,
            by_fvar,
            unkeyed,
            unfold_rules,
            unfold_rule_defs,
            undeclared,
            premise_unfold_rules,
            procedure_rules,
            dsimprocs,
            prove_rules,
            pre_theorems,
            conditionals,
            conditional_rules,
            conditional_selections,
            unfold_def_names,
            discharger_rule,
            has_local_assumption,
            has_decide,
            has_auto_unfold,
            groups,
            local_locations,
            ..
        } = index;
        // The default set has no boundary, so the first rule after it is still in group 0.
        let mut group = 0usize;
        for (idx, rule) in rules.iter().enumerate().skip(start) {
            groups.push(group);
            if self.simp_rule_may_unfold(rule) {
                premise_unfold_rules.push(idx);
            }
            if matches!(rule, SimpRule::SetBoundary(_)) {
                group += 1;
                continue;
            }
            if matches!(rule, SimpRule::Discharger(_)) {
                discharger_rule.get_or_insert(idx);
                continue;
            }
            if matches!(rule, SimpRule::LocalAssumption) {
                *has_local_assumption = true;
                continue;
            }
            if let SimpRule::Conditional { ite, dite, .. } = rule {
                conditionals.push((*ite, *dite));
                conditional_rules.push(idx);
                continue;
            }
            let may_prove_directly = match rule {
                SimpRule::Arith
                | SimpRule::Ac
                | SimpRule::Decide
                | SimpRule::Simprocs(_)
                | SimpRule::AutoUnfold(_)
                | SimpRule::SetBoundary(_)
                | SimpRule::Discharger(_)
                | SimpRule::LocalAssumption
                | SimpRule::Conditional { .. } => false,
                SimpRule::Global(entry) => {
                    let declaration = entry.proof.as_ref().unwrap_or(&entry.declaration);
                    self.simp_key_cache
                        .lock()
                        .statement(environment, declaration)
                        .proves_directly
                }
                SimpRule::Local(_) | SimpRule::Explicit(_) => !rule.is_cleared_local(),
            };
            if may_prove_directly {
                prove_rules.push(idx);
            }
            if let SimpRule::Explicit(explicit) = rule
                && !explicit.reverse
            {
                if let Some(name) = &explicit.global
                    && let Some(ConstantInfo::Defn(def)) = self.txn.env.find(name)
                    && def.safety == DefinitionSafety::Safe
                {
                    Arc::make_mut(unfold_def_names).insert(name.clone());
                } else if let Syntax::Ident { val, .. } = explicit.syntax
                    && self.txn.lctx.find_by_user_name(val).is_none()
                    && let Some(resolved) = self.resolve_source_name(val)?
                    && let Some(ConstantInfo::Defn(def)) = self.txn.env.find(&resolved)
                    && def.safety == DefinitionSafety::Safe
                {
                    Arc::make_mut(unfold_def_names).insert(resolved);
                }
            }
            if !rule.post() {
                if self.simp_rule_may_unfold(rule)
                    && !matches!(rule, SimpRule::Global(entry) if !self.txn.env.contains(&entry.declaration))
                {
                    match self.simp_unfold_selection_for_rule(rule)? {
                        Some(unfold::Selection::Global(definition)) => {
                            Arc::make_mut(unfold_def_names).insert(definition.base.name.clone());
                            Arc::make_mut(conditional_selections)
                                .definitions
                                .insert(definition.base.name.clone(), definition);
                        }
                        Some(unfold::Selection::Local(id, value)) => {
                            Arc::make_mut(conditional_selections)
                                .locals
                                .insert(id, value);
                        }
                        Some(unfold::Selection::Automatic(_)) | None => {}
                    }
                }
                let key = if let Some(entry) = simp_rule_entry(rule) {
                    self.with_simp_key(&entry, environment, table, SimpKeySide::Rewrite, |key| {
                        key.cloned()
                    })
                } else {
                    None
                };
                Arc::make_mut(pre_theorems).push((idx, key));
                continue;
            }
            if matches!(rule, SimpRule::Arith | SimpRule::Ac | SimpRule::Simprocs(_)) {
                if let SimpRule::Simprocs(set) = rule {
                    *dsimprocs = dsimprocs.union(*set);
                }
                procedure_rules.push(idx);
                continue;
            }
            match rule {
                SimpRule::Decide => {
                    *has_decide = true;
                    continue;
                }
                SimpRule::AutoUnfold(_) => {
                    *has_auto_unfold = true;
                    continue;
                }
                SimpRule::Explicit(explicit) if explicit.preelaborated.is_none() => {
                    if let Some(selection) =
                        self.simp_unfold_selection_for_term(explicit.syntax, explicit.reverse)?
                    {
                        match selection {
                            unfold::Selection::Global(definition) => {
                                Arc::make_mut(unfold_rule_defs)
                                    .insert(idx, definition.base.name.clone());
                                Arc::make_mut(unfold_def_names)
                                    .insert(definition.base.name.clone());
                                Arc::make_mut(conditional_selections)
                                    .definitions
                                    .insert(definition.base.name.clone(), definition);
                            }
                            unfold::Selection::Local(id, value) => {
                                Arc::make_mut(conditional_selections)
                                    .locals
                                    .insert(id, value);
                            }
                            unfold::Selection::Automatic(_) => {}
                        }
                        unfold_rules.push(idx);
                        continue;
                    }
                }
                SimpRule::Global(entry) if entry.proof.is_none() && !entry.reverse => {
                    match self.txn.env.find_defn(&entry.declaration) {
                        Some(def) if def.safety == DefinitionSafety::Safe => {
                            Arc::make_mut(unfold_rule_defs).insert(idx, entry.declaration.clone());
                            Arc::make_mut(unfold_def_names).insert(entry.declaration.clone());
                            Arc::make_mut(conditional_selections)
                                .definitions
                                .insert(def.base.name.clone(), def.clone());
                            unfold_rules.push(idx);
                            continue;
                        }
                        None if !self.txn.env.contains(&entry.declaration) => {
                            undeclared.push(idx);
                            continue;
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
            let key = if let Some(entry) = simp_rule_entry(rule) {
                self.with_simp_key(&entry, environment, table, SimpKeySide::Rewrite, |key| {
                    key.cloned()
                })
            } else if matches!(
                rule,
                SimpRule::Local(_)
                    | SimpRule::Explicit(RewriteRule {
                        global: None,
                        syntax: Syntax::Ident { .. },
                        ..
                    })
                    | SimpRule::Explicit(RewriteRule {
                        preelaborated: Some(_),
                        ..
                    })
            ) {
                self.simp_local_rule_key(rule, table, SimpKeySide::Rewrite)
            } else {
                None
            };
            if rule.is_cleared_local() {
                continue;
            }
            let is_local = matches!(rule, SimpRule::Local(_));
            match key {
                Some(key) => {
                    if is_local {
                        local_locations.insert(idx, LocalRuleLocation::Head(key.head.clone()));
                    }
                    by_head.list(key.head.clone()).push((idx, key));
                }
                None => {
                    if let Some(fvar_id) = self.simp_local_fvar_lhs(rule) {
                        if is_local {
                            local_locations.insert(idx, LocalRuleLocation::FVar(fvar_id.clone()));
                        }
                        by_fvar.entry(fvar_id).or_default().push(idx);
                    } else {
                        if is_local {
                            local_locations.insert(idx, LocalRuleLocation::Unkeyed);
                        }
                        unkeyed.push((
                            idx,
                            self.simp_rule_flexible_arity(rule, table),
                            self.simp_unkeyed_carrier_head(rule)?,
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// Incrementally remove a `SimpRule::Local` slot from `post_index` without
    /// rebuilding the global `@[simp]` index.
    pub(super) fn post_index_remove_local(&self, post_index: &mut PostRuleIndex, idx: usize) {
        if let Some(location) = post_index.local_locations.remove(&idx) {
            match location {
                LocalRuleLocation::Head(head) => {
                    post_index.by_head.list(head).retain(|(i, _)| *i != idx);
                }
                LocalRuleLocation::FVar(fvar_id) => {
                    if let Some(entries) = post_index.by_fvar.get_mut(&fvar_id) {
                        entries.retain(|i| *i != idx);
                        if entries.is_empty() {
                            post_index.by_fvar.remove(&fvar_id);
                        }
                    }
                }
                LocalRuleLocation::Unkeyed => {
                    post_index.unkeyed.retain(|(i, _, _)| *i != idx);
                }
            }
        }
        post_index.prove_rules.retain(|&i| i != idx);
        post_index.local_permutes.remove(&idx);
        post_index.permute = post_index.global_permute || !post_index.local_permutes.is_empty();
        post_index.node_permute =
            post_index.global_has_perm_rule || !post_index.local_permutes.is_empty();
    }

    /// Incrementally re-index a single remapped `SimpRule::Local` slot in
    /// `post_index` (in the current `self.txn.lctx`) without rebuilding the
    /// global `@[simp]` index.
    pub(super) fn post_index_update_local(
        &mut self,
        post_index: &mut PostRuleIndex,
        idx: usize,
        rule: &SimpRule<'_>,
    ) -> Result<(), NatDefinitionElabError> {
        self.post_index_remove_local(post_index, idx);
        if rule.is_cleared_local() {
            return Ok(());
        }
        let prove_pos = post_index.prove_rules.partition_point(|&i| i < idx);
        post_index.prove_rules.insert(prove_pos, idx);
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        match self.simp_local_rule_key(rule, &table, SimpKeySide::Rewrite) {
            Some(key) => {
                let head = key.head.clone();
                let entries = post_index.by_head.list(head.clone());
                let pos = entries.partition_point(|(i, _)| *i < idx);
                entries.insert(pos, (idx, key));
                post_index
                    .local_locations
                    .insert(idx, LocalRuleLocation::Head(head));
            }
            None => {
                if let Some(fvar_id) = self.simp_local_fvar_lhs(rule) {
                    let entries = post_index.by_fvar.entry(fvar_id.clone()).or_default();
                    let pos = entries.partition_point(|i| *i < idx);
                    entries.insert(pos, idx);
                    post_index
                        .local_locations
                        .insert(idx, LocalRuleLocation::FVar(fvar_id));
                } else {
                    let arity = self.simp_rule_flexible_arity(rule, &table);
                    let carrier = self.simp_unkeyed_carrier_head(rule)?;
                    let pos = post_index.unkeyed.partition_point(|(i, _, _)| *i < idx);
                    post_index.unkeyed.insert(pos, (idx, arity, carrier));
                    post_index
                        .local_locations
                        .insert(idx, LocalRuleLocation::Unkeyed);
                }
            }
        }
        if self.simp_rules_have_perm_rule(std::slice::from_ref(rule))? {
            post_index.local_permutes.insert(idx);
        }
        post_index.permute = post_index.global_permute || !post_index.local_permutes.is_empty();
        post_index.node_permute =
            post_index.global_has_perm_rule || !post_index.local_permutes.is_empty();
        Ok(())
    }

    fn simp_pre_may_apply_kind(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        target_index: Option<&SimpTargetIndex>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<PreMayApply, NatDefinitionElabError> {
        let pre_theorem_may_apply = match target_index {
            None => !post_index.pre_theorems.is_empty(),
            Some(index) => post_index
                .pre_theorems
                .iter()
                .any(|(_, key)| key.as_ref().is_none_or(|key| index.admits(key))),
        };
        if pre_theorem_may_apply {
            return Ok(PreMayApply::Full);
        }
        for &(ite, dite) in &post_index.conditionals {
            if self.simp_target_may_contain_conditional_cached(
                target,
                rules,
                Some(post_index),
                ite,
                dite,
                no_match.as_deref_mut(),
            )? {
                return Ok(PreMayApply::ConditionalOnly);
            }
        }
        Ok(PreMayApply::None)
    }

    fn simp_pre_may_apply(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        target_index: Option<&SimpTargetIndex>,
    ) -> Result<bool, NatDefinitionElabError> {
        Ok(
            self.simp_pre_may_apply_kind(target, rules, post_index, target_index, None)?
                != PreMayApply::None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_pre_goal_step(
        &mut self,
        goal: &ProofGoal,
        target: &Expr,
        rules: &[SimpRule<'_>],
        premise_rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        pre_index: Option<&SimpTargetIndex>,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<Option<SimpTargetStep>, NatDefinitionElabError> {
        let premise_index = post_index.filter(|pi| pi.groups.len() == premise_rules.len());
        let pre_kind = match post_index {
            Some(pi) => {
                self.simp_pre_may_apply_kind(target, rules, pi, pre_index, no_match.as_deref_mut())?
            }
            None => PreMayApply::Full,
        };
        match pre_kind {
            PreMayApply::None => Ok(None),
            PreMayApply::ConditionalOnly => {
                let pi = post_index.expect("ConditionalOnly requires post_index");
                for &idx in &pi.conditional_rules {
                    let rule = &rules[idx];
                    self.tick()?;
                    let mut trial = Box::new(self.rewrite_trial());
                    let hit = trial.simp_step_indexed(
                        goal,
                        rule,
                        premise_rules,
                        None,
                        false,
                        premise_index,
                        no_match.as_deref_mut(),
                    );
                    self.charge_rewrite_trial(&trial);
                    if let Some((step, _)) = hit? {
                        let spent = self.txn.budget.heartbeats_consumed;
                        *self = *trial;
                        self.txn.budget.heartbeats_consumed = spent;
                        return Ok(Some((idx, step)));
                    }
                }
                Ok(None)
            }
            PreMayApply::Full => self.simp_pre_rewrite_indexed(
                rules,
                post_index,
                pre_index,
                target,
                no_match,
                |this, rule, nm| {
                    let nm = if this.simp_reach_limit.is_none() {
                        nm
                    } else {
                        None
                    };
                    this.simp_step_indexed(
                        goal,
                        rule,
                        premise_rules,
                        None,
                        false,
                        premise_index,
                        nm,
                    )
                },
            ),
        }
    }

    /// Node-first post-order dispatch over closed visited nodes of `expr`,
    /// mirroring Lean 4's `DiscrTree` traversal in `Simp/Main.lean`. Shared
    /// between top-level goals and opened binder bodies.
    pub(super) fn simp_post_node_first_expr(
        &mut self,
        expr: &Expr,
        rules: &[SimpRule<'_>],
        premise_rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        permute: bool,
    ) -> Result<NodeFirstExpr, NatDefinitionElabError> {
        self.simp_post_node_first_expr_cached(
            expr,
            rules,
            premise_rules,
            post_index,
            permute,
            None,
            0,
            None,
            false,
        )
    }

    fn simp_can_cache_no_match(
        &mut self,
        lctx: &LocalContext,
        rules: &[SimpRule<'_>],
    ) -> Result<bool, NatDefinitionElabError> {
        if self.simp_single_pass || self.simp_reach_limit.is_some() {
            return Ok(false);
        }
        if rules.iter().any(|rule| {
            matches!(
                rule,
                SimpRule::Explicit(explicit)
                    if explicit.preelaborated.as_ref().is_some_and(|pre| {
                        pre.term.value.has_expr_mvar()
                            || pre.term.type_.has_expr_mvar()
                            || pre.term.value.has_level_mvar()
                            || pre.term.type_.has_level_mvar()
                    })
            )
        }) {
            return Ok(false);
        }
        let saved_lctx = self.txn.lctx.clone();
        self.txn.lctx = lctx.clone();
        let ok = (|| -> Result<bool, NatDefinitionElabError> {
            for decl in lctx.decls() {
                let ty = self.instantiate(&decl.type_)?;
                if ty.has_expr_mvar() || ty.has_level_mvar() {
                    return Ok(false);
                }
                if let Some(v) = &decl.value {
                    let val = self.instantiate(v)?;
                    if val.has_expr_mvar() || val.has_level_mvar() {
                        let is_prop = match self.known_type(&ty)? {
                            Some(sort) => matches!(
                                self.whnf(&sort)?.node(),
                                ExprNode::Sort { level } if level.normalize().is_zero()
                            ),
                            None => false,
                        };
                        if !is_prop {
                            return Ok(false);
                        }
                    }
                }
            }
            Ok(true)
        })();
        self.txn.lctx = saved_lctx;
        ok
    }

    /// Like [`Self::simp_post_node_first_expr`], reusing a per-call set of closed
    /// subterms already proven to match no rule in `post_index` under the fixed
    /// local context and exact opened-binder scope `scope_id` (avoiding
    /// O(steps × nodes) re-matching of unchanged subtrees, including beneath
    /// nested `∀`/`fun` binders).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn simp_post_node_first_expr_cached(
        &mut self,
        expr: &Expr,
        rules: &[SimpRule<'_>],
        premise_rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        permute: bool,
        mut no_match: Option<&mut SimpNoMatchCache>,
        scope_id: usize,
        fixed_point_nodes: Option<&HashSet<Expr>>,
        enter_binders: bool,
    ) -> Result<NodeFirstExpr, NatDefinitionElabError> {
        if expr.has_expr_mvar() || expr.has_level_mvar() {
            return Ok(NodeFirstExpr::FallbackFull);
        }
        let permute = permute && post_index.node_permute;
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let mut pending = vec![(expr, false, false, false)];
        let mut visited = FastSet::default();
        let mut root_apps: FastMap<Name, Vec<Vec<SimpArgKey>>> = FastMap::default();
        let mut candidates: Vec<(usize, Option<&SimpKey>)> = Vec::new();
        let mut position = 0usize;
        let try_dsimprocs = !post_index.dsimprocs.is_empty() && self.simp_reach_limit.is_none();
        while let Some((term, exit, prefix_only, dsimp_only)) = pending.pop() {
            self.tick()?;
            if !exit {
                if !visited.insert((term.allocation_identity(), prefix_only, dsimp_only)) {
                    continue;
                }
                if !term.has_loose_bvars()
                    && fixed_point_nodes.is_some_and(|frozen| frozen.contains(term))
                {
                    continue;
                }
                if !dsimp_only
                    && let Some(cache) = no_match.as_deref()
                    && cache.contains(scope_id, term, prefix_only)
                {
                    continue;
                }
                pending.push((term, true, prefix_only, dsimp_only));
                if dsimp_only {
                    for (child, _) in self
                        .simp_procedure_children(term, simproc::Visit::Dsimp)
                        .into_iter()
                        .rev()
                    {
                        if matches!(
                            child.node(),
                            ExprNode::App { .. }
                                | ExprNode::LetE { .. }
                                | ExprNode::MData { .. }
                                | ExprNode::Proj { .. }
                        ) {
                            pending.push((child, false, false, true));
                        }
                    }
                    continue;
                }
                if !prefix_only {
                    if matches!(term.node(), ExprNode::App { .. }) {
                        let mut head = term;
                        let mut spine = Vec::new();
                        while let ExprNode::App { f, a } = head.node() {
                            spine.push((head, a));
                            head = f;
                        }
                        let forward_args: Vec<&Expr> =
                            spine.iter().rev().map(|(_, a)| *a).collect();
                        let visit = self
                            .simp_application_argument_kinds(head, &forward_args)
                            .unwrap_or_else(|| vec![true; spine.len()]);
                        let dsimp_mask = if try_dsimprocs
                            && self.simp_dsimp
                            && forward_args.iter().enumerate().any(|(i, a)| {
                                !visit[i]
                                    && matches!(
                                        a.node(),
                                        ExprNode::App { .. }
                                            | ExprNode::LetE { .. }
                                            | ExprNode::MData { .. }
                                            | ExprNode::Proj { .. }
                                    )
                            }) {
                            Some(self.simp_procedure_app_dsimp_mask(head, &forward_args, &visit))
                        } else {
                            None
                        };
                        for (index, (prefix, argument)) in spine.iter().enumerate() {
                            if index != 0 {
                                pending.push((prefix, false, true, false));
                            }
                            let arg_pos = spine.len() - 1 - index;
                            if visit[arg_pos] {
                                pending.push((argument, false, false, false));
                            } else if dsimp_mask.as_ref().is_some_and(|m| m[arg_pos])
                                && matches!(
                                    argument.node(),
                                    ExprNode::App { .. }
                                        | ExprNode::LetE { .. }
                                        | ExprNode::MData { .. }
                                        | ExprNode::Proj { .. }
                                )
                            {
                                pending.push((argument, false, false, true));
                            }
                        }
                        pending.push((head, false, false, false));
                    } else if let ExprNode::LetE {
                        type_,
                        value,
                        body,
                        non_dep: true,
                        ..
                    } = term.node()
                    {
                        // Mirror Lean 4's `simpImpl` (`Simp/Main.lean:717`: `if (← isProof e) then return`):
                        // never simplify the proof value of a `Prop`-typed `have` binding.
                        pending.push((body, false, false, false));
                        if !self.simp_known_proposition(type_)? {
                            pending.push((value, false, false, false));
                        }
                    } else if enter_binders
                        && matches!(
                            term.node(),
                            ExprNode::Lam { body, .. } if body.has_loose_bvars()
                        )
                        && self.txn.env.contains(&Name::from_components(["funext"]))
                    {
                        // `simp_post_node_first_single_binder` opens this lambda
                        // and traverses its opened body once; skip pre-traversing
                        // raw loose-bvar subtrees to avoid O(depth^2) walks on
                        // deeply nested lambdas.
                    } else {
                        pending.extend(
                            self.simp_visited_children(term)
                                .into_iter()
                                .rev()
                                .map(|child| (child, false, false, false)),
                        );
                    }
                }
                continue;
            }
            if dsimp_only {
                if !term.has_loose_bvars()
                    && let Some(evidence) =
                        self.dsimp_procedure_evidence_at(term, post_index.dsimprocs)?
                {
                    return Ok(NodeFirstExpr::Matched(evidence, term.clone(), false, None));
                }
                continue;
            }
            position += 1;
            if term.has_loose_bvars() {
                continue;
            }
            if fixed_point_nodes.is_some_and(|frozen| frozen.contains(term)) {
                continue;
            }
            if enter_binders && !prefix_only {
                if matches!(
                    term.node(),
                    ExprNode::Lam { body, .. }
                        | ExprNode::ForallE { body, .. }
                        | ExprNode::LetE {
                            non_dep: true,
                            body,
                            ..
                        } if body.has_loose_bvars()
                ) {
                    match self.simp_post_node_first_single_binder(
                        term,
                        rules,
                        premise_rules,
                        post_index,
                        permute,
                        no_match.as_deref_mut(),
                        scope_id,
                        fixed_point_nodes,
                    )? {
                        NodeFirstExpr::NoClosedMatch => {}
                        hit => return Ok(hit),
                    }
                } else if matches!(term.node(), ExprNode::App { .. }) {
                    match self.simp_post_node_first_exists_prop_domain(
                        term,
                        rules,
                        premise_rules,
                        post_index,
                        permute,
                        no_match.as_deref_mut(),
                        scope_id,
                        fixed_point_nodes,
                    )? {
                        NodeFirstExpr::NoClosedMatch => {}
                        hit => return Ok(hit),
                    }
                }
            }
            root_apps.clear();
            if !self.simp_root_index_into(term, &table, &mut root_apps)? {
                return Ok(NodeFirstExpr::FallbackFull);
            }
            candidates.clear();
            let mut term_carrier: Option<Option<RigidTypeHead>> = None;
            for &(rule_idx, min_arity, ref carrier_head) in &post_index.unkeyed {
                if min_arity > 0
                    && simp_rigid_app_arity(&self.txn.env, &table, &self.txn.lctx, term, min_arity)
                        .is_some_and(|arity| arity < min_arity)
                {
                    continue;
                }
                if let Some(expected) = carrier_head {
                    let actual = match &term_carrier {
                        Some(cached) => cached.as_ref(),
                        None => {
                            let computed = self.rigid_rewrite_constant_result(term)?;
                            term_carrier.insert(computed).as_ref()
                        }
                    };
                    if actual.is_some_and(|head| head != expected) {
                        continue;
                    }
                }
                candidates.push((rule_idx, None));
            }
            if !post_index.by_fvar.is_empty() {
                match simp_term_fvar_match_kind(&self.txn.env, &table, &self.txn.lctx, term) {
                    FVarMatchKind::Exact(id) => {
                        if let Some(bucket) = post_index.by_fvar.get(id) {
                            for &rule_idx in bucket {
                                candidates.push((rule_idx, None));
                            }
                        }
                    }
                    FVarMatchKind::None => {}
                    FVarMatchKind::Any => {
                        for bucket in post_index.by_fvar.values() {
                            for &rule_idx in bucket {
                                candidates.push((rule_idx, None));
                            }
                        }
                    }
                }
            }
            for (head, applications) in &root_apps {
                let by_head = &post_index.by_head;
                by_head.matching(head, applications, |rule_idx, key| {
                    candidates.push((rule_idx, Some(key)));
                });
            }
            if candidates.is_empty() {
                if let Some(cache) = no_match.as_deref_mut() {
                    cache.insert(scope_id, term.clone(), prefix_only);
                }
                continue;
            }
            if candidates.len() > 1 {
                // Order candidates ahead of time by Lean 4's `rewrite?` / `DiscrTree`
                // precedence: earlier theorem set, higher priority, wildcard-first
                // key path (so e.g. `Nat.mul_add` precedes `Nat.add_mul` on
                // `(b + 1) * (k + 1)`), then rule index. When `!permute`, the very
                // first matching candidate wins immediately with zero wasted trials.
                let priority_of = |idx: usize| match &rules[idx] {
                    SimpRule::Global(entry) => entry.priority,
                    _ => 1000,
                };
                candidates.sort_unstable_by(|&(a_idx, a_key), &(b_idx, b_key)| {
                    post_index.groups[a_idx]
                        .cmp(&post_index.groups[b_idx])
                        .then_with(|| priority_of(b_idx).cmp(&priority_of(a_idx)))
                        .then_with(|| match (a_key, b_key) {
                            (Some(ak), Some(bk)) => ak.discr_cmp(bk),
                            (Some(_), None) => std::cmp::Ordering::Less,
                            (None, Some(_)) => std::cmp::Ordering::Greater,
                            (None, None) => std::cmp::Ordering::Equal,
                        })
                        .then_with(|| a_idx.cmp(&b_idx))
                });
                candidates.dedup_by_key(|(idx, _)| *idx);
            }
            type ChosenNodeMatch = (
                Box<Context>,
                usize,
                usize,
                u32,
                (Typed, Expr, bool),
                SimpPlace,
            );
            let mut chosen: Option<ChosenNodeMatch> = None;
            let mut cached_registry: Option<Arc<crate::instances::InstanceRegistry>> = None;
            for &(rule_idx, cand_key) in &candidates {
                let rule = &rules[rule_idx];
                if rule.is_cleared_local()
                    || matches!(
                        rule,
                        SimpRule::Local(id) if self.simp_excluded_local.as_ref() == Some(id)
                    )
                {
                    continue;
                }
                let rule_group = post_index.groups[rule_idx];
                let rule_priority = match rule {
                    SimpRule::Global(entry) => entry.priority,
                    _ => 1000,
                };
                if let Some((_, chosen_idx, chosen_group, chosen_priority, _, chosen_place)) =
                    &chosen
                {
                    if rule_group > *chosen_group {
                        break;
                    }
                    if rule_group == *chosen_group && rule_priority < *chosen_priority {
                        break;
                    }
                    if rule_group == *chosen_group
                        && rule_priority == *chosen_priority
                        && let (Some(cp), Some(ak)) = (&chosen_place.pattern, cand_key)
                        && (rule_idx > *chosen_idx || !ak.unfolded_head)
                    {
                        let registry = match &cached_registry {
                            Some(reg) => reg,
                            None => cached_registry.insert(self.instance_registry()?),
                        };
                        if simp_key_strictly_after_pattern(
                            &self.txn.env,
                            registry,
                            cp,
                            ak,
                            rule_idx > *chosen_idx,
                        ) {
                            continue;
                        }
                    }
                }
                if !self.simp_rule_may_rewrite_at_root(rule, term)? {
                    continue;
                }
                self.tick()?;
                let mut trial = Box::new(self.rewrite_trial());
                let matched = (|| {
                    let rule_term = trial.selected_simp_term(rule)?;
                    let failed_discharges =
                        no_match.as_deref_mut().map(|cache| FailedDischargeCache {
                            failed_discharges: &mut cache.failed_discharges,
                            no_match_entries: &cache.entries,
                            scope: scope_id,
                        });
                    let Some(found) = trial.instantiate_simp_rule_at_node(
                        rule_term,
                        term,
                        rule.reverse(),
                        premise_rules,
                        (!premise_rules.is_empty()).then_some(post_index),
                        failed_discharges,
                    )?
                    else {
                        return Ok(None);
                    };
                    assert!(
                        found.premises.is_empty(),
                        "simp discharges its own premises"
                    );
                    let place = SimpPlace {
                        reach: SimpReach::Node(position),
                        pattern: found.pattern,
                    };
                    Ok(Some((
                        (found.rule, found.occurrence, rule.reverse()),
                        place,
                    )))
                })();
                self.charge_rewrite_trial(&trial);
                let Some((hit, place)) = matched? else {
                    continue;
                };
                if !permute {
                    let spent = self.txn.budget.heartbeats_consumed;
                    *self = *trial;
                    self.txn.budget.heartbeats_consumed = spent;
                    return Ok(NodeFirstExpr::Matched(hit.0, hit.1, hit.2, Some(rule_idx)));
                }
                let earlier = match &chosen {
                    None => true,
                    Some((_, chosen_idx, chosen_group, _, _, chosen_place)) => {
                        let result = trial.simp_place_precedes(
                            rules,
                            rule_idx,
                            &place,
                            *chosen_idx,
                            chosen_place,
                            (rule_group, *chosen_group),
                        );
                        self.charge_rewrite_trial(&trial);
                        result?
                    }
                };
                if earlier {
                    chosen = Some((trial, rule_idx, rule_group, rule_priority, hit, place));
                }
            }
            if let Some((winner, chosen_idx, _, _, (evidence, occurrence, reverse), _)) = chosen {
                let spent = self.txn.budget.heartbeats_consumed;
                *self = *winner;
                self.txn.budget.heartbeats_consumed = spent;
                return Ok(NodeFirstExpr::Matched(
                    evidence,
                    occurrence,
                    reverse,
                    Some(chosen_idx),
                ));
            }
            if !prefix_only
                && try_dsimprocs
                && let Some(evidence) =
                    self.dsimp_procedure_evidence_at(term, post_index.dsimprocs)?
            {
                return Ok(NodeFirstExpr::Matched(evidence, term.clone(), false, None));
            }
            if let Some(cache) = no_match.as_deref_mut() {
                cache.insert(scope_id, term.clone(), prefix_only);
            }
        }
        Ok(NodeFirstExpr::NoClosedMatch)
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_try_unfold_rule_step(
        &mut self,
        goal: &ProofGoal,
        target: &Expr,
        idx: usize,
        rules: &[SimpRule<'_>],
        premise_rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        target_index: Option<&SimpTargetIndex>,
        mut no_match: Option<&mut SimpNoMatchCache>,
        fixed_point_nodes: Option<&HashSet<Expr>>,
    ) -> Result<Option<NodeFirstStep>, NatDefinitionElabError> {
        let rule = &rules[idx];
        // Expanding a definition can hide the left side of a higher
        // priority rewrite under a stuck recursor. Try any earlier
        // same-head theorems (such as the definition's own pattern
        // equations) directly before unfolding, rather than demoting both
        // below post-order child rewrites (which would rewrite e.g.
        // `Int.negSucc n` inside `Int.not (Int.negSucc n)` before `Int.not`
        // reduces, diverging from Lean 4's `visitPreContinue`).
        let unfold_head = post_index
            .unfold_rule_defs
            .get(&idx)
            .cloned()
            .or_else(|| simp_rule_entry(rule).map(|entry| entry.declaration.clone()));
        if let Some(head) = unfold_head {
            let theorems = post_index.by_head.rules(&head);
            let mut earlier: Vec<(usize, &SimpKey)> = theorems.filter(|(i, _)| *i < idx).collect();
            if !earlier.is_empty() {
                if fixed_point_nodes.is_some_and(|frozen| !frozen.is_empty()) {
                    return Ok(Some(NodeFirstStep::FallbackFull));
                }
                if earlier.len() > 1 {
                    let priority_of = |i: usize| match &rules[i] {
                        SimpRule::Global(entry) => entry.priority,
                        _ => 1000,
                    };
                    earlier.sort_unstable_by(|&(a_idx, a_key), &(b_idx, b_key)| {
                        post_index.groups[a_idx]
                            .cmp(&post_index.groups[b_idx])
                            .then_with(|| priority_of(b_idx).cmp(&priority_of(a_idx)))
                            .then_with(|| a_key.discr_cmp(b_key))
                            .then_with(|| a_idx.cmp(&b_idx))
                    });
                    earlier.dedup_by_key(|(i, _)| *i);
                }
                for (rule_idx, _) in earlier {
                    let earlier_rule = &rules[rule_idx];
                    if !self.simp_rule_admitted(earlier_rule, target_index, SimpKeySide::Rewrite)
                        || self.simp_definition_absent(earlier_rule, target_index)
                    {
                        continue;
                    }
                    self.tick()?;
                    let mut trial = Box::new(self.rewrite_trial());
                    let premise_index =
                        (post_index.groups.len() == premise_rules.len()).then_some(post_index);
                    let hit = trial.simp_step_indexed(
                        goal,
                        earlier_rule,
                        premise_rules,
                        target_index,
                        false,
                        premise_index,
                        no_match.as_deref_mut(),
                    );
                    self.charge_rewrite_trial(&trial);
                    if let Some(((next_goal, child), _)) = hit? {
                        let spent = self.txn.budget.heartbeats_consumed;
                        *self = *trial;
                        self.txn.budget.heartbeats_consumed = spent;
                        if let Some(tag) = self.goal_tags.get(&goal.id).cloned() {
                            self.goal_tags.entry(next_goal.id.clone()).or_insert(tag);
                        }
                        return Ok(Some(NodeFirstStep::Matched(next_goal, child, None)));
                    }
                }
            }
        }
        if !self.simp_rule_may_rewrite(rule, target)? {
            return Ok(None);
        }
        match self.unfold_simp_rule(rule, target)? {
            UnfoldResult::Changed(next_target) => {
                let (child, next_goal) = self.proof_goal(next_target)?;
                if let Some(tag) = self.goal_tags.get(&goal.id).cloned() {
                    self.goal_tags.insert(next_goal.id.clone(), tag);
                }
                Ok(Some(NodeFirstStep::Matched(next_goal, child, None)))
            }
            UnfoldResult::Unchanged | UnfoldResult::NotDefinition => Ok(None),
        }
    }

    /// Rewrite the first match anywhere in `target`, beneath binders included.
    /// The ordinary walk enters lambdas through `funext`; before that theorem is
    /// declared, extensionality is derived from quotients instead.
    #[expect(
        clippy::too_many_arguments,
        reason = "the walk's inputs, as in `simp_post_node_first_expr_cached`"
    )]
    pub(super) fn simp_post_node_first_root(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        premise_rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        permute: bool,
        no_match: Option<&mut SimpNoMatchCache>,
        fixed_point_nodes: Option<&HashSet<Expr>>,
    ) -> Result<NodeFirstExpr, NatDefinitionElabError> {
        let before = (!self.txn.env.contains(&Name::from_components(["funext"])))
            .then(|| self.rewrite_trial());
        let hit = self.simp_post_node_first_expr_cached(
            target,
            rules,
            premise_rules,
            post_index,
            permute,
            no_match,
            0,
            fixed_point_nodes,
            true,
        )?;
        match (hit, before) {
            (NodeFirstExpr::NoClosedMatch, Some(before)) => {
                self.restore_simp_trial(before);
                self.simp_post_node_first_binder(target, rules, premise_rules, post_index, permute)
            }
            (hit, _) => Ok(hit),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_post_node_first_step(
        &mut self,
        goal: &ProofGoal,
        target: &Expr,
        rules: &[SimpRule<'_>],
        premise_rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        target_index: Option<&SimpTargetIndex>,
        permute: bool,
        mut no_match: Option<&mut SimpNoMatchCache>,
        fixed_point_nodes: Option<&HashSet<Expr>>,
    ) -> Result<NodeFirstStep, NatDefinitionElabError> {
        if post_index.has_auto_unfold || target.has_expr_mvar() || target.has_level_mvar() {
            return Ok(NodeFirstStep::FallbackFull);
        }
        if post_index.has_decide
            && let Some((evidence, occurrence)) = self.simp_decide_evidence(target)?
        {
            match self.rewrite_transport(goal, evidence, &occurrence, false, false) {
                Ok((next_goal, value)) => {
                    return Ok(NodeFirstStep::Matched(next_goal, value, None));
                }
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                    TacticError::RewriteNoMatch,
                ))) => {}
                Err(error) => return Err(error),
            }
        }
        let mut prematched_domain: Option<(Box<Context>, NodeFirstExpr)> = None;
        let active_unfolds: Vec<usize> = post_index
            .unfold_rules
            .iter()
            .copied()
            .filter(|&idx| {
                !post_index.unfold_rule_absent(idx, target_index)
                    && !self.simp_definition_absent(&rules[idx], target_index)
            })
            .collect();
        if !active_unfolds.is_empty() {
            // Mirror Lean 4's `simpArrow` (`Simp/Main.lean:345-380`) on chains of
            // non-dependent propositional arrows `P₀ → P₁ → ... → Q`: simplify each
            // antecedent `Pᵢ` (including any `unfold_rules` present in `Pᵢ`, and
            // collapsing `False → _` / `True → _` via `false_implies`/`true_implies`)
            // before unfolding definitions that occur only in the consequent `Q`.
            let mut tried_unfolds: HashSet<usize> = HashSet::new();
            let mut cursor = target;
            while let ExprNode::ForallE {
                binder_type: domain,
                body,
                ..
            } = cursor.node()
            {
                if body.has_loose_bvars() || !self.simp_known_proposition(domain)? {
                    break;
                }
                let domain_index = self.simp_visited_target_index(domain)?;
                for &idx in &active_unfolds {
                    if !tried_unfolds.contains(&idx)
                        && !post_index.unfold_rule_absent(idx, domain_index.as_ref())
                        && !self.simp_definition_absent(&rules[idx], domain_index.as_ref())
                    {
                        tried_unfolds.insert(idx);
                        if let Some(step) = self.simp_try_unfold_rule_step(
                            goal,
                            target,
                            idx,
                            rules,
                            premise_rules,
                            post_index,
                            target_index,
                            no_match.as_deref_mut(),
                            fixed_point_nodes,
                        )? {
                            return Ok(step);
                        }
                    }
                }
                // Only check whether `domain` simplifies ahead of body-only unfolds if
                // there is actually a remaining unfold rule not yet tried.
                if tried_unfolds.len() == active_unfolds.len() {
                    break;
                }
                if let ExprNode::Const { name, levels } = domain.node()
                    && levels.is_empty()
                    && (*name == Name::from_components(["False"])
                        || *name == Name::from_components(["True"]))
                {
                    // Match only dedicated `False → ?p` / `True → ?p` rules (such as
                    // `false_implies` and `true_implies`), never general `[Any, Any]`
                    // conditional arrow rules whose premise discharge could traverse
                    // the dead consequent `body`.
                    for (rule_idx, key) in post_index.by_head.rules(&simp_arrow_key()) {
                        if key.arity != 2
                            || !matches!(key.args.first(), Some(SimpArgKey::Const(head)) if head == name)
                            || key.args.get(1).is_some_and(|arg| *arg != SimpArgKey::Any)
                        {
                            continue;
                        }
                        let rule = &rules[rule_idx];
                        if rule.is_cleared_local()
                            || !self.simp_rule_may_rewrite_at_root(rule, cursor)?
                        {
                            continue;
                        }
                        let mut trial = Box::new(self.rewrite_trial());
                        let matched =
                            (|| -> Result<Option<NodeFirstExpr>, NatDefinitionElabError> {
                                let rule_term = trial.selected_simp_term(rule)?;
                                let Some(found) = trial.instantiate_simp_rule_at_node(
                                    rule_term,
                                    cursor,
                                    rule.reverse(),
                                    premise_rules,
                                    (!premise_rules.is_empty()).then_some(post_index),
                                    None,
                                )?
                                else {
                                    return Ok(None);
                                };
                                Ok(Some(NodeFirstExpr::Matched(
                                    found.rule,
                                    found.occurrence,
                                    rule.reverse(),
                                    Some(rule_idx),
                                )))
                            })();
                        self.charge_rewrite_trial(&trial);
                        if let Some(hit) = matched? {
                            prematched_domain = Some((trial, hit));
                            break;
                        }
                    }
                    if prematched_domain.is_some() {
                        break;
                    }
                }
                let mut trial = Box::new(self.rewrite_trial());
                let domain_hit = trial.simp_post_node_first_expr_cached(
                    domain,
                    rules,
                    premise_rules,
                    post_index,
                    permute,
                    no_match.as_deref_mut(),
                    0,
                    fixed_point_nodes,
                    true,
                );
                self.charge_rewrite_trial(&trial);
                match domain_hit? {
                    hit @ NodeFirstExpr::Matched(..) => {
                        prematched_domain = Some((trial, hit));
                        break;
                    }
                    NodeFirstExpr::NoClosedMatch => {
                        cursor = body;
                    }
                    NodeFirstExpr::FallbackFull => {
                        break;
                    }
                }
            }
            if prematched_domain.is_none() {
                for &idx in &active_unfolds {
                    if tried_unfolds.contains(&idx) {
                        continue;
                    }
                    if let Some(step) = self.simp_try_unfold_rule_step(
                        goal,
                        target,
                        idx,
                        rules,
                        premise_rules,
                        post_index,
                        target_index,
                        no_match.as_deref_mut(),
                        fixed_point_nodes,
                    )? {
                        return Ok(step);
                    }
                }
            }
        }
        let (mut trial, hit) = match prematched_domain {
            Some((trial, hit)) => (trial, Ok(hit)),
            None => {
                let mut trial = Box::new(self.rewrite_trial());
                let hit = trial.simp_post_node_first_root(
                    target,
                    rules,
                    premise_rules,
                    post_index,
                    permute,
                    no_match.as_deref_mut(),
                    fixed_point_nodes,
                );
                self.charge_rewrite_trial(&trial);
                (trial, hit)
            }
        };
        match hit? {
            NodeFirstExpr::Matched(evidence, occurrence, reverse, rule_idx) => {
                let replacement = trial
                    .whnf(&evidence.type_)
                    .ok()
                    .and_then(|ty| equality_target(&ty))
                    .and_then(|(_, _, from, to)| {
                        trial.instantiate(if reverse { &from } else { &to }).ok()
                    });
                // A bottom-up `dsimproc` rewrite (`rule_idx.is_none()` with `Eq.refl`)
                // is definitional and can replace occurrences in dependent positions
                // without an `Eq.rec` transport proof.
                if rule_idx.is_none()
                    && !reverse
                    && is_eq_refl_app(&evidence.value)
                    && let Some(ref repl) = replacement
                {
                    let next_target = trial.simp_procedure_replace(target, &occurrence, repl)?;
                    if !trial.rewrite_same(target, &next_target)? {
                        let (value, next_goal) = trial.proof_goal(next_target)?;
                        self.charge_rewrite_trial(&trial);
                        let spent = self.txn.budget.heartbeats_consumed;
                        *self = *trial;
                        self.txn.budget.heartbeats_consumed = spent;
                        if let Some(tag) = self.goal_tags.get(&goal.id).cloned() {
                            self.goal_tags.entry(next_goal.id.clone()).or_insert(tag);
                        }
                        return Ok(NodeFirstStep::Matched(
                            next_goal,
                            value,
                            Some((occurrence, repl.clone())),
                        ));
                    }
                }
                match trial.rewrite_transport(goal, evidence.clone(), &occurrence, reverse, false) {
                    Ok((next_goal, value)) => {
                        self.charge_rewrite_trial(&trial);
                        let spent = self.txn.budget.heartbeats_consumed;
                        *self = *trial;
                        self.txn.budget.heartbeats_consumed = spent;
                        let step_rewrite = replacement.map(|result| (occurrence, result));
                        Ok(NodeFirstStep::Matched(next_goal, value, step_rewrite))
                    }
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::RewriteNoMatch,
                    ))) => {
                        // When `occurrence` lies in a dependent position such as `@decide p inst`
                        // or `@ite α c inst t e`, plain `Eq.rec` transport cannot rewrite it
                        // directly. Lift the already-found equality through `@[congr]` / `decide`
                        // congruence before falling back to a full linear scan of all rules.
                        if trial.has_any_congr_theorems() {
                            let mut congr_trial = Box::new(trial.rewrite_trial());
                            let lifted =
                                (|| -> Result<Option<(ProofGoal, Expr)>, NatDefinitionElabError> {
                                    if let Some(eq_rule) =
                                        congr_trial.orient_congr_eq_rule(evidence, reverse)?
                                        && let Some(step) = congr_trial
                                            .simp_congr_theorem_with_eq_rule(
                                                goal,
                                                &occurrence,
                                                &eq_rule,
                                            )?
                                    {
                                        return Ok(Some(step));
                                    }
                                    congr_trial.simp_congr_theorem_goal_step(
                                        goal,
                                        rules,
                                        Some(post_index),
                                        no_match,
                                    )
                                })();
                            trial.charge_rewrite_trial(&congr_trial);
                            match lifted {
                                Ok(Some((next_goal, value))) => {
                                    self.charge_rewrite_trial(&trial);
                                    let spent = self.txn.budget.heartbeats_consumed;
                                    *self = *congr_trial;
                                    self.txn.budget.heartbeats_consumed = spent;
                                    return Ok(NodeFirstStep::Matched(next_goal, value, None));
                                }
                                Ok(None) => {}
                                Err(error) => {
                                    self.charge_rewrite_trial(&trial);
                                    return Err(error);
                                }
                            }
                        }
                        self.charge_rewrite_trial(&trial);
                        Ok(NodeFirstStep::FallbackFull)
                    }
                    Err(error) => {
                        self.charge_rewrite_trial(&trial);
                        Err(error)
                    }
                }
            }
            NodeFirstExpr::FallbackFull => Ok(NodeFirstStep::FallbackFull),
            NodeFirstExpr::NoClosedMatch => Ok(NodeFirstStep::NoTheoremMatch),
        }
    }

    fn rewrite_simp_premise(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
        mut caller_failed_discharges: Option<FailedDischargeCache<'_>>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let (root, mut goal) = self.proof_goal(target.clone())?;
        let mut parents = Vec::new();
        let mut history = vec![target.clone()];
        let mut step_rewrites: Vec<Option<(Expr, Expr)>> = Vec::new();
        let mut fixed_point_nodes: HashSet<Expr> = HashSet::new();
        let permute = match post_index {
            Some(pi) => pi.permute,
            None => self.simp_rules_permute(rules)?,
        };
        // When invoked from a caller `SimpNoMatchCache` under the same local
        // context (`caller.scope`), skip re-running `simp_can_cache_no_match`
        // over all rules and seed `entries` with a read-only copy of the caller's
        // proven no-match subterms for `caller.scope` (mapped to root scope `0`,
        // never writing depth-1/2 misses back to the caller). Also carry
        // `failed_discharges` in and out for both `scope == 0` and opened-binder
        // scopes (`scope > 0`).
        let mut no_match = if caller_failed_discharges.is_some() {
            Some(SimpNoMatchCache::default())
        } else {
            self.simp_can_cache_no_match(&goal.lctx, rules)?
                .then(SimpNoMatchCache::default)
        };
        let mut swapped_failed = false;
        let mut copied_binder_scope: Option<usize> = None;
        if let (Some(cache), Some(caller)) = (no_match.as_mut(), caller_failed_discharges.as_mut())
        {
            let caller_scope = caller.scope;
            for &(entry_scope, ref expr, prefix_only) in caller.no_match_entries {
                if entry_scope == caller_scope && cache.entries.len() < 4096 {
                    cache.entries.insert((0, expr.clone(), prefix_only));
                }
            }
            if caller_scope == 0 {
                std::mem::swap(&mut cache.failed_discharges, caller.failed_discharges);
                swapped_failed = true;
            } else {
                for (&(entry_scope, ref expr), &depth) in caller.failed_discharges.iter() {
                    if entry_scope == caller_scope && cache.failed_discharges.len() < 4096 {
                        cache.failed_discharges.insert((0, expr.clone()), depth);
                    }
                }
                copied_binder_scope = Some(caller_scope);
            }
        }
        let inner_premises: &[SimpRule<'_>] = if self.simp_premise_depth < 2 {
            rules
        } else {
            &[]
        };
        let mut cached_lctx_len = goal.lctx.len();
        let result = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
            loop {
                self.tick()?;
                self.txn.lctx = goal.lctx.clone();
                if goal.lctx.len() != cached_lctx_len {
                    if let (Some(cache), Some(caller)) =
                        (no_match.as_mut(), caller_failed_discharges.as_mut())
                    {
                        if swapped_failed && caller.scope == 0 {
                            std::mem::swap(&mut cache.failed_discharges, caller.failed_discharges);
                            swapped_failed = false;
                        } else if let Some(scope) = copied_binder_scope.take() {
                            for (&(entry_scope, ref expr), &depth) in &cache.failed_discharges {
                                if entry_scope == 0 {
                                    let key = (scope, expr.clone());
                                    if let Some(prev) = caller.failed_discharges.get_mut(&key) {
                                        if depth < *prev {
                                            *prev = depth;
                                        }
                                    } else if caller.failed_discharges.len() < 4096 {
                                        caller.failed_discharges.insert(key, depth);
                                    }
                                }
                            }
                        }
                    }
                    if let Some(cache) = no_match.as_mut() {
                        cache.clear();
                    }
                    fixed_point_nodes.clear();
                    cached_lctx_len = goal.lctx.len();
                }
                let target = self.instantiate(&goal.target)?;
                let pre_index = if post_index.is_some() {
                    self.simp_visited_target_index(&target)?
                } else {
                    None
                };
                let pre = self.simp_pre_goal_step(
                    &goal,
                    &target,
                    rules,
                    inner_premises,
                    post_index,
                    pre_index.as_ref(),
                    no_match.as_mut(),
                )?;
                let mut step_rewrite = None;
                let transition = if pre.is_some() {
                    pre
                } else {
                    let index = match pre_index {
                        Some(idx) => Some(idx),
                        None => self.simp_visited_target_index(&target)?,
                    };
                    let (node_hit, procedures_only) = if let Some(pi) = post_index {
                        match self.simp_post_node_first_step(
                            &goal,
                            &target,
                            rules,
                            inner_premises,
                            pi,
                            index.as_ref(),
                            permute,
                            no_match.as_mut(),
                            Some(&fixed_point_nodes),
                        )? {
                            NodeFirstStep::Matched(next_goal, value, rw) => {
                                step_rewrite = rw;
                                (Some((0, (next_goal, value))), false)
                            }
                            NodeFirstStep::NoTheoremMatch => (None, true),
                            NodeFirstStep::FallbackFull => (None, false),
                        }
                    } else {
                        (None, false)
                    };
                    match node_hit {
                        Some(hit) => Some(hit),
                        None if procedures_only => {
                            let pi = post_index.expect("procedures_only requires post_index");
                            if pi.procedure_rules.is_empty() {
                                None
                            } else {
                                let proc_rules: Vec<SimpRule<'_>> = pi
                                    .procedure_rules
                                    .iter()
                                    .map(|&i| rules[i].clone())
                                    .collect();
                                self.simp_first_rewrite(
                                    &proc_rules,
                                    permute,
                                    Some(&target),
                                    |_, _| Ok(true),
                                    |this, rule| {
                                        this.simp_step_indexed(
                                            &goal,
                                            rule,
                                            inner_premises,
                                            index.as_ref(),
                                            false,
                                            post_index.filter(|pi| {
                                                pi.groups.len() == inner_premises.len()
                                            }),
                                            None,
                                        )
                                    },
                                )?
                            }
                        }
                        None => self.simp_first_rewrite_among(
                            rules,
                            post_index.and_then(|pi| pi.places(rules, index.as_ref())),
                            permute,
                            Some(&target),
                            |this, rule| {
                                Ok(rule.post()
                                    && this.simp_rule_admitted(
                                        rule,
                                        index.as_ref(),
                                        SimpKeySide::Rewrite,
                                    )
                                    && !this.simp_definition_absent(rule, index.as_ref()))
                            },
                            |this, rule| {
                                this.simp_step_indexed(
                                    &goal,
                                    rule,
                                    inner_premises,
                                    index.as_ref(),
                                    false,
                                    post_index.filter(|pi| pi.groups.len() == inner_premises.len()),
                                    None,
                                )
                            },
                        )?,
                    }
                };
                if let Some((_, (next_goal, value))) = transition {
                    if parents.len() >= MAX_SIMPLIFICATION_STEPS {
                        return Err(failure(SourceInferenceError::ResourceLimit));
                    }
                    let next_target = self.instantiate(&next_goal.target)?;
                    let mut cycle_index = None;
                    for (idx, previous) in history.iter().enumerate() {
                        self.tick()?;
                        if self.rewrite_same(previous, &next_target)? {
                            cycle_index = Some(idx);
                            break;
                        }
                    }
                    if let Some(idx) = cycle_index {
                        if let Some(frozen) = simp_proper_subterm_fixed_point(
                            &step_rewrites,
                            idx,
                            step_rewrite.as_ref(),
                        ) && fixed_point_nodes.insert(frozen)
                        {
                            if let Some(cache) = no_match.as_mut() {
                                cache.clear_entries_only();
                            }
                            history.truncate(idx + 1);
                            step_rewrites.truncate(idx);
                            parents.push((goal, value));
                            goal = next_goal;
                            continue;
                        }
                        return Err(error(TacticError::SimplificationCycle));
                    }
                    step_rewrites.push(step_rewrite);
                    history.push(next_target);
                    parents.push((goal, value));
                    goal = next_goal;
                    continue;
                }
                if parents.is_empty() {
                    return Ok(None);
                }
                let value = match self.simp_selected_proof(&goal.target, rules, post_index)? {
                    Some(value) => Some(value),
                    None => self.simp_reflexivity(&goal, rules)?,
                };
                let Some(value) = value else {
                    return Ok(None);
                };
                self.close_proof_goal(goal, value)?;
                while let Some((parent, value)) = parents.pop() {
                    self.tick()?;
                    self.close_proof_goal(parent, value)?;
                }
                return Ok(Some(self.instantiate(&root)?));
            }
        })();
        if let (Some(cache), Some(caller)) = (no_match.as_mut(), caller_failed_discharges.as_mut())
        {
            if swapped_failed && caller.scope == 0 {
                std::mem::swap(&mut cache.failed_discharges, caller.failed_discharges);
            } else if let Some(scope) = copied_binder_scope {
                for (&(entry_scope, ref expr), &depth) in &cache.failed_discharges {
                    if entry_scope == 0 {
                        let key = (scope, expr.clone());
                        if let Some(prev) = caller.failed_discharges.get_mut(&key) {
                            if depth < *prev {
                                *prev = depth;
                            }
                        } else if caller.failed_discharges.len() < 4096 {
                            caller.failed_discharges.insert(key, depth);
                        }
                    }
                }
            }
        }
        result
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_step_indexed(
        &mut self,
        goal: &ProofGoal,
        rule: &SimpRule<'_>,
        premise_rules: &[SimpRule<'_>],
        target_index: Option<&SimpTargetIndex>,
        binder_only: bool,
        post_index: Option<&PostRuleIndex>,
        no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<SimpRewrite<(ProofGoal, Expr)>, NatDefinitionElabError> {
        let target = self.instantiate(&goal.target)?;
        if !self.simp_rule_may_rewrite(rule, &target)? {
            return Ok(None);
        }
        match self.unfold_simp_rule(rule, &target)? {
            UnfoldResult::Unchanged => Ok(None),
            UnfoldResult::Changed(next_target) => {
                let (child, next_goal) = self.proof_goal(next_target)?;
                Ok(Some(((next_goal, child), SimpPlace::of(SimpReach::Unfold))))
            }
            UnfoldResult::NotDefinition => {
                let Some((term, occurrence, reverse, place)) = self.simp_rule_evidence_indexed(
                    &target,
                    rule,
                    premise_rules,
                    target_index,
                    binder_only,
                    post_index,
                    no_match,
                )?
                else {
                    return Ok(None);
                };
                match self.rewrite_transport(goal, term, &occurrence, reverse, false) {
                    Ok(step) => Ok(Some((step, place))),
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::RewriteNoMatch,
                    ))) => Ok(None),
                    Err(error) => Err(error),
                }
            }
        }
    }

    /// Check a candidate only after the shared automatic-closure policy admits
    /// it. Full K1 assignment conversion alone would unfold ordinary definitions
    /// that are absent from this tactic's explicit rule set.
    ///
    /// The pin closes a goal only once its simp result is `True` (`simpTargetCore`,
    /// `Lean/Meta/Tactic/Simp/Main.lean:784`), every reflexive leaf having become `True` through
    /// `eq_self` or `iff_self`, which are rules here too wherever they are declared. In the
    /// source seed, which declares neither, the reflexive closing below stands in for them; a
    /// quantified goal whose leaf closes is `∀ y, True` at the pin, and `True` only through
    /// `implies_true`, so `rules` decide whether it closes: `∀ y : Nat, y + 0 = y := by simp
    /// only [Nat.add_zero]` is "unsolved goals ⊢ ∀ (y : Nat), True" at v4.32.0.
    fn simp_reflexivity(
        &mut self,
        goal: &ProofGoal,
        rules: &[SimpRule<'_>],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let target = self.with_simp_reduction_config(|this| {
            this.whnf_with_transparency(&goal.target, UnificationTransparency::Abbreviations, false)
        })?;
        let candidate = if matches!(target.node(), ExprNode::Const { name, levels }
            if name == &Name::from_components(["True"]) && levels.is_empty())
        {
            Some(
                self.constant(&Name::from_components(["True", "intro"]))?
                    .value,
            )
        } else if self.txn.env.contains(&Name::from_components(["eq_self"])) {
            // Where `eq_self` is declared, `simp only` and the default set both carry it and
            // `iff_self` as rules, which rewrite every reflexive leaf to `True`. The pin closes
            // nothing else: `n = n` with `eq_self` erased, `HEq a a` and `n + 0 = n` stay open.
            return Ok(None);
        } else if matches!(target.node(), ExprNode::ForallE { .. }) {
            // The source seed declares no `eq_self`: reflexive leaves close here instead.
            if !self.simp_rules_close_implications(rules)? {
                return Ok(None);
            }
            self.simp_quantified_reflexivity(goal, target)?
        } else {
            self.with_simp_reduction_config(|this| {
                this.automatic_reflexivity_candidate(goal, false)
            })?
        };
        let Some(candidate) = candidate else {
            return Ok(None);
        };
        let target = self.instantiate(&goal.target)?;
        let mut trial = self.rewrite_trial();
        let hole = trial.hole(target)?;
        let result = trial
            .txn
            .unify(&hole, &candidate, UnificationBudget::new(trial.kernel));
        self.charge_rewrite_trial(&trial);
        match result {
            Ok(report) => {
                assert!(report.awakened.is_empty(), "private source queue");
                let candidate = trial.instantiate(&candidate)?;
                *self = trial;
                Ok(Some(candidate))
            }
            Err(error) => {
                let error = failure(SourceInferenceError::Unification(Box::new(error)));
                if Self::rewrite_nonmatch(&error) {
                    Ok(None)
                } else {
                    Err(error)
                }
            }
        }
    }

    /// Conversion mode's `simp` (`Conv.evalSimp`, vendored src/Lean/Elab/Tactic/Conv/Simp.lean):
    /// `expr` rewritten by the rules a `simp` tactic's six slots `args` select, step by step as
    /// [`Self::simplify_goal_with_rules`] rewrites a goal, but closing nothing. Returns the
    /// result and its equation `expr = result`, `None` when every step was definitional (the
    /// pin's `applySimpResult` then only changes `lhs`). Making no progress is no failure here:
    /// conv's `simp` calls `Simp.main` directly, without the goal's "no progress" check.
    pub(in crate::source) fn simp_expression_with(
        &mut self,
        args: &[Syntax],
        expr: &Expr,
    ) -> Result<(Expr, Option<Expr>), NatDefinitionElabError> {
        let store = SimpRuleStore::default();
        let (rules, config) = self.simp_selection(args, &store)?;
        self.with_simp_config(config, |ctx| ctx.simp_expression_with_rules(&rules, expr))
    }

    /// The same proof-producing expression simplifier, with an already frozen
    /// rule set. A conditional's pre-simproc uses it for its condition before
    /// any rule is tried in either branch.
    fn simp_expression_with_rules(
        &mut self,
        rules: &[SimpRule<'_>],
        expr: &Expr,
    ) -> Result<(Expr, Option<Expr>), NatDefinitionElabError> {
        self.simp_expression_with_rules_indexed(rules, expr, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn simp_post_node_first_expr_conv_step(
        &mut self,
        current: &Expr,
        rules: &[SimpRule<'_>],
        post_index: &PostRuleIndex,
        target_index: Option<&SimpTargetIndex>,
        permute: bool,
        mut no_match: Option<&mut SimpNoMatchCache>,
    ) -> Result<NodeFirstExprConvStep, NatDefinitionElabError> {
        if post_index.has_auto_unfold || current.has_expr_mvar() || current.has_level_mvar() {
            return Ok(NodeFirstExprConvStep::FallbackFull);
        }
        if post_index.has_decide
            && let Some((evidence, occurrence)) = self.simp_decide_evidence(current)?
        {
            let before = self.rewrite_trial();
            match self.conv_congr_arg_step(current, evidence, &occurrence, false, false) {
                Ok((next, step)) => return Ok(NodeFirstExprConvStep::Matched(next, Some(step))),
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                    TacticError::RewriteNoMatch,
                ))) => {
                    self.restore_simp_trial(before);
                }
                Err(error) => return Err(error),
            }
        }
        for &idx in &post_index.unfold_rules {
            let rule = &rules[idx];
            if post_index.unfold_rule_absent(idx, target_index)
                || self.simp_definition_absent(rule, target_index)
            {
                continue;
            }
            let unfold_head = post_index
                .unfold_rule_defs
                .get(&idx)
                .cloned()
                .or_else(|| simp_rule_entry(rule).map(|entry| entry.declaration.clone()));
            if let Some(head) = unfold_head {
                let theorems = post_index.by_head.rules(&head);
                let mut earlier: Vec<(usize, &SimpKey)> =
                    theorems.filter(|(i, _)| *i < idx).collect();
                if !earlier.is_empty() {
                    if earlier.len() > 1 {
                        let priority_of = |i: usize| match &rules[i] {
                            SimpRule::Global(entry) => entry.priority,
                            _ => 1000,
                        };
                        earlier.sort_unstable_by(|&(a_idx, a_key), &(b_idx, b_key)| {
                            post_index.groups[a_idx]
                                .cmp(&post_index.groups[b_idx])
                                .then_with(|| priority_of(b_idx).cmp(&priority_of(a_idx)))
                                .then_with(|| a_key.discr_cmp(b_key))
                                .then_with(|| a_idx.cmp(&b_idx))
                        });
                        earlier.dedup_by_key(|(i, _)| *i);
                    }
                    for (rule_idx, _) in earlier {
                        let earlier_rule = &rules[rule_idx];
                        if !self.simp_rule_admitted(
                            earlier_rule,
                            target_index,
                            SimpKeySide::Rewrite,
                        ) || self.simp_definition_absent(earlier_rule, target_index)
                        {
                            continue;
                        }
                        self.tick()?;
                        let mut trial = Box::new(self.rewrite_trial());
                        let hit =
                            (|| -> Result<Option<(Expr, Option<Expr>)>, NatDefinitionElabError> {
                                if !trial.simp_rule_may_rewrite(earlier_rule, current)? {
                                    return Ok(None);
                                }
                                let premise_index =
                                    (post_index.groups.len() == rules.len()).then_some(post_index);
                                let Some((evidence, occurrence, reverse, _)) = trial
                                    .simp_rule_evidence_indexed(
                                        current,
                                        earlier_rule,
                                        rules,
                                        target_index,
                                        false,
                                        premise_index,
                                        no_match.as_deref_mut(),
                                    )?
                                else {
                                    return Ok(None);
                                };
                                let before = trial.rewrite_trial();
                                match trial.conv_congr_arg_step(
                                    current,
                                    evidence,
                                    &occurrence,
                                    reverse,
                                    false,
                                ) {
                                    Ok((next, step)) => Ok(Some((next, Some(step)))),
                                    Err(NatDefinitionElabError::Inference(
                                        SourceInferenceError::Tactic(TacticError::RewriteNoMatch),
                                    )) => {
                                        trial.restore_simp_trial(before);
                                        Ok(None)
                                    }
                                    Err(error) => Err(error),
                                }
                            })();
                        self.charge_rewrite_trial(&trial);
                        if let Some((next, step)) = hit? {
                            let spent = self.txn.budget.heartbeats_consumed;
                            *self = *trial;
                            self.txn.budget.heartbeats_consumed = spent;
                            return Ok(NodeFirstExprConvStep::Matched(next, step));
                        }
                    }
                }
            }
            if !self.simp_rule_may_rewrite(rule, current)? {
                continue;
            }
            match self.unfold_simp_rule(rule, current)? {
                UnfoldResult::Changed(next) => {
                    return Ok(NodeFirstExprConvStep::Matched(next, None));
                }
                UnfoldResult::Unchanged | UnfoldResult::NotDefinition => {}
            }
        }
        let mut trial = Box::new(self.rewrite_trial());
        let hit = trial.simp_post_node_first_root(
            current,
            rules,
            rules,
            post_index,
            permute,
            no_match.as_deref_mut(),
            None,
        );
        self.charge_rewrite_trial(&trial);
        match hit? {
            NodeFirstExpr::Matched(evidence, occurrence, reverse, _) => {
                match trial.conv_congr_arg_step(
                    current,
                    evidence.clone(),
                    &occurrence,
                    reverse,
                    false,
                ) {
                    Ok((next, step)) => {
                        self.charge_rewrite_trial(&trial);
                        let spent = self.txn.budget.heartbeats_consumed;
                        *self = *trial;
                        self.txn.budget.heartbeats_consumed = spent;
                        Ok(NodeFirstExprConvStep::Matched(next, Some(step)))
                    }
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::RewriteNoMatch,
                    ))) => {
                        if trial.has_any_congr_theorems() {
                            let mut congr_trial = Box::new(trial.rewrite_trial());
                            let lifted =
                                (|| -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
                                    if let Some(eq_rule) =
                                        congr_trial.orient_congr_eq_rule(evidence, reverse)?
                                        && let Some((congr_ev, congr_occ)) = congr_trial
                                            .simp_congr_theorem_expr_with_eq_rule(
                                                current,
                                                &occurrence,
                                                &eq_rule,
                                            )?
                                    {
                                        match congr_trial.conv_congr_arg_step(
                                            current, congr_ev, &congr_occ, false, false,
                                        ) {
                                            Ok(step) => return Ok(Some(step)),
                                            Err(NatDefinitionElabError::Inference(
                                                SourceInferenceError::Tactic(
                                                    TacticError::RewriteNoMatch,
                                                ),
                                            )) => {}
                                            Err(error) => return Err(error),
                                        }
                                    }
                                    congr_trial.simp_congr_theorem_expr_step(
                                        current,
                                        rules,
                                        Some(post_index),
                                        no_match,
                                    )
                                })();
                            trial.charge_rewrite_trial(&congr_trial);
                            match lifted {
                                Ok(Some((next, step))) => {
                                    self.charge_rewrite_trial(&trial);
                                    let spent = self.txn.budget.heartbeats_consumed;
                                    *self = *congr_trial;
                                    self.txn.budget.heartbeats_consumed = spent;
                                    return Ok(NodeFirstExprConvStep::Matched(next, Some(step)));
                                }
                                Ok(None) => {}
                                Err(error) => {
                                    self.charge_rewrite_trial(&trial);
                                    return Err(error);
                                }
                            }
                        }
                        self.charge_rewrite_trial(&trial);
                        Ok(NodeFirstExprConvStep::FallbackFull)
                    }
                    Err(error) => {
                        self.charge_rewrite_trial(&trial);
                        Err(error)
                    }
                }
            }
            NodeFirstExpr::FallbackFull => Ok(NodeFirstExprConvStep::FallbackFull),
            NodeFirstExpr::NoClosedMatch => Ok(NodeFirstExprConvStep::NoTheoremMatch),
        }
    }

    pub(super) fn simp_expression_with_rules_indexed(
        &mut self,
        rules: &[SimpRule<'_>],
        expr: &Expr,
        passed_index: Option<&PostRuleIndex>,
    ) -> Result<(Expr, Option<Expr>), NatDefinitionElabError> {
        let original = self.instantiate(expr)?;
        let mut current = original.clone();
        let mut proof: Option<Expr> = None;
        let mut history = vec![current.clone()];
        let mut steps = 0usize;
        let matched_passed = passed_index.filter(|pi| pi.groups.len() == rules.len());
        let owned_index = if matched_passed.is_none() && !self.simp_single_pass {
            Some(self.build_post_rule_index(rules)?)
        } else {
            None
        };
        let post_index = matched_passed.or(owned_index.as_ref());
        let permute = match post_index {
            Some(pi) => pi.permute,
            None => self.simp_rules_permute(rules)?,
        };
        let lctx_snapshot = self.txn.lctx.clone();
        let mut no_match = self
            .simp_can_cache_no_match(&lctx_snapshot, rules)?
            .then(SimpNoMatchCache::default);
        loop {
            self.tick()?;
            let pre_index = if post_index.is_some() {
                self.simp_visited_target_index(&current)?
            } else {
                None
            };
            let pre_kind = match post_index {
                Some(pi) => self.simp_pre_may_apply_kind(
                    &current,
                    rules,
                    pi,
                    pre_index.as_ref(),
                    no_match.as_mut(),
                )?,
                None => PreMayApply::Full,
            };
            let pre = match pre_kind {
                PreMayApply::None => None,
                PreMayApply::ConditionalOnly => {
                    let pi = post_index.expect("ConditionalOnly requires post_index");
                    let mut found_step = None;
                    for &idx in &pi.conditional_rules {
                        let rule = &rules[idx];
                        self.tick()?;
                        let mut trial = Box::new(self.rewrite_trial());
                        let hit =
                            (|| -> Result<Option<(Expr, Option<Expr>)>, NatDefinitionElabError> {
                                let Some((evidence, occurrence, reverse, _)) = trial
                                    .simp_rule_evidence_indexed(
                                        &current,
                                        rule,
                                        rules,
                                        None,
                                        false,
                                        post_index,
                                        no_match.as_mut(),
                                    )?
                                else {
                                    return Ok(None);
                                };
                                let before = trial.rewrite_trial();
                                match trial.conv_congr_arg_step(
                                    &current,
                                    evidence,
                                    &occurrence,
                                    reverse,
                                    false,
                                ) {
                                    Ok((next, step)) => Ok(Some((next, Some(step)))),
                                    Err(NatDefinitionElabError::Inference(
                                        SourceInferenceError::Tactic(TacticError::RewriteNoMatch),
                                    )) => {
                                        trial.restore_simp_trial(before);
                                        Ok(None)
                                    }
                                    Err(error) => Err(error),
                                }
                            })();
                        self.charge_rewrite_trial(&trial);
                        if let Some(step) = hit? {
                            let spent = self.txn.budget.heartbeats_consumed;
                            *self = *trial;
                            self.txn.budget.heartbeats_consumed = spent;
                            found_step = Some((idx, step));
                            break;
                        }
                    }
                    found_step
                }
                PreMayApply::Full => self.simp_pre_rewrite_indexed(
                    rules,
                    post_index,
                    pre_index.as_ref(),
                    &current,
                    no_match.as_mut(),
                    |this, rule, nm| {
                        let nm = if this.simp_reach_limit.is_none() {
                            nm
                        } else {
                            None
                        };
                        let Some((evidence, occurrence, reverse, place)) = this
                            .simp_rule_evidence_indexed(
                                &current, rule, rules, None, false, post_index, nm,
                            )?
                        else {
                            return Ok(None);
                        };
                        let before = this.rewrite_trial();
                        match this.conv_congr_arg_step(
                            &current,
                            evidence,
                            &occurrence,
                            reverse,
                            false,
                        ) {
                            Ok((next, step)) => Ok(Some(((next, Some(step)), place))),
                            Err(NatDefinitionElabError::Inference(
                                SourceInferenceError::Tactic(TacticError::RewriteNoMatch),
                            )) => {
                                this.restore_simp_trial(before);
                                Ok(None)
                            }
                            Err(error) => Err(error),
                        }
                    },
                )?,
            };
            let next = if let Some((_, next)) = pre {
                Some(next)
            } else if let Some(normalized) = self.simp_normalize(&current)? {
                Some((normalized, None))
            } else {
                let index = match pre_index {
                    Some(idx) => Some(idx),
                    None => self.simp_visited_target_index(&current)?,
                };
                let (node_hit, procedures_only) = if let Some(pi) = post_index {
                    match self.simp_post_node_first_expr_conv_step(
                        &current,
                        rules,
                        pi,
                        index.as_ref(),
                        permute,
                        no_match.as_mut(),
                    )? {
                        NodeFirstExprConvStep::Matched(next, step) => (Some((next, step)), false),
                        NodeFirstExprConvStep::NoTheoremMatch => (None, true),
                        NodeFirstExprConvStep::FallbackFull => (None, false),
                    }
                } else {
                    (None, false)
                };
                let post = match node_hit {
                    Some(hit) => Some(hit),
                    None if procedures_only => {
                        let pi = post_index.expect("procedures_only requires post_index");
                        if pi.procedure_rules.is_empty() {
                            None
                        } else {
                            let proc_rules: Vec<SimpRule<'_>> = pi
                                .procedure_rules
                                .iter()
                                .map(|&i| rules[i].clone())
                                .collect();
                            self.simp_first_rewrite(
                                &proc_rules,
                                permute,
                                Some(&current),
                                |_, _| Ok(true),
                                |this, rule| {
                                    if !this.simp_rule_may_rewrite(rule, &current)? {
                                        return Ok(None);
                                    }
                                    let Some((evidence, occurrence, reverse, place)) = this
                                        .simp_rule_evidence(
                                            &current,
                                            rule,
                                            rules,
                                            index.as_ref(),
                                            false,
                                        )?
                                    else {
                                        return Ok(None);
                                    };
                                    let before = this.rewrite_trial();
                                    match this.conv_congr_arg_step(
                                        &current,
                                        evidence,
                                        &occurrence,
                                        reverse,
                                        false,
                                    ) {
                                        Ok((next, step)) => Ok(Some(((next, Some(step)), place))),
                                        Err(NatDefinitionElabError::Inference(
                                            SourceInferenceError::Tactic(
                                                TacticError::RewriteNoMatch,
                                            ),
                                        )) => {
                                            this.restore_simp_trial(before);
                                            Ok(None)
                                        }
                                        Err(error) => Err(error),
                                    }
                                },
                            )?
                            .map(|(_, found)| found)
                        }
                    }
                    None => self
                        .simp_first_rewrite_among(
                            rules,
                            post_index.and_then(|pi| pi.places(rules, index.as_ref())),
                            permute,
                            Some(&current),
                            |this, rule| {
                                Ok(rule.post()
                                    && this.simp_rule_admitted(
                                        rule,
                                        index.as_ref(),
                                        SimpKeySide::Rewrite,
                                    )
                                    && !this.simp_definition_absent(rule, index.as_ref()))
                            },
                            |this, rule| {
                                if !this.simp_rule_may_rewrite(rule, &current)? {
                                    return Ok(None);
                                }
                                match this.unfold_simp_rule(rule, &current)? {
                                    UnfoldResult::Unchanged => Ok(None),
                                    UnfoldResult::Changed(next) => {
                                        Ok(Some(((next, None), SimpPlace::of(SimpReach::Unfold))))
                                    }
                                    UnfoldResult::NotDefinition => {
                                        let Some((evidence, occurrence, reverse, place)) = this
                                            .simp_rule_evidence(
                                                &current,
                                                rule,
                                                rules,
                                                index.as_ref(),
                                                false,
                                            )?
                                        else {
                                            return Ok(None);
                                        };
                                        let before = this.rewrite_trial();
                                        match this.conv_congr_arg_step(
                                            &current,
                                            evidence,
                                            &occurrence,
                                            reverse,
                                            false,
                                        ) {
                                            Ok((next, step)) => {
                                                Ok(Some(((next, Some(step)), place)))
                                            }
                                            Err(NatDefinitionElabError::Inference(
                                                SourceInferenceError::Tactic(
                                                    TacticError::RewriteNoMatch,
                                                ),
                                            )) => {
                                                this.restore_simp_trial(before);
                                                Ok(None)
                                            }
                                            Err(error) => Err(error),
                                        }
                                    }
                                }
                            },
                        )?
                        .map(|(_, found)| found),
                };
                if post.is_some() {
                    post
                } else {
                    self.simp_congr_theorem_expr_step(
                        &current,
                        rules,
                        post_index,
                        no_match.as_mut(),
                    )?
                    .map(|(next, step)| (next, Some(step)))
                }
            };
            let Some((next, step)) = next else {
                break;
            };
            if steps >= MAX_SIMPLIFICATION_STEPS {
                return Err(failure(SourceInferenceError::ResourceLimit));
            }
            for previous in &history {
                self.tick()?;
                if self.rewrite_same(previous, &next)? {
                    return Err(error(TacticError::SimplificationCycle));
                }
            }
            history.push(next.clone());
            steps += 1;
            if let Some(step) = step {
                proof = Some(match proof {
                    None => step,
                    Some(previous) => {
                        let alpha = self
                            .known_type(&original)?
                            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                        let alpha = self.instantiate(&alpha)?;
                        let sort = self
                            .known_type(&alpha)?
                            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                        let level = self.sort_level(&Typed {
                            value: alpha.clone(),
                            type_: sort,
                        })?;
                        self.conv_eq_trans(
                            &level,
                            &alpha,
                            [&original, &current, &next],
                            previous,
                            step,
                        )?
                    }
                });
            }
            current = next;
        }
        Ok((current, proof))
    }

    pub(in crate::source) fn simplify_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        if self.simplify_at_locations(proof, &goal, args)? {
            return Ok(());
        }
        let store = SimpRuleStore::default();
        let (rules, config) = self.simp_selection(args, &store)?;
        self.with_simp_config(config, |ctx| {
            if config.fail_if_unchanged {
                return ctx.simplify_goal_with_rules(proof, goal, &rules, 0, None);
            }
            let start = proof.work.len();
            let result = ctx.simplify_goal_with_rules(proof, goal.clone(), &rules, 0, None);
            simp_unchanged(proof, goal, start, result)
        })
    }

    // Hypothesis and goal simplification share one productive-step limit. A
    // changed hypothesis is sufficient progress when the target stays unchanged.
    fn simplify_goal_with_rules(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        rules: &[SimpRule<'_>],
        steps: usize,
        completion: Option<&SimpaCompletion>,
    ) -> Result<(), NatDefinitionElabError> {
        self.simplify_goal_with_rules_indexed(proof, goal, rules, steps, completion, None, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn simplify_goal_with_rules_indexed(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        rules: &[SimpRule<'_>],
        mut steps: usize,
        completion: Option<&SimpaCompletion>,
        existing_post_index: Option<PostRuleIndex>,
        existing_no_match: Option<SimpNoMatchCache>,
    ) -> Result<(), NatDefinitionElabError> {
        let original_tag = self.goal_tags.get(&goal.id).cloned();
        let mut history = vec![self.instantiate(&goal.target)?];
        let mut step_rewrites: Vec<Option<(Expr, Expr)>> = Vec::new();
        let mut fixed_point_nodes: HashSet<Expr> = HashSet::new();
        let post_index = if !self.simp_single_pass {
            match existing_post_index {
                Some(pi) if pi.groups.len() == rules.len() => Some(pi),
                _ => Some(self.build_post_rule_index(rules)?),
            }
        } else {
            None
        };
        let permute = match post_index.as_ref() {
            Some(pi) => pi.permute,
            None => self.simp_rules_permute(rules)?,
        };
        let mut no_match = match existing_no_match {
            Some(cache) if !self.simp_single_pass && self.simp_reach_limit.is_none() => Some(cache),
            _ => self
                .simp_can_cache_no_match(&goal.lctx, rules)?
                .then(SimpNoMatchCache::default),
        };
        let mut cached_lctx_len = goal.lctx.len();
        let mut dsimp_cache = None;
        let mut norm_clean = unfold::NormCleanCache::default();
        loop {
            self.tick()?;
            self.txn.lctx = goal.lctx.clone();
            if goal.lctx.len() != cached_lctx_len {
                if let Some(cache) = no_match.as_mut() {
                    cache.clear();
                }
                fixed_point_nodes.clear();
                norm_clean.clear();
                cached_lctx_len = goal.lctx.len();
            }
            let mut advanced = false;
            let target = self.instantiate(&goal.target)?;
            let pre_index = if post_index.is_some() {
                self.simp_visited_target_index(&target)?
            } else {
                None
            };
            let pre = self.simp_pre_goal_step(
                &goal,
                &target,
                rules,
                rules,
                post_index.as_ref(),
                pre_index.as_ref(),
                no_match.as_mut(),
            )?;
            if let Some((_, (next_goal, value))) = pre {
                if steps >= MAX_SIMPLIFICATION_STEPS {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                let next_target = self.instantiate(&next_goal.target)?;
                for previous in &history {
                    self.tick()?;
                    if self.rewrite_same(previous, &next_target)? {
                        return Err(error(TacticError::SimplificationCycle));
                    }
                }
                step_rewrites.push(None);
                history.push(next_target);
                proof.work.push(Work::Close(goal, value));
                goal = next_goal;
                steps += 1;
                continue;
            }
            if let Some(normalized) = self.simp_normalize_cached(&target, Some(&mut norm_clean))? {
                if steps >= MAX_SIMPLIFICATION_STEPS {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                for previous in &history {
                    self.tick()?;
                    if self.rewrite_same(previous, &normalized)? {
                        return Err(error(TacticError::SimplificationCycle));
                    }
                }
                step_rewrites.push(None);
                history.push(normalized.clone());
                let (value, next_goal) = self.proof_goal(normalized)?;
                proof.work.push(Work::Close(goal, value));
                goal = next_goal;
                steps += 1;
                continue;
            }
            let index = match pre_index {
                Some(idx) => Some(idx),
                None => self.simp_visited_target_index(&target)?,
            };
            let mut step_rewrite = None;
            let (node_hit, procedures_only) = if let Some(post_index) = post_index.as_ref() {
                match self.simp_post_node_first_step(
                    &goal,
                    &target,
                    rules,
                    rules,
                    post_index,
                    index.as_ref(),
                    permute,
                    no_match.as_mut(),
                    Some(&fixed_point_nodes),
                )? {
                    NodeFirstStep::Matched(next_goal, value, rw) => {
                        step_rewrite = rw;
                        (Some((0, (next_goal, value))), false)
                    }
                    NodeFirstStep::NoTheoremMatch => (None, true),
                    NodeFirstStep::FallbackFull => (None, false),
                }
            } else {
                (None, false)
            };
            let transition = match node_hit {
                Some(hit) => Some(hit),
                None if procedures_only => {
                    let pi = post_index
                        .as_ref()
                        .expect("procedures_only requires post_index");
                    if pi.procedure_rules.is_empty() {
                        None
                    } else {
                        let proc_rules: Vec<SimpRule<'_>> = pi
                            .procedure_rules
                            .iter()
                            .map(|&i| rules[i].clone())
                            .collect();
                        self.simp_first_rewrite(
                            &proc_rules,
                            permute,
                            Some(&target),
                            |_, _| Ok(true),
                            |this, rule| {
                                this.simp_step_indexed(
                                    &goal,
                                    rule,
                                    rules,
                                    index.as_ref(),
                                    false,
                                    post_index
                                        .as_ref()
                                        .filter(|pi| pi.groups.len() == rules.len()),
                                    None,
                                )
                            },
                        )?
                    }
                }
                None => self.simp_first_rewrite_among(
                    rules,
                    post_index
                        .as_ref()
                        .and_then(|pi| pi.places(rules, index.as_ref())),
                    permute,
                    Some(&target),
                    |this, rule| {
                        Ok(rule.post()
                            && this.simp_rule_admitted(rule, index.as_ref(), SimpKeySide::Rewrite)
                            && !this.simp_definition_absent(rule, index.as_ref()))
                    },
                    |this, rule| {
                        this.simp_step_indexed(
                            &goal,
                            rule,
                            rules,
                            index.as_ref(),
                            false,
                            post_index
                                .as_ref()
                                .filter(|pi| pi.groups.len() == rules.len()),
                            None,
                        )
                    },
                )?,
            };
            if let Some((_, (next_goal, value))) = transition {
                if steps >= MAX_SIMPLIFICATION_STEPS {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                let next_target = self.instantiate(&next_goal.target)?;
                let mut cycle_index = None;
                for (idx, previous) in history.iter().enumerate() {
                    self.tick()?;
                    if self.rewrite_same(previous, &next_target)? {
                        cycle_index = Some(idx);
                        break;
                    }
                }
                if let Some(idx) = cycle_index {
                    if let Some(frozen) =
                        simp_proper_subterm_fixed_point(&step_rewrites, idx, step_rewrite.as_ref())
                        && fixed_point_nodes.insert(frozen)
                    {
                        if let Some(cache) = no_match.as_mut() {
                            cache.clear();
                        }
                        norm_clean.clear();
                        history.truncate(idx + 1);
                        step_rewrites.truncate(idx);
                        proof.work.push(Work::Close(goal, value));
                        goal = next_goal;
                        steps += 1;
                        continue;
                    }
                    return Err(error(TacticError::SimplificationCycle));
                }
                step_rewrites.push(step_rewrite);
                history.push(next_target);
                proof.work.push(Work::Close(goal, value));
                goal = next_goal;
                steps += 1;
                advanced = true;
            }
            if advanced {
                continue;
            }
            if self.has_any_congr_theorems()
                && let Some((next_goal, value)) = self.simp_congr_theorem_goal_step(
                    &goal,
                    rules,
                    post_index.as_ref(),
                    no_match.as_mut(),
                )?
            {
                if steps >= MAX_SIMPLIFICATION_STEPS {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                let next_target = self.instantiate(&next_goal.target)?;
                let mut seen = false;
                for previous in &history {
                    self.tick()?;
                    if self.rewrite_same(previous, &next_target)? {
                        seen = true;
                        break;
                    }
                }
                if !seen {
                    step_rewrites.push(None);
                    history.push(next_target);
                    proof.work.push(Work::Close(goal, value));
                    goal = next_goal;
                    steps += 1;
                    continue;
                }
            }
            if self.simp_contextual
                && let Some((next_goal, value)) = self.simp_contextual_arrow_step(&goal, rules)?
            {
                if steps >= MAX_SIMPLIFICATION_STEPS {
                    return Err(failure(SourceInferenceError::ResourceLimit));
                }
                let next_target = self.instantiate(&next_goal.target)?;
                let mut seen = false;
                for previous in &history {
                    self.tick()?;
                    if self.rewrite_same(previous, &next_target)? {
                        seen = true;
                        break;
                    }
                }
                if !seen {
                    step_rewrites.push(None);
                    history.push(next_target);
                    proof.work.push(Work::Close(goal, value));
                    goal = next_goal;
                    steps += 1;
                    continue;
                }
            }
            if self.simp_dsimp
                && !self.simp_single_pass
                && !matches!(
                    target.node(),
                    ExprNode::Const { name, levels }
                        if levels.is_empty()
                            && (*name == Name::from_components(["True"])
                                || *name == Name::from_components(["False"]))
                )
            {
                if dsimp_cache.is_none() {
                    let cfg = config::SimpConfig {
                        reductions: self.simp_reductions.unwrap_or_default(),
                        unfold_partial_app: self.simp_unfold_partial_app,
                        ..Default::default()
                    };
                    let set = self.dsimp_set_from_rules(rules.to_vec(), cfg, false)?;
                    dsimp_cache = Some(set);
                }
                let mut dsimp_changed = None;
                if let Some(dsimp_set) = dsimp_cache.as_ref()
                    && (!dsimp_set.rewrites.is_empty() || !dsimp_set.definitions.is_empty())
                {
                    let next_target = self.dsimp_expression_with_caches(
                        &target,
                        dsimp_set,
                        no_match.as_ref(),
                        Some(&norm_clean),
                    )?;
                    if !self.rewrite_same(&target, &next_target)? {
                        dsimp_changed = Some(next_target);
                    }
                }
                if let Some(next_target) = dsimp_changed {
                    let mut seen = false;
                    for previous in &history {
                        self.tick()?;
                        if self.rewrite_same(previous, &next_target)? {
                            seen = true;
                            break;
                        }
                    }
                    if !seen {
                        if steps >= MAX_SIMPLIFICATION_STEPS {
                            return Err(failure(SourceInferenceError::ResourceLimit));
                        }
                        step_rewrites.push(None);
                        history.push(next_target.clone());
                        let (value, next_goal) = self.proof_goal(next_target)?;
                        proof.work.push(Work::Close(goal, value));
                        goal = next_goal;
                        steps += 1;
                        continue;
                    }
                }
            }
            if let Some(completion) = completion {
                self.finish_simpa_completion(goal, completion)?;
            } else if let Some(value) =
                self.simp_selected_proof(&goal.target, rules, post_index.as_ref())?
            {
                self.close_proof_goal(goal, value)?;
            } else if let Some(value) = self.simp_reflexivity(&goal, rules)? {
                self.close_proof_goal(goal, value)?;
            } else if steps > 0 {
                // Simplification can expose a non-reflexive remaining goal.
                // Later instructions must solve it; progress is not completion.
                if let Some(tag) = original_tag {
                    self.goal_tags.entry(goal.id.clone()).or_insert(tag);
                }
                proof.work.push(Work::Goal(goal));
            } else if goal.no_implicit_lambda
                && self.simp_strips_no_implicit_lambda(&target, rules, post_index.as_ref())?
            {
                // In Lean 4, `have`/`let`/`suffices` wrap the goal target in
                // `MData { noImplicitLambda := true }`. A post-order simp rule
                // matching the root with `rhs == target` (such as `ge_iff_le` on
                // `a ≤ b` or `gt_iff_lt` on `a < b`) strips that outer `MData`,
                // satisfying `failIfUnchanged` once while clearing the flag.
                goal.no_implicit_lambda = false;
                if let Some(tag) = original_tag {
                    self.goal_tags.entry(goal.id.clone()).or_insert(tag);
                }
                proof.work.push(Work::Goal(goal));
            } else {
                return Err(error(TacticError::SimplificationNoProgress));
            }
            return Ok(());
        }
    }

    fn simp_strips_no_implicit_lambda(
        &mut self,
        target: &Expr,
        rules: &[SimpRule<'_>],
        post_index: Option<&PostRuleIndex>,
    ) -> Result<bool, NatDefinitionElabError> {
        if target.has_expr_mvar() || target.has_level_mvar() {
            return Ok(false);
        }
        let table = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let mut root_apps: FastMap<Name, Vec<Vec<SimpArgKey>>> = FastMap::default();
        let candidates: Vec<usize> = if let Some(pi) = post_index
            && self.simp_root_index_into(target, &table, &mut root_apps)?
        {
            let mut ids = Vec::new();
            let mut target_carrier: Option<Option<RigidTypeHead>> = None;
            for &(rule_idx, min_arity, ref carrier_head) in &pi.unkeyed {
                if min_arity > 0
                    && simp_rigid_app_arity(
                        &self.txn.env,
                        &table,
                        &self.txn.lctx,
                        target,
                        min_arity,
                    )
                    .is_some_and(|arity| arity < min_arity)
                {
                    continue;
                }
                if let Some(expected) = carrier_head {
                    let actual = match &target_carrier {
                        Some(cached) => cached.as_ref(),
                        None => {
                            let computed = self.rigid_rewrite_constant_result(target)?;
                            target_carrier.insert(computed).as_ref()
                        }
                    };
                    if actual.is_some_and(|head| head != expected) {
                        continue;
                    }
                }
                ids.push(rule_idx);
            }
            if !pi.by_fvar.is_empty() {
                match simp_term_fvar_match_kind(&self.txn.env, &table, &self.txn.lctx, target) {
                    FVarMatchKind::Exact(id) => {
                        if let Some(bucket) = pi.by_fvar.get(id) {
                            ids.extend(bucket.iter().copied());
                        }
                    }
                    FVarMatchKind::None => {}
                    FVarMatchKind::Any => {
                        for bucket in pi.by_fvar.values() {
                            ids.extend(bucket.iter().copied());
                        }
                    }
                }
            }
            for (head, applications) in &root_apps {
                let by_head = &pi.by_head;
                by_head.matching(head, applications, |rule_idx, _| ids.push(rule_idx));
            }
            ids.sort_unstable();
            ids.dedup();
            ids
        } else {
            (0..rules.len())
                .filter(|&i| {
                    let rule = &rules[i];
                    rule.post()
                        && !rule.is_cleared_local()
                        && !matches!(
                            rule,
                            SimpRule::SetBoundary(_)
                                | SimpRule::Discharger(_)
                                | SimpRule::LocalAssumption
                                | SimpRule::Ac
                                | SimpRule::Arith
                                | SimpRule::Decide
                                | SimpRule::Conditional { .. }
                                | SimpRule::Simprocs(_)
                                | SimpRule::AutoUnfold(_)
                        )
                })
                .collect()
        };
        for rule_idx in candidates {
            let rule = &rules[rule_idx];
            if !self.simp_rule_may_rewrite_at_root(rule, target)? {
                continue;
            }
            self.tick()?;
            let mut trial = Box::new(self.rewrite_trial());
            trial.simp_allow_root_noop = true;
            let matched = (|| {
                let rule_term = trial.selected_simp_term(rule)?;
                let found = trial.instantiate_simp_rule_at_node(
                    rule_term,
                    target,
                    rule.reverse(),
                    rules,
                    post_index,
                    None,
                )?;
                Ok::<bool, NatDefinitionElabError>(found.is_some())
            })();
            self.charge_rewrite_trial(&trial);
            if matched? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The pin compares the simplified evidence with the simplified goal after `simpGoal`
    /// returned, outside `withSimpMetaConfig`: `simpa -beta` still compares up to beta.
    fn finish_simpa_completion(
        &mut self,
        goal: ProofGoal,
        completion: &SimpaCompletion,
    ) -> Result<(), NatDefinitionElabError> {
        let previous = self.simp_reductions.take();
        let result = self.finish_simpa_completion_unconfigured(goal, completion);
        self.simp_reductions = previous;
        result
    }

    fn finish_simpa_completion_unconfigured(
        &mut self,
        goal: ProofGoal,
        completion: &SimpaCompletion,
    ) -> Result<(), NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        // Re-elaborate the simplified `using` local against the
        // simplified goal (`Lean/Elab/Tactic/Simpa.lean:116-127`),
        // inserting leading implicit/instance binders before unifying.
        let instantiated = self.insert_implicits(
            completion.evidence.clone(),
            ImplicitInsertion::Expected(Some(&goal.target)),
        )?;
        let inserted_holes = self.txn.mvars.collect_mvars(&instantiated.value);
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = if completion.use_reducible {
            UnificationTransparency::Abbreviations
        } else {
            UnificationTransparency::Default
        };
        budget.zeta_delta = false;
        let mut matched =
            self.proof_types_match_with_budget(&instantiated.type_, &goal.target, budget)?;
        self.resolve_instances_with_defaults()?;
        self.flush(false)?;
        loop {
            let mut progressed = false;
            if self.resume_postponed_substs()? {
                progressed = true;
            }
            if self.resume_postponed_fields()? {
                progressed = true;
            }
            if self.resume_postponed_tactics_from(completion.tactic_start, false)? {
                progressed = true;
            }
            if !progressed {
                break;
            }
            self.resolve_instances(false)?;
            self.flush(false)?;
        }
        if self.finish_postponed_substs_for(&completion.holes)? {
            self.resolve_instances_with_defaults()?;
            self.flush(false)?;
        }
        if self.resume_postponed_tactics_from(completion.tactic_start, true)? {
            self.resolve_instances_with_defaults()?;
            self.flush(false)?;
        }
        if !matched {
            let actual = self.instantiate(&instantiated.type_)?;
            let expected = self.instantiate(&goal.target)?;
            matched = self.proof_types_match_with_budget(&actual, &expected, budget)?;
        }
        if !matched {
            return Err(error(TacticError::NoMatchingAssumption));
        }
        let mut unresolved = std::collections::HashSet::new();
        for hole in completion.holes.iter().chain(&inserted_holes) {
            let expanded = self.instantiate(&Expr::mvar(hole.clone()))?;
            for mvar in self.txn.mvars.collect_mvars(&expanded) {
                if !completion.prior_holes.contains(&mvar) {
                    unresolved.insert(mvar);
                }
            }
        }
        if let Some(wf) = &self.well_founded {
            wf.remove_transports(&mut unresolved);
        }
        if !unresolved.is_empty() {
            return Err(failure(SourceInferenceError::UnresolvedHoles {
                count: unresolved.len(),
            }));
        }
        if let Some(original_evidence) = &completion.deferred_evidence {
            let instantiated_evidence = Typed {
                type_: self.instantiate(&original_evidence.type_)?,
                value: self.instantiate(&original_evidence.value)?,
            };
            self.validate_simpa_evidence(&instantiated_evidence)?;
        }
        let value = self.instantiate(&instantiated.value)?;
        self.close_proof_goal(goal, value)
    }
}

/// The registered entry a rule's discrimination keys are read from: a registered rule's own,
/// or the global theorem a bare identifier argument selects, which the pin's `elabSimpArgs`
/// inserts into the same discrimination tree (`SimpTheorems.addConst`). A term, a local and an
/// unfolded definition stay unkeyed (`simp_rule_keys` reads a definition as no key).
fn simp_rule_entry<'r>(
    rule: &'r SimpRule<'_>,
) -> Option<std::borrow::Cow<'r, scope::simp::SimpEntry>> {
    match rule {
        SimpRule::Global(entry) => Some(std::borrow::Cow::Borrowed(entry)),
        SimpRule::Explicit(RewriteRule {
            global: Some(declaration),
            reverse,
            post,
            ..
        }) => Some(std::borrow::Cow::Owned(scope::simp::SimpEntry {
            declaration: declaration.clone(),
            proof: None,
            priority: 1000,
            reverse: *reverse,
            post: *post,
            order: 0,
        })),
        _ => None,
    }
}

/// `failIfUnchanged := false`: a call that changed nothing leaves its goal open, as the pin's
/// `simpGoal` then returns the goal it was given, rather than failing. Only the typed no-progress
/// refusal of an attempt that pushed no work since `start` is absorbed.
fn simp_unchanged(
    proof: &mut ProofState<'_>,
    goal: ProofGoal,
    start: usize,
    result: Result<(), NatDefinitionElabError>,
) -> Result<(), NatDefinitionElabError> {
    match result {
        Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
            TacticError::SimplificationNoProgress,
        ))) if proof.work.len() == start => {
            proof.work.push(Work::Goal(goal));
            Ok(())
        }
        result => result,
    }
}

/// An application's head and arguments in order, looking through metadata.
fn simp_key_spine(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut head = expr;
    let mut args = Vec::new();
    loop {
        match head.node() {
            ExprNode::App { f, a } => {
                args.push(a);
                head = f;
            }
            ExprNode::MData { expr, .. } => head = expr,
            _ => break,
        }
    }
    args.reverse();
    (head, args)
}

/// Which pattern of a rule a key describes: the one it rewrites (oriented), or its
/// stated left side, which a selected proof must match.
#[derive(Clone, Copy)]
enum SimpKeySide {
    Rewrite = 0,
    Prove = 1,
}

/// One argument of a discrimination key. A rule's argument is `Any` (a pattern
/// variable, or a shape the pin's key leaves open), the rigid constant it requires,
/// or a numeral's value; a target's argument may also be `Other`, a rigid
/// non-constant head (a parameter, a sort) that no constant key matches.
#[derive(Clone, Debug, PartialEq, Eq)]
enum SimpArgKey {
    Any,
    Const(Name),
    /// A constant with keyed arguments of its own, compared position by position: the
    /// pin's key path continues into an argument's arguments (`List.length (List.filterMap
    /// f l)` is not `List.length (xs ++ [])`). Bounded at [`SIMP_KEY_LEVELS`].
    App(Name, Vec<SimpArgKey>),
    /// A numeral, keyed by its value as the pin's `toNatLit?` keys it.
    Lit(fln_core::expr::NatLit),
    /// A lambda binder (`fun ... => ...`), keyed as `.other` in the pin's
    /// `DiscrTree`: matches another lambda (e.g. `id_map'` on `(fun _ => PUnit.unit) <$> a`),
    /// never a rigid non-reducible constant application (`const Unit Unit.unit <$> x`).
    Lam,
    /// A single-binder lambda whose body has a rigid, non-reducible, non-nullary-ctor
    /// constant head (e.g. `fun _ => Pure.pure ...` in `LawfulApplicative.seq_pure` and
    /// `LawfulMonad.bind_pure_comp`). Matches `Lam` conservatively and rejects only a
    /// lambda whose body has a distinct rigid head (`LamHead`/`LamApp`) or rigid non-unit/non-Prop
    /// local/sort head (`LamOther`).
    LamHead(Name),
    /// A single-binder lambda whose body has a rigid head together with keyed
    /// arguments (e.g. `fun a => And (Eq ...) _` in `exists_eq_left` vs
    /// `fun a => And (Or ...) _` in `exists_eq_or_imp`, or `fun a => Exists (Eq ...) _`
    /// in `exists_prop_eq` vs `fun a => Exists α _`).
    LamApp(Name, Vec<SimpArgKey>),
    /// A target lambda whose body is headed by a rigid non-let local variable of
    /// non-Prop, non-unit-like type (e.g. `fun _ => y` in `g <*> y`) or a `Sort`.
    /// Matches wildcard `Lam`, never `LamHead(c)` or `LamApp(c, _)`.
    LamOther,
    /// A `∀` / arrow binder (`α → β`) with keyed domain and body (e.g. `∀ a, Eq ... → _`
    /// in `forall_eq` vs `∀ a, And ... → False`).
    Arrow(Box<SimpArgKey>, Box<SimpArgKey>),
    /// A `∀` / arrow binder past [`SIMP_KEY_LEVELS`].
    ArrowAny,
    /// A universe sort (`Prop`, `Type u`, `Sort u`), disjoint from rigid constants,
    /// lambdas, arrows, literals, and non-let free variables. Mirrors Lean 4's
    /// `DiscrTree` keying `Prop` in `@Eq Prop ?a ?b` (`eq_iff_iff`).
    Sort,
    Other,
}

/// How many argument levels below a key's head are keyed. The pin's path has no bound;
/// two levels separate the candidates whose heads and argument heads agree.
const SIMP_KEY_LEVELS: usize = 2;

impl SimpArgKey {
    fn discr_rank(&self) -> u8 {
        match self {
            Self::Any => 0,
            Self::Other => 1,
            Self::Sort => 2,
            Self::ArrowAny => 3,
            Self::Arrow(_, _) => 4,
            Self::Lam => 5,
            Self::LamOther => 6,
            Self::LamHead(_) | Self::LamApp(_, _) => 7,
            Self::Lit(_) => 8,
            Self::Const(_) | Self::App(_, _) => 9,
        }
    }

    fn discr_cmp_args(a: &[Self], b: &[Self]) -> std::cmp::Ordering {
        let len = a.len().max(b.len());
        for i in 0..len {
            let lhs = a.get(i).unwrap_or(&Self::Any);
            let rhs = b.get(i).unwrap_or(&Self::Any);
            let ord = lhs.discr_cmp(rhs);
            if ord != std::cmp::Ordering::Equal {
                return ord;
            }
        }
        std::cmp::Ordering::Equal
    }

    /// Strict total order matching Lean 4's `DiscrTree` wildcard-first traversal:
    /// `Any` (star) precedes concrete keys at the first differing argument position.
    fn discr_cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (self, other) {
            (Self::Any, Self::Any)
            | (Self::Other, Self::Other)
            | (Self::Sort, Self::Sort)
            | (Self::ArrowAny, Self::ArrowAny)
            | (Self::Lam, Self::Lam)
            | (Self::LamOther, Self::LamOther) => Ordering::Equal,
            (Self::Arrow(d1, b1), Self::Arrow(d2, b2)) => {
                d1.discr_cmp(d2).then_with(|| b1.discr_cmp(b2))
            }
            (Self::Lit(a), Self::Lit(b)) => a
                .limbs_le()
                .len()
                .cmp(&b.limbs_le().len())
                .then_with(|| a.limbs_le().iter().rev().cmp(b.limbs_le().iter().rev())),
            (Self::LamHead(n1), Self::LamHead(n2)) => n1.cmp(n2),
            (Self::LamHead(n1), Self::LamApp(n2, a2)) => {
                n1.cmp(n2).then_with(|| Self::discr_cmp_args(&[], a2))
            }
            (Self::LamApp(n1, a1), Self::LamHead(n2)) => {
                n1.cmp(n2).then_with(|| Self::discr_cmp_args(a1, &[]))
            }
            (Self::LamApp(n1, a1), Self::LamApp(n2, a2)) => {
                n1.cmp(n2).then_with(|| Self::discr_cmp_args(a1, a2))
            }
            (Self::Const(n1), Self::Const(n2)) => n1.cmp(n2),
            (Self::Const(n1), Self::App(n2, a2)) => {
                n1.cmp(n2).then_with(|| Self::discr_cmp_args(&[], a2))
            }
            (Self::App(n1, a1), Self::Const(n2)) => {
                n1.cmp(n2).then_with(|| Self::discr_cmp_args(a1, &[]))
            }
            (Self::App(n1, a1), Self::App(n2, a2)) => {
                n1.cmp(n2).then_with(|| Self::discr_cmp_args(a1, a2))
            }
            _ => self.discr_rank().cmp(&other.discr_rank()),
        }
    }

    fn admits(&self, target: &Self) -> bool {
        match (self, target) {
            (Self::Any, _) | (_, Self::Any) => true,
            (Self::Const(rule) | Self::App(rule, _), Self::Const(target))
            | (Self::Const(rule), Self::App(target, _)) => rule == target,
            (Self::App(rule, rule_args), Self::App(target, target_args)) => {
                rule == target
                    && rule_args
                        .iter()
                        .zip(target_args)
                        .all(|(rule, target)| rule.admits(target))
            }
            (Self::Lit(rule), Self::Lit(target)) => rule == target,
            (Self::Lam, Self::Lam | Self::LamHead(_) | Self::LamApp(_, _) | Self::LamOther)
            | (Self::LamHead(_) | Self::LamApp(_, _), Self::Lam) => true,
            (Self::LamHead(rule) | Self::LamApp(rule, _), Self::LamHead(target))
            | (Self::LamHead(rule), Self::LamApp(target, _)) => rule == target,
            (Self::LamApp(rule, rule_args), Self::LamApp(target, target_args)) => {
                rule == target
                    && rule_args
                        .iter()
                        .zip(target_args)
                        .all(|(rule, target)| rule.admits(target))
            }
            (Self::ArrowAny, Self::ArrowAny | Self::Arrow(_, _))
            | (Self::Arrow(_, _), Self::ArrowAny) => true,
            (Self::Arrow(rule_dom, rule_body), Self::Arrow(target_dom, target_body)) => {
                rule_dom.admits(target_dom) && rule_body.admits(target_body)
            }
            // Upstream `Init/Hints.lean`: `Not p =?= p → False` even at reducible transparency,
            // and upstream `DiscrTree` does not key `ForallE` bodies (`DiscrTree/Main.lean:312`).
            // Allow `Arrow` and `Not` keys to match each other in argument positions so e.g.
            // `forall_eq'` (`∀ a, a' = a → p a`) is still retrieved for `∀ a, ¬(b = a)`.
            (Self::Arrow(rule_dom, rule_body), Self::App(target, target_args))
                if crate::is_spelled(target, &["Not"]) && target_args.len() == 1 =>
            {
                rule_dom.admits(&target_args[0])
                    && rule_body.admits(&Self::Const(Name::from_components(["False"])))
            }
            (Self::Arrow(_, _) | Self::ArrowAny, Self::Const(target))
                if crate::is_spelled(target, &["Not"]) =>
            {
                true
            }
            (Self::ArrowAny, Self::App(target, _)) if crate::is_spelled(target, &["Not"]) => true,
            (Self::App(rule, rule_args), Self::Arrow(target_dom, target_body))
                if crate::is_spelled(rule, &["Not"]) && rule_args.len() == 1 =>
            {
                rule_args[0].admits(target_dom)
                    && Self::Const(Name::from_components(["False"])).admits(target_body)
            }
            (Self::Const(rule), Self::Arrow(_, _) | Self::ArrowAny)
                if crate::is_spelled(rule, &["Not"]) =>
            {
                true
            }
            (Self::App(rule, _), Self::ArrowAny) if crate::is_spelled(rule, &["Not"]) => true,
            (Self::Sort, Self::Sort) => true,
            _ => false,
        }
    }
}

/// A rule's key. Every table of rules that a registered rule is in has the same one, and most of
/// them are copied, with thousands of rules, whenever a file registers another.
#[derive(Clone, Debug)]
pub(super) struct SimpKey(Arc<KeyParts>);

impl std::ops::Deref for SimpKey {
    type Target = KeyParts;

    fn deref(&self) -> &KeyParts {
        &self.0
    }
}

/// What a [`SimpKey`] says: its pattern's rigid head and the keys of that head's keyed
/// arguments, in order; positions the pin's key ignores are `Any`.
#[derive(Clone, Debug)]
pub(super) struct KeyParts {
    head: Name,
    /// Keep the full arity even when trailing wildcard argument keys are omitted.
    /// A relation passed as a function is not an occurrence of its application.
    arity: usize,
    args: Vec<SimpArgKey>,
    /// True when `head` came from unfolding a reducible definition at the root
    /// (`depth > 0` in `simp_constant_key`), so the unreduced pattern's head may
    /// differ from `head`.
    unfolded_head: bool,
}

impl SimpKey {
    fn new(head: Name, arity: usize, args: Vec<SimpArgKey>, unfolded_head: bool) -> Self {
        Self(Arc::new(KeyParts {
            head,
            arity,
            args,
            unfolded_head,
        }))
    }

    /// Only head and arity count.
    fn leave_arguments_open(&mut self) {
        Arc::make_mut(&mut self.0).args.clear();
    }

    fn discr_cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.head
            .cmp(&other.head)
            .then_with(|| self.arity.cmp(&other.arity))
            .then_with(|| SimpArgKey::discr_cmp_args(&self.args, &other.args))
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct BinderScopeKey {
    parent_scope: usize,
    binder_type: Expr,
    binder_info: BinderInfo,
    value: Option<Expr>,
}

/// Per-`simp` cache of closed subterms proven to match no rule in `PostRuleIndex`,
/// indexed by the exact stack of opened binders (`scope_id`) so unchanged subtrees
/// beneath nested `∀`/`fun` binders are not re-matched on every rewrite step.
#[derive(Default)]
pub(super) struct SimpNoMatchCache {
    pub(super) entries: HashSet<(usize, Expr, bool)>,
    cond_no_progress: HashSet<(usize, bool, Expr)>,
    cond_scan: HashMap<(usize, bool, bool), (Expr, bool)>,
    cond_const_absent: HashSet<(Name, bool, bool)>,
    cond_subexpr_absent: HashSet<(usize, bool, bool)>,
    cond_subexpr_retained: Vec<Expr>,
    pub(super) failed_discharges: HashMap<(usize, Expr), usize>,
    binder_scopes: HashMap<BinderScopeKey, (usize, FVarId)>,
    /// Parent scope for plain non-Prop, non-class, non-let `Lam` binders whose
    /// addition cannot invalidate any ancestor's no-match proofs.
    inheritable_parent: HashMap<usize, usize>,
    next_scope: usize,
}

impl SimpNoMatchCache {
    pub(super) fn set_inheritable_parent(&mut self, child: usize, parent: usize) {
        if child != parent {
            self.inheritable_parent.insert(child, parent);
        }
    }

    fn inheritable_root(&self, mut scope: usize) -> usize {
        while let Some(&parent) = self.inheritable_parent.get(&scope) {
            if parent == scope {
                break;
            }
            scope = parent;
        }
        scope
    }

    pub(super) fn contains(&self, scope: usize, term: &Expr, prefix_only: bool) -> bool {
        let mut cur = scope;
        loop {
            if self.entries.contains(&(cur, term.clone(), false))
                || (prefix_only && self.entries.contains(&(cur, term.clone(), true)))
            {
                return true;
            }
            match self.inheritable_parent.get(&cur) {
                Some(&parent) if parent != cur => cur = parent,
                _ => return false,
            }
        }
    }

    pub(super) fn insert(&mut self, scope: usize, term: Expr, prefix_only: bool) {
        if self.entries.len() < 8192 {
            let target_scope = if scope != 0
                && match term.node() {
                    ExprNode::Const { .. } | ExprNode::Lit { .. } | ExprNode::Sort { .. } => true,
                    ExprNode::FVar { id } => {
                        id.0.parent() != Name::from_components(["_fln_simp_binder"])
                    }
                    _ => false,
                } {
                self.inheritable_root(scope)
            } else {
                scope
            };
            self.entries.insert((target_scope, term, prefix_only));
        }
    }

    pub(super) fn contains_cond_no_progress(
        &self,
        scope: usize,
        dependent: bool,
        condition: &Expr,
    ) -> bool {
        self.cond_no_progress
            .contains(&(scope, dependent, condition.clone()))
    }

    pub(super) fn insert_cond_no_progress(
        &mut self,
        scope: usize,
        dependent: bool,
        condition: Expr,
    ) {
        if self.cond_no_progress.len() < 4096 {
            self.cond_no_progress.insert((scope, dependent, condition));
        }
    }

    pub(super) fn get_cond_scan(&self, target: &Expr, ite: bool, dite: bool) -> Option<bool> {
        self.cond_scan
            .get(&(target.allocation_identity(), ite, dite))
            .map(|(_, has)| *has)
    }

    pub(super) fn insert_cond_scan(&mut self, target: &Expr, ite: bool, dite: bool, has: bool) {
        if self.cond_scan.len() < 4096 {
            self.cond_scan.insert(
                (target.allocation_identity(), ite, dite),
                (target.clone(), has),
            );
        }
    }

    pub(super) fn has_cond_const_absent(&self, name: &Name, ite: bool, dite: bool) -> bool {
        self.cond_const_absent.contains(&(name.clone(), ite, dite))
    }

    pub(super) fn insert_cond_const_absent(&mut self, name: Name, ite: bool, dite: bool) {
        if self.cond_const_absent.len() < 4096 {
            self.cond_const_absent.insert((name, ite, dite));
        }
    }

    pub(super) fn has_cond_subexpr_absent(&self, expr: &Expr, ite: bool, dite: bool) -> bool {
        self.cond_subexpr_absent
            .contains(&(expr.allocation_identity(), ite, dite))
    }

    pub(super) fn insert_cond_subexpr_absent(&mut self, expr: &Expr, ite: bool, dite: bool) {
        if self.cond_subexpr_absent.len() < 16_384
            && self
                .cond_subexpr_absent
                .insert((expr.allocation_identity(), ite, dite))
        {
            self.cond_subexpr_retained.push(expr.clone());
        }
    }

    pub(super) fn open_binder(
        &mut self,
        parent_scope: usize,
        binder_type: &Expr,
        binder_info: BinderInfo,
        value: Option<&Expr>,
        lctx: &LocalContext,
    ) -> Option<(usize, FVarId)> {
        let key = BinderScopeKey {
            parent_scope,
            binder_type: binder_type.clone(),
            binder_info,
            value: value.cloned(),
        };
        if let Some(&(scope, ref id)) = self.binder_scopes.get(&key) {
            return (!lctx.contains(id)).then(|| (scope, id.clone()));
        }
        if self.binder_scopes.len() >= 1024 {
            return None;
        }
        loop {
            self.next_scope = self.next_scope.checked_add(1)?;
            let scope = self.next_scope;
            let id = FVarId(Name::num(
                Name::from_components(["_fln_simp_binder"]),
                scope as u64,
            ));
            if !lctx.contains(&id) {
                self.binder_scopes.insert(key, (scope, id.clone()));
                return Some((scope, id));
            }
        }
    }

    pub(super) fn clear_entries_only(&mut self) {
        self.entries.clear();
        self.cond_no_progress.clear();
        self.binder_scopes.clear();
        self.inheritable_parent.clear();
        self.next_scope = 0;
    }

    pub(super) fn clear(&mut self) {
        self.clear_entries_only();
        self.cond_scan.clear();
        self.cond_const_absent.clear();
        self.cond_subexpr_absent.clear();
        self.cond_subexpr_retained.clear();
        self.failed_discharges.clear();
    }
}

/// True when `chosen_pattern`'s `DiscrTree` key path strictly precedes any
/// pattern matching `cand_key` (i.e. at the first argument position where
/// `cand_key` is concrete and `chosen_pattern` has an `MVar` hole, matching
/// `simp_pattern_order`'s wildcard-first rule). Since `simp_key_argument_visibility`
/// only produces non-`Any` keys on non-instance positions, a candidate for which
/// this holds (with `rule_idx > chosen_idx` for the `None` fallback) can never
/// win `simp_place_precedes` against `chosen`.
fn simp_key_strictly_after_pattern(
    env: &Environment,
    registry: &crate::instances::InstanceRegistry,
    chosen_pattern: &Expr,
    cand_key: &SimpKey,
    rule_after_chosen: bool,
) -> bool {
    let mut head = chosen_pattern;
    let mut cp_args = Vec::new();
    loop {
        match head.node() {
            ExprNode::MData { expr, .. } => head = expr,
            ExprNode::App { f, a } => {
                cp_args.push(a);
                head = f;
            }
            _ => break,
        }
    }
    if !matches!(head.node(), ExprNode::Const { name, .. } if *name == cand_key.head)
        || cp_args.len() != cand_key.arity
    {
        return false;
    }
    cp_args.reverse();
    // Collect instance-class binder positions that `simp_pattern_order` skips
    // (`ac_param_instances`: non-default binder whose type head is a class).
    let mut inst_flags = Vec::new();
    if let Some(info) = env.find(&cand_key.head) {
        let mut cursor = &info.constant_val().type_;
        while inst_flags.len() < cp_args.len() {
            match cursor.node() {
                ExprNode::MData { expr, .. } => cursor = expr,
                ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } => {
                    let is_inst = *binder_info != BinderInfo::Default
                        && {
                            let (ty_head, _) = simp_key_spine(binder_type);
                            matches!(ty_head.node(), ExprNode::Const { name, .. } if registry.is_class(name))
                        };
                    inst_flags.push(is_inst);
                    cursor = body;
                }
                _ => break,
            }
        }
    }
    for (idx, (cp_arg, cand_arg)) in cp_args.iter().zip(cand_key.args.iter()).enumerate() {
        if inst_flags.get(idx).copied().unwrap_or(false) {
            continue;
        }
        let mut arg = *cp_arg;
        while let ExprNode::MData { expr, .. } = arg.node() {
            arg = expr;
        }
        if matches!(arg.node(), ExprNode::MVar { .. }) {
            if !matches!(cand_arg, SimpArgKey::Any) {
                return true;
            }
        } else if matches!(cand_arg, SimpArgKey::Any) {
            return false;
        } else if matches!(
            (arg.node(), cand_arg),
            (
                ExprNode::Lam { .. },
                SimpArgKey::Lam
                    | SimpArgKey::LamHead(_)
                    | SimpArgKey::LamApp(_, _)
                    | SimpArgKey::LamOther
            ) | (ExprNode::Sort { .. }, SimpArgKey::Sort)
        ) {
            continue;
        } else if let ExprNode::Lit {
            literal: Literal::Nat(n),
        } = arg.node()
            && matches!(cand_arg, SimpArgKey::Lit(c) if c == n)
        {
            continue;
        } else if let SimpArgKey::Const(cand_name) = cand_arg {
            let (arg_head, arg_tail) = simp_key_spine(arg);
            if let ExprNode::Const { name, .. } = arg_head.node()
                && name == cand_name
                && arg_tail.iter().all(|a| {
                    let mut a = *a;
                    while let ExprNode::MData { expr, .. } = a.node() {
                        a = expr;
                    }
                    matches!(a.node(), ExprNode::MVar { .. })
                })
                && (rule_after_chosen
                    || (arg_tail.is_empty()
                        && !matches!(
                            env.find(name).map(|i| i.constant_val().type_.node()),
                            Some(ExprNode::ForallE { .. })
                        )))
            {
                continue;
            }
            return false;
        } else {
            return false;
        }
    }
    false
}

#[derive(Clone)]
enum LocalRuleLocation {
    Head(Name),
    FVar(FVarId),
    Unkeyed,
}

enum FVarMatchKind<'a> {
    Exact(&'a FVarId),
    None,
    Any,
}

/// Rules under the head symbol of their key, in rule order.
#[derive(Clone, Default)]
struct RulesByHead {
    /// The call's own, which lie before and after all of the shared ones.
    own: RuleLists,
    shared: Option<SharedRun>,
}

/// The rules of the default set, in a map that all calls share, and where they begin among the
/// rules of this call.
#[derive(Clone)]
struct SharedRun {
    start: usize,
    rules: Arc<SharedRules>,
}

/// Where a rule stands in its list, and its key.
type KeyedRule = (usize, SimpKey);

type RuleLists = FastMap<Name, Arc<Vec<KeyedRule>>>;

/// Registered rules under the head symbol of their key. They are counted from the first one.
#[derive(Clone, Default)]
struct SharedRules {
    lists: RuleLists,
    /// For the lists worth one. A filter counts the rules of its list from 0.
    filters: Arc<FastMap<Name, Arc<key_filter::KeyFilter>>>,
}

impl SharedRules {
    /// Call `found` with the rules of `head`, in order, that one of its `applications` satisfies.
    fn matching<'r>(
        &'r self,
        head: &Name,
        applications: &[Vec<SimpArgKey>],
        mut found: impl FnMut(usize, &'r SimpKey),
    ) {
        let Some(rules) = self.lists.get(head) else {
            return;
        };
        let mut look = |(rule, key): &'r KeyedRule| {
            if SimpTargetIndex::admits_among(applications, key) {
                found(*rule, key);
            }
        };
        match self.filters.get(head) {
            Some(filter) => {
                let chosen = filter.matching(applications).into_iter();
                chosen.for_each(|rule| look(&rules[rule]));
            }
            None => rules.iter().for_each(look),
        }
    }
}

impl RulesByHead {
    /// The call's own rules of `head`, before the shared ones and after them.
    fn own_rules(&self, head: &Name) -> (&[KeyedRule], &[KeyedRule]) {
        let own = self.own.get(head).map_or(&[][..], |list| &list[..]);
        let start = self.shared.as_ref().map_or(0, |shared| shared.start);
        own.split_at(own.partition_point(|(rule, _)| *rule < start))
    }

    /// The rules of `head`, in order.
    fn rules(&self, head: &Name) -> impl Iterator<Item = (usize, &SimpKey)> {
        let (before, after) = self.own_rules(head);
        let shared = self.shared.iter().flat_map(|shared| {
            let list = shared.rules.lists.get(head).into_iter();
            let list = list.flat_map(|list| list.iter());
            list.map(|(rule, key)| (shared.start + rule, key))
        });
        let before = before.iter().map(|(rule, key)| (*rule, key));
        let after = after.iter().map(|(rule, key)| (*rule, key));
        before.chain(shared).chain(after)
    }

    /// Call `found` with the rules of `head`, in order, that one of its `applications` satisfies.
    fn matching<'r>(
        &'r self,
        head: &Name,
        applications: &[Vec<SimpArgKey>],
        mut found: impl FnMut(usize, &'r SimpKey),
    ) {
        let (before, after) = self.own_rules(head);
        let admitted = |(_, key): &&KeyedRule| SimpTargetIndex::admits_among(applications, key);
        for (rule, key) in before.iter().filter(admitted) {
            found(*rule, key);
        }
        if let Some(SharedRun { start, rules }) = &self.shared {
            rules.matching(head, applications, |rule, key| found(start + rule, key));
        }
        for (rule, key) in after.iter().filter(admitted) {
            found(*rule, key);
        }
    }

    /// The call's own rules of `head`, to change.
    fn list(&mut self, head: Name) -> &mut Vec<KeyedRule> {
        Arc::make_mut(self.own.entry(head).or_default())
    }

    /// Take these as rules that begin at `start`, counted from there.
    fn counted_from(self, start: usize) -> RuleLists {
        debug_assert!(self.shared.is_none());
        let mut lists = self.own;
        for list in lists.values_mut() {
            for (rule, _) in Arc::make_mut(list) {
                *rule -= start;
            }
        }
        lists
    }

    /// Have the clones of this map share the rules it has, which begin at `start`.
    fn share(&mut self, start: usize) {
        let rules = std::mem::take(self).counted_from(start);
        self.shared = Some(SharedRun {
            start,
            rules: Arc::new(SharedRules::of(rules)),
        });
    }
}

/// Post-order theorem rules indexed by head symbol for O(node_candidates)
/// node-first dispatch. Built once per `simplify_goal_with_rules` call.
#[derive(Clone, Default)]
pub(super) struct PostRuleIndex {
    permute: bool,
    node_permute: bool,
    global_permute: bool,
    global_has_perm_rule: bool,
    by_head: RulesByHead,
    by_fvar: HashMap<FVarId, Vec<usize>>,
    unkeyed: Vec<(usize, usize, Option<RigidTypeHead>)>,
    unfold_rules: Vec<usize>,
    unfold_rule_defs: Arc<FastMap<usize, Name>>,
    /// Registered rules whose declaration the environment lacks. No other list has them.
    undeclared: Vec<usize>,
    premise_unfold_rules: Vec<usize>,
    procedure_rules: Vec<usize>,
    dsimprocs: simproc::NatSimprocs,
    prove_rules: Vec<usize>,
    pre_theorems: Arc<Vec<(usize, Option<SimpKey>)>>,
    conditionals: Vec<(bool, bool)>,
    conditional_rules: Vec<usize>,
    conditional_selections: Arc<conditional::Selections>,
    unfold_def_names: Arc<FastSet<Name>>,
    discharger_rule: Option<usize>,
    has_local_assumption: bool,
    has_decide: bool,
    has_auto_unfold: bool,
    groups: Vec<usize>,
    local_locations: HashMap<usize, LocalRuleLocation>,
    local_permutes: HashSet<usize>,
}

/// How many default rule sets keep their index: calls differ in the names they erase and in how
/// many rules of their own come first.
const DEFAULT_INDEXES: usize = 8;

/// The longest run of registered rules before the first set boundary.
fn default_run(rules: &[SimpRule<'_>]) -> std::ops::Range<usize> {
    let mut longest = 0..0;
    let mut start = 0;
    for (index, rule) in rules.iter().enumerate() {
        match rule {
            SimpRule::Global(_) => {
                if index + 1 - start > longest.len() {
                    longest = start..index + 1;
                }
            }
            SimpRule::SetBoundary(_) => break,
            _ => start = index + 1,
        }
    }
    longest
}

/// The registered rules among `rules`.
fn registered_entries<'r>(rules: &'r [SimpRule<'_>]) -> Vec<&'r scope::simp::SimpEntry> {
    let entries = rules.iter().map(|rule| match rule {
        SimpRule::Global(entry) => Some(&**entry),
        _ => None,
    });
    entries.flatten().collect()
}

/// Most calls have the very same rules as the last one.
fn are_same_rules(known: &[scope::simp::SimpEntry], rules: &[&scope::simp::SimpEntry]) -> bool {
    let mut both = known.iter().zip(rules);
    known.len() == rules.len()
        && both.all(|(known, rule)| std::ptr::eq(known, *rule) || known == *rule)
}

/// The index of the default set as one call selected it, and what building it was charged.
struct DefaultRuleIndex {
    /// The position of its first rule in that call.
    start: usize,
    entries: Arc<Vec<scope::simp::SimpEntry>>,
    /// No declaration of a rule could still be added.
    is_complete: bool,
    index: PostRuleIndex,
    permutes: bool,
    heartbeats: u64,
}

/// Whether nothing that `entry` names could still be added to `environment`.
fn is_declared(environment: &SimpKeyEnvironment, entry: &scope::simp::SimpEntry) -> bool {
    environment.contains(entry.proof.as_ref().unwrap_or(&entry.declaration))
        && environment.contains(&entry.declaration)
}

/// Put `version` first of at most `most`. The last one stays if this one extends it: that is the
/// one about the imports, and every other can be made from it.
fn keep_version<T>(versions: &mut Vec<Anchored<T>>, version: Anchored<T>, most: usize) {
    if versions.len() >= most {
        let extends = |last: &Anchored<T>| version.anchor.is_declaration_extension_of(&last.anchor);
        let is_base = versions.last().is_some_and(extends);
        versions.remove(if is_base { most - 2 } else { most - 1 });
    }
    versions.insert(0, version);
}

impl PostRuleIndex {
    /// Put the rules of `before` ahead of these. Every position in `before` is smaller than every
    /// position here, so each list stays in rule order. The permutation flags are left alone.
    fn prepend(&mut self, before: Self) {
        fn ahead<T>(list: &mut Vec<T>, mut before: Vec<T>) {
            before.append(list);
            *list = before;
        }
        let Self {
            permute: _,
            node_permute: _,
            global_permute: _,
            global_has_perm_rule: _,
            by_head,
            by_fvar,
            unkeyed,
            unfold_rules,
            unfold_rule_defs,
            undeclared,
            premise_unfold_rules,
            procedure_rules,
            dsimprocs,
            prove_rules,
            pre_theorems,
            conditionals,
            conditional_rules,
            conditional_selections,
            unfold_def_names,
            discharger_rule,
            has_local_assumption,
            has_decide,
            has_auto_unfold,
            groups,
            local_locations,
            local_permutes,
        } = before;
        debug_assert!(by_head.shared.is_none(), "the rules of a call are its own");
        for (head, entries) in by_head.own {
            ahead(self.by_head.list(head), Arc::unwrap_or_clone(entries));
        }
        for (local, entries) in by_fvar {
            ahead(self.by_fvar.entry(local).or_default(), entries);
        }
        ahead(&mut self.unkeyed, unkeyed);
        ahead(&mut self.unfold_rules, unfold_rules);
        if !unfold_rule_defs.is_empty() {
            Arc::make_mut(&mut self.unfold_rule_defs)
                .extend(Arc::unwrap_or_clone(unfold_rule_defs));
        }
        ahead(&mut self.undeclared, undeclared);
        ahead(&mut self.premise_unfold_rules, premise_unfold_rules);
        ahead(&mut self.procedure_rules, procedure_rules);
        self.dsimprocs = self.dsimprocs.union(dsimprocs);
        ahead(&mut self.prove_rules, prove_rules);
        if !pre_theorems.is_empty() {
            ahead(
                Arc::make_mut(&mut self.pre_theorems),
                Arc::unwrap_or_clone(pre_theorems),
            );
        }
        ahead(&mut self.conditionals, conditionals);
        ahead(&mut self.conditional_rules, conditional_rules);
        if !conditional_selections.definitions.is_empty()
            || !conditional_selections.locals.is_empty()
        {
            let conditional::Selections {
                definitions,
                locals,
            } = Arc::unwrap_or_clone(conditional_selections);
            let selections = Arc::make_mut(&mut self.conditional_selections);
            selections.definitions.extend(definitions);
            selections.locals.extend(locals);
        }
        if !unfold_def_names.is_empty() {
            Arc::make_mut(&mut self.unfold_def_names)
                .extend(Arc::unwrap_or_clone(unfold_def_names));
        }
        self.discharger_rule = discharger_rule.or(self.discharger_rule);
        self.has_local_assumption |= has_local_assumption;
        self.has_decide |= has_decide;
        self.has_auto_unfold |= has_auto_unfold;
        ahead(&mut self.groups, groups);
        self.local_locations.extend(local_locations);
        self.local_permutes.extend(local_permutes);
    }

    pub(super) fn unfold_rule_absent(
        &self,
        idx: usize,
        target_index: Option<&SimpTargetIndex>,
    ) -> bool {
        target_index.is_some_and(|index| {
            self.unfold_rule_defs
                .get(&idx)
                .is_some_and(|name| !index.contains_definition(name))
        })
    }

    pub(in crate::source::tactics::rewrite) fn conditional_selections_for(
        &self,
        rules_len: usize,
    ) -> Option<&conditional::Selections> {
        (self.groups.len() == rules_len).then_some(&*self.conditional_selections)
    }
}

impl PostRuleIndex {
    /// The places among `rules` of all the rules that [`Context::simp_rule_admitted`] admits for
    /// rewriting in `target`, in order, and of a few others. `None` stands for every place.
    pub(super) fn places(
        &self,
        rules: &[SimpRule<'_>],
        target: Option<&SimpTargetIndex>,
    ) -> Option<Vec<usize>> {
        let target = target.filter(|_| self.groups.len() == rules.len())?;
        let is_registered = |rule: &SimpRule<'_>| matches!(rule, SimpRule::Global(_));
        let of_the_call = rules
            .iter()
            .enumerate()
            .filter(|(_, rule)| !is_registered(rule));
        let mut places: Vec<usize> = of_the_call.map(|(place, _)| place).collect();
        for (head, applications) in target.head_applications() {
            let found = |place, _: &SimpKey| places.push(place);
            self.by_head.matching(head, applications, found);
        }
        places.extend(self.unkeyed.iter().map(|(place, _, _)| *place));
        places.extend(self.by_fvar.values().flatten());
        places.extend(&self.unfold_rules);
        places.extend(&self.undeclared);
        let may_match = |key: &Option<SimpKey>| key.as_ref().is_none_or(|key| target.admits(key));
        let pre = self.pre_theorems.iter().filter(|(_, key)| may_match(key));
        places.extend(pre.map(|(place, _)| *place));
        places.sort_unstable();
        places.dedup();
        Some(places)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PreMayApply {
    None,
    ConditionalOnly,
    Full,
}

enum NodeFirstExprConvStep {
    Matched(Expr, Option<Expr>),
    NoTheoremMatch,
    FallbackFull,
}

pub(super) enum NodeFirstExpr {
    Matched(Typed, Expr, bool, Option<usize>),
    NoClosedMatch,
    FallbackFull,
}

enum NodeFirstStep {
    Matched(ProofGoal, Expr, Option<(Expr, Expr)>),
    NoTheoremMatch,
    FallbackFull,
}

fn is_eq_refl_app(expr: &Expr) -> bool {
    let (head, args) = simp_key_spine(expr);
    args.len() == 2
        && matches!(
            head.node(),
            ExprNode::Const { name, .. } if *name == Name::from_components(["Eq", "refl"])
        )
}

fn strip_outer_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

fn expr_contains_subterm(haystack: &Expr, needle: &Expr) -> bool {
    let needle = strip_outer_mdata(needle);
    let mut pending = vec![strip_outer_mdata(haystack)];
    let mut seen = HashSet::new();
    while let Some(expr) = pending.pop() {
        let expr = strip_outer_mdata(expr);
        if !seen.insert(expr.allocation_identity()) {
            continue;
        }
        if expr == needle {
            return true;
        }
        match expr.node() {
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

fn expr_strictly_contains_subterm(haystack: &Expr, needle: &Expr) -> bool {
    let haystack = strip_outer_mdata(haystack);
    let needle = strip_outer_mdata(needle);
    haystack != needle && expr_contains_subterm(haystack, needle)
}

/// Lean 4's `visitPostContinue` stops re-entering `simpLoop` when rewriting `e_0` to `e_1`
/// and simplifying proper subterms of `e_1` yields back `e_0`, landing on `e_1`
/// (`e == r.expr`, vendored `Lean/Meta/Tactic/Simp/Main.lean:710`) and caching `e_1`.
/// Recognize that exact fixed point so we freeze `e_1` (on entry, skipping its proper
/// subterms) and move on to sibling/ancestor nodes while still refusing genuine root cycles
/// (such as `h : x = y`, `k : y = x`).
fn simp_proper_subterm_fixed_point(
    step_rewrites: &[Option<(Expr, Expr)>],
    cycle_index: usize,
    closing_step: Option<&(Expr, Expr)>,
) -> Option<Expr> {
    let (_e0, e1) = step_rewrites.get(cycle_index)?.as_ref()?;
    let mut prior_results: Vec<&Expr> = Vec::new();
    let mut count = 0usize;
    for step in step_rewrites[cycle_index + 1..]
        .iter()
        .map(Option::as_ref)
        .chain(std::iter::once(closing_step))
    {
        let (occ, res) = step?;
        let strictly_inside = expr_strictly_contains_subterm(e1, occ)
            || prior_results
                .iter()
                .any(|prior| expr_contains_subterm(prior, occ));
        if !strictly_inside {
            return None;
        }
        prior_results.push(res);
        count += 1;
    }
    (count > 0).then(|| e1.clone())
}

/// A target's applications by rigid head, with the environment they were read in.
pub(super) struct SimpTargetIndex {
    closed_applications: FastMap<Name, Vec<Vec<SimpArgKey>>>,
    binder_applications: FastMap<Name, Vec<Vec<SimpArgKey>>>,
    has_binder: bool,
    /// When `applications` was restricted to simp-visited subterms, every
    /// constant name occurring anywhere in the target (for `simp_definition_absent`).
    all_consts: Option<FastSet<Name>>,
    environment: SimpKeyEnvironment,
    table: Arc<crate::reducibility::ReducibilityTable>,
}

impl SimpTargetIndex {
    fn contains_head(&self, name: &Name) -> bool {
        self.closed_applications.contains_key(name) || self.binder_applications.contains_key(name)
    }

    pub(super) fn head_keys(&self) -> impl Iterator<Item = &Name> {
        self.head_applications().map(|(head, _)| head)
    }

    fn head_applications(&self) -> impl Iterator<Item = (&Name, &[Vec<SimpArgKey>])> {
        self.closed_applications
            .iter()
            .chain(&self.binder_applications)
            .map(|(head, applications)| (head, applications.as_slice()))
    }

    fn contains_definition(&self, name: &Name) -> bool {
        self.all_consts
            .as_ref()
            .map_or_else(|| self.contains_head(name), |set| set.contains(name))
    }

    fn admits_map(map: &FastMap<Name, Vec<Vec<SimpArgKey>>>, key: &SimpKey) -> bool {
        map.get(&key.head)
            .is_some_and(|applications| Self::admits_among(applications, key))
    }

    /// [`Self::admits_map`] where these are the applications of the key's head.
    fn admits_among(applications: &[Vec<SimpArgKey>], key: &SimpKey) -> bool {
        applications.iter().any(|args| {
            args.len() >= key.arity
                && key
                    .args
                    .iter()
                    .zip(args)
                    .all(|(rule, target)| rule.admits(target))
        })
    }

    /// Some application has enough arguments for the rule and agrees with its keys.
    /// The pin's `.const name nargs` distinguishes arities exactly. Allowing extra
    /// target arguments conservatively retains rewrites of application prefixes.
    fn admits(&self, key: &SimpKey) -> bool {
        Self::admits_map(&self.closed_applications, key)
            || Self::admits_map(&self.binder_applications, key)
    }

    fn admits_closed(&self, key: &SimpKey) -> bool {
        Self::admits_map(&self.closed_applications, key)
    }

    fn admits_in_binder(&self, key: &SimpKey) -> bool {
        self.has_binder && Self::admits_map(&self.binder_applications, key)
    }
}

/// What a rule's key depends on: the declarations and reducibility statuses.
type SimpKeyEnvironment = Environment;

fn simp_key_environment(env: &Environment) -> SimpKeyEnvironment {
    env.clone()
}

/// What `simp` has decoded of the registered rules. Every table records the environment it was
/// read in and is read again only when a later one differs in what the table depends on, so
/// contexts, speculative snapshots and the commands of a file all share one.
#[derive(Clone, Default)]
pub(in crate::source) struct SimpKeyCache(Arc<Mutex<SimpKeyMemo>>);

impl SimpKeyCache {
    pub(in crate::source) fn of_this_thread() -> Self {
        thread_local! {
            static SHARED: SimpKeyCache = SimpKeyCache::default();
        }
        SHARED.try_with(Self::clone).unwrap_or_default()
    }

    /// What the caller's thread has in common with others, for the threads that call the result
    /// ([`crate::warm`]).
    pub(in crate::source) fn hand_over() -> crate::warm::Installer {
        CommonTables(Arc::clone(&Self::of_this_thread().lock().common)).hand_over()
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, SimpKeyMemo> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// The registered default set.
type DefaultSimpSet = Arc<scope::simp::SimpSelection>;

/// The default set as a call starts from it where the source has not changed it locally.
struct UnchangedDefaults {
    registered: DefaultSimpSet,
    /// Which of the registered rules the file may use: not a definition it cannot see into.
    exposed: Vec<bool>,
    /// Those rules.
    selected: DefaultSimpSet,
}

/// Tables that the threads elaborating one file read once between them. Each is a function of the
/// environment it is anchored to and of journals named where it is read.
#[derive(Default)]
struct Common {
    defaults: CommonTable<DefaultSimpSet>,
    /// Of `defaults`, the rules that a call starts from.
    unchanged_defaults: CommonTable<Arc<UnchangedDefaults>>,
    original_kinds: CommonTable<Arc<crate::original_const_kinds::OriginalConstKinds>>,
    /// Facts about the registered rules of the call that asked first.
    rules: CommonTable<Arc<RuleFacts>>,
    /// The rule indexes of the default sets that calls selected last, most recent first.
    indexes: Mutex<Vec<Anchored<Arc<DefaultRuleIndex>>>>,
    /// What `dsimp` makes of those sets.
    dsimp_rules: Mutex<Vec<Anchored<Arc<dsimp::DsimpRules>>>>,
    /// What the model of the pin's `simp` starts from.
    candidates: CommonTable<Arc<suggest::DefaultCandidates>>,
}

impl Common {
    /// The registered default set.
    fn default_set(
        &self,
        environment: &SimpKeyEnvironment,
    ) -> Result<Anchored<DefaultSimpSet>, scope::simp::SimpSetError> {
        self.default_set_with(environment, || scope::simp::read_with_erased(environment))
    }

    fn default_set_with(
        &self,
        environment: &SimpKeyEnvironment,
        read: impl FnOnce() -> Result<scope::simp::SimpSelection, scope::simp::SimpSetError>,
    ) -> Result<Anchored<DefaultSimpSet>, scope::simp::SimpSetError> {
        let journal = scope::simp::journal_name();
        let read = || Ok(Arc::new(read()?));
        self.defaults.get_or_read(environment, &[&journal], read)
    }

    fn original_kinds(
        &self,
        environment: &SimpKeyEnvironment,
    ) -> Anchored<Arc<crate::original_const_kinds::OriginalConstKinds>> {
        let journal = crate::original_const_kinds::journal_name();
        let Ok(read) = self
            .original_kinds
            .get_or_read(environment, &[&journal], || {
                Ok::<_, std::convert::Infallible>(Arc::new(
                    crate::original_const_kinds::OriginalConstKinds::read(environment)
                        .unwrap_or_default(),
                ))
            });
        read
    }

    /// The facts all threads share. They are about `entries` if nobody has asked before.
    fn rule_facts(
        &self,
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
        entries: &[scope::simp::SimpEntry],
    ) -> Anchored<Arc<RuleFacts>> {
        let reducibility = crate::reducibility::extension_name();
        let Ok(facts) = self.rules.get_or_read(environment, &[&reducibility], || {
            Ok::<_, std::convert::Infallible>(Arc::new(RuleFacts::of(environment, table, entries)))
        });
        facts
    }
}

/// The tables threads have in common, for a thread that reads some before the first call of
/// `simp` ([`crate::warm::SimpTables`]). What cannot be read is not kept: the call that needs it
/// reads it again and reports the error.
#[derive(Clone, Default)]
pub(crate) struct CommonTables(Arc<Common>);

impl CommonTables {
    pub(crate) fn hand_over(&self) -> crate::warm::Installer {
        let common = Arc::clone(&self.0);
        Box::new(move || SimpKeyCache::of_this_thread().lock().common = Arc::clone(&common))
    }

    /// Also keeps the replay that the set is read from, in `replay`.
    pub(crate) fn read_default_set(
        &self,
        replay: &scope::simp::ReplayAhead,
        environment: &Environment,
    ) {
        if let Ok(decoded) = replay.read_with_erased(environment) {
            let _ = self.0.default_set_with(environment, || Ok(decoded));
        }
    }

    pub(crate) fn read_original_kinds(&self, environment: &Environment) {
        self.0.original_kinds(environment);
    }

    /// The index that a call without rules of its own begins with.
    pub(crate) fn build_rule_index(&self, environment: &Environment) {
        let none = Syntax::node(Name::from_components(["null"]), Vec::new());
        let store = SimpRuleStore::default();
        let mut context = self.context(environment);
        if let Ok(call) = context.simp_rule_selection(false, false, &none, &none, &store) {
            let _ = context.build_post_rule_index(&call.rules);
            let config = SimpConfig::default();
            let _ = context.dsimp_set_from_rules(call.rules, config, false);
        }
    }

    pub(crate) fn build_candidates(&self, environment: &Environment) {
        let _ = self.context(environment).default_candidates();
    }

    /// For the thread that calls this, to build one of these tables in. No command is charged.
    fn context(&self, environment: &Environment) -> Context {
        self.hand_over()();
        let mut context = Context::new(environment, Budget::DEFAULT);
        context.txn.budget.max_heartbeats = 0;
        context
    }
}

/// Versions of one table, the most recent first.
struct CommonTable<T>(Mutex<Vec<Anchored<T>>>);

/// How many versions are kept: the threads that work ahead do not all know the same declarations.
const COMMON_VERSIONS: usize = 4;

impl<T> Default for CommonTable<T> {
    fn default() -> Self {
        Self(Mutex::new(Vec::new()))
    }
}

impl<T: Clone> CommonTable<T> {
    /// The table for `environment`, if a thread has read it.
    fn known(&self, environment: &SimpKeyEnvironment, journals: &[&Name]) -> Option<Anchored<T>> {
        let versions = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let mut versions = versions.iter();
        versions
            .find(|table| table.holds_in(environment, journals))
            .cloned()
    }

    /// The table for `environment`. The first thread to ask reads it and the others wait, so
    /// `read` may not elaborate anything: that could ask for the same table.
    fn get_or_read<E>(
        &self,
        environment: &SimpKeyEnvironment,
        journals: &[&Name],
        read: impl FnOnce() -> Result<T, E>,
    ) -> Result<Anchored<T>, E> {
        self.get_or_change(environment, journals, &Name::anonymous(), |_| read())
    }

    /// The same where `read` can use an older table. It is given one that would hold in
    /// `environment` if it did not depend on `changing`, one of the journals.
    fn get_or_change<E>(
        &self,
        environment: &SimpKeyEnvironment,
        journals: &[&Name],
        changing: &Name,
        read: impl FnOnce(Option<&T>) -> Result<T, E>,
    ) -> Result<Anchored<T>, E> {
        let mut versions = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(known) = versions
            .iter()
            .find(|table| table.holds_in(environment, journals))
        {
            return Ok(known.clone());
        }
        let others: Vec<&Name> = journals
            .iter()
            .copied()
            .filter(|journal| *journal != changing)
            .collect();
        let older = versions
            .iter()
            .find(|table| others.len() < journals.len() && table.holds_in(environment, &others));
        let value = read(older.map(|table| &table.value))?;
        // Looking something up in the anchor later is not an observation of the job that
        // happened to read the table.
        let known = Anchored::new(environment.observed().0, value);
        keep_version(&mut versions, known.clone(), COMMON_VERSIONS);
        Ok(known)
    }
}

/// `value` was computed in `anchor`.
#[derive(Clone)]
struct Anchored<T> {
    anchor: SimpKeyEnvironment,
    /// The last environment that it was found to hold in. Most questions are about that one.
    seen: std::cell::RefCell<Option<SimpKeyEnvironment>>,
    value: T,
}

impl<T> Anchored<T> {
    fn new(anchor: SimpKeyEnvironment, value: T) -> Self {
        Self {
            anchor,
            seen: std::cell::RefCell::default(),
            value,
        }
    }

    /// The value holds in `anchor` too, and may now say something about what is declared there.
    fn move_to(&mut self, anchor: SimpKeyEnvironment) {
        self.anchor = anchor;
        self.seen.take();
    }

    /// A table decoded from `journals` in `anchor` holds in every environment that only adds
    /// declarations to it and leaves those journals alone: a decoded row names admitted
    /// declarations, and an admitted declaration never changes.
    fn read<'a>(
        slot: &'a Option<Self>,
        environment: &SimpKeyEnvironment,
        journals: &[&Name],
    ) -> Option<&'a T> {
        slot.as_ref()
            .filter(|table| table.holds_in(environment, journals))
            .map(|table| &table.value)
    }

    /// Whether the value holds in `environment`, as [`Self::read`] says.
    ///
    /// Nor does it matter to those declarations which status a later one is given. Every
    /// definition by cases is given one, and it would be a waste to read all tables again then.
    fn holds_in(&self, environment: &SimpKeyEnvironment, journals: &[&Name]) -> bool {
        let extends = |earlier| environment.preserves_extensions_from(earlier, journals);
        if extends(&self.anchor) || self.seen.borrow().as_ref().is_some_and(extends) {
            return true;
        }
        let statuses = crate::reducibility::extension_name();
        let others: Vec<&Name> = journals
            .iter()
            .copied()
            .filter(|journal| **journal != statuses)
            .collect();
        let holds = others.len() < journals.len()
            && environment.preserves_extensions_from(&self.anchor, &others)
            && crate::reducibility::only_new_declarations_since(
                environment,
                &self.anchor,
                &statuses,
            );
        if holds {
            *self.seen.borrow_mut() = Some(environment.clone());
        }
        holds
    }
}

/// Facts about single constants: a function of the constant, of the constants it mentions and of
/// the reducibility journal.
#[derive(Default)]
struct RuleFacts {
    keys: FastMap<RuleIdentity, [Option<SimpKey>; 2]>,
    statements: FastMap<Name, StatementFacts>,
}

/// What the statement of a registered theorem says of it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct StatementFacts {
    /// It is a permutation (`aclt.rs`).
    permutes: bool,
    /// It has no premise and no variable.
    proves_directly: bool,
}

impl StatementFacts {
    fn of(environment: &SimpKeyEnvironment, declaration: &Name) -> Self {
        let Some(statement) = environment.statement(declaration) else {
            return Self::default();
        };
        let mut admitted = &statement.type_;
        while let ExprNode::MData { expr, .. } = admitted.node() {
            admitted = expr;
        }
        Self {
            permutes: aclt::statement_is_perm(&statement.type_),
            proves_directly: !matches!(admitted.node(), ExprNode::ForallE { .. }),
        }
    }
}

type RuleIdentity = (Name, Option<Name>, bool);

fn rule_identity(entry: &scope::simp::SimpEntry) -> RuleIdentity {
    (
        entry.declaration.clone(),
        entry.proof.clone(),
        entry.reverse,
    )
}

impl RuleFacts {
    /// What is known about `entries`. Each fact is about one of them alone, so several threads
    /// find them out side by side.
    fn of(
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
        entries: &[scope::simp::SimpEntry],
    ) -> Self {
        const MOST_THREADS: usize = 16;
        // The facts hold wherever the constants they are about are declared. Finding them out
        // observes nothing of the environment that the job which happened to ask runs in.
        let environment = &environment.observed().0;
        let threads = std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
        let others = threads.min(MOST_THREADS) - 1;
        let mut entries: Vec<_> = entries.iter().collect();
        let mut parts = fln_parse::shares::in_shares(&mut entries, others, 64, |part| {
            Self::of_part(environment, table, part)
        })
        .into_iter();
        let mut facts = parts.next().unwrap_or_default();
        for part in parts {
            facts.keys.extend(part.keys);
            facts.statements.extend(part.statements);
        }
        facts
    }

    /// A declaration `environment` lacks could be added later, so nothing is said about it.
    fn of_part(
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
        entries: &[&scope::simp::SimpEntry],
    ) -> Self {
        let mut facts = Self::default();
        for entry in entries {
            let declaration = entry.proof.as_ref().unwrap_or(&entry.declaration);
            if environment.contains(declaration) {
                facts
                    .statements
                    .entry(declaration.clone())
                    .or_insert_with(|| StatementFacts::of(environment, declaration));
                facts
                    .keys
                    .entry(rule_identity(entry))
                    .or_insert_with(|| simp_rule_keys(environment, table, entry));
            }
        }
        facts
    }
}

/// One of the tables of [`RuleFacts`].
struct FactTable<K: 'static, V: 'static> {
    read: fn(&RuleFacts) -> &FastMap<K, V>,
    write: fn(&mut RuleFacts) -> &mut FastMap<K, V>,
}

const RULE_KEYS: FactTable<RuleIdentity, [Option<SimpKey>; 2]> = FactTable {
    read: |facts| &facts.keys,
    write: |facts| &mut facts.keys,
};

const RULE_STATEMENTS: FactTable<Name, StatementFacts> = FactTable {
    read: |facts| &facts.statements,
    write: |facts| &mut facts.statements,
};

/// Facts about constants of one environment: those all threads have, and those found out here.
#[derive(Default)]
struct BaseFacts {
    common: Arc<RuleFacts>,
    own: RuleFacts,
}

/// Facts about the constants of the environment `simp` first ran in, which every later command and
/// every abandoned branch extends, and facts about constants declared since, which a sibling
/// branch may declare differently.
#[derive(Default)]
struct RuleFactMemo {
    base: Option<Anchored<BaseFacts>>,
    recent: Option<Anchored<RuleFacts>>,
}

impl RuleFactMemo {
    /// Start from what all threads have found out about the registered rules.
    fn adopt(&mut self, facts: Anchored<Arc<RuleFacts>>) {
        if self
            .base
            .as_ref()
            .is_none_or(|base| !Arc::ptr_eq(&base.value.common, &facts.value))
        {
            let base = BaseFacts {
                common: facts.value,
                own: RuleFacts::default(),
            };
            self.base = Some(Anchored::new(facts.anchor, base));
        }
    }

    /// The fact in `table` about `constant`, computed now if it is not known.
    fn get_or_insert<K: std::hash::Hash + Eq, V>(
        &mut self,
        environment: &SimpKeyEnvironment,
        constant: &Name,
        key: K,
        table: &FactTable<K, V>,
        compute: impl FnOnce() -> V,
    ) -> &V {
        let reducibility = crate::reducibility::extension_name();
        if Anchored::read(&self.base, environment, &[&reducibility]).is_none() {
            *self = Self::default();
        }
        let Anchored {
            anchor,
            value: BaseFacts { common, own },
            ..
        } = self.base.get_or_insert_with(|| {
            // The anchors are asked for constants, which is nothing the job that happened to
            // store them has asked.
            Anchored::new(environment.observed().0, BaseFacts::default())
        });
        if let Some(known) = (table.read)(common).get(&key) {
            return known;
        }
        let facts = if (table.read)(own).contains_key(&key) || anchor.contains(constant) {
            own
        } else {
            let extends = Anchored::read(&self.recent, environment, &[&reducibility]).is_some();
            if !extends {
                self.recent = None;
            }
            let recent = self.recent.get_or_insert_with(|| {
                Anchored::new(environment.observed().0, RuleFacts::default())
            });
            if !recent.anchor.contains(constant) {
                // Its older facts hold here too, except that this constant was absent then.
                recent.move_to(environment.observed().0);
                (table.write)(&mut recent.value).remove(&key);
            }
            &mut recent.value
        };
        (table.write)(facts).entry(key).or_insert_with(compute)
    }
}

type DsimpRflKey = (Name, Option<Name>, bool, bool);
type NamedSimpSet = (
    scope::simp::named::ActiveScopes,
    Arc<Vec<scope::simp::named::NamedSimpEntry>>,
    BTreeSet<Name>,
);

#[derive(Default)]
struct SimpKeyMemo {
    common: Arc<Common>,
    /// Decoded default rules, erased names, converse masks, and declaration name index.
    defaults: Option<Anchored<DefaultSimpSet>>,
    unchanged_defaults: Option<Anchored<Arc<UnchangedDefaults>>>,
    /// Decoded `Lean.privateConstKindsExt` table.
    original_kinds: Option<Anchored<Arc<crate::original_const_kinds::OriginalConstKinds>>>,
    /// Decoded `FrankenLean.sourceDefEq.v1` strict reflexivity tags.
    defeq_tagged: Option<Anchored<Arc<crate::ordered::OrdSet<Name>>>>,
    /// Decoded `@[congr]` theorem journal rows.
    congr_entries: Option<Anchored<Arc<Vec<crate::congr::StoredCongrEntry>>>>,
    /// Decoded named simp sets (`bitvec_to_nat`, `bool_to_prop`, `push_cast`, ...),
    /// validated against the active `named_simp` lexical scope.
    named_sets: HashMap<Name, Anchored<NamedSimpSet>>,
    rules: RuleFactMemo,
    /// The rule indexes of the default sets that calls selected last, most recent first.
    default_indexes: Vec<Anchored<Arc<DefaultRuleIndex>>>,
    dsimp_rules: Vec<Anchored<Arc<dsimp::DsimpRules>>>,
    default_candidates: Option<Anchored<Arc<suggest::DefaultCandidates>>>,
    /// `dsimp`'s classification of registered rules, which consults inference and so may
    /// depend on any journal.
    dsimp: Option<Anchored<DsimpFacts>>,
}

#[derive(Default)]
struct DsimpFacts {
    /// Whether a registered `Global` `Defn` is unfoldable (non-`Prop`) for `dsimp`.
    unfold: HashMap<Name, bool>,
    /// Whether a non-unfoldable `Global` rule is reflexive for `dsimp`, keyed by
    /// `(declaration, proof, reverse, strict_dsimp)`.
    rfl: HashMap<DsimpRflKey, bool>,
}

impl SimpKeyMemo {
    fn statement(&mut self, env: &SimpKeyEnvironment, declaration: &Name) -> StatementFacts {
        let compute = || StatementFacts::of(env, declaration);
        *self.rules.get_or_insert(
            env,
            declaration,
            declaration.clone(),
            &RULE_STATEMENTS,
            compute,
        )
    }

    /// The keys of a registered rule, a function of its admitted statement.
    fn rule_keys(
        &mut self,
        environment: &SimpKeyEnvironment,
        table: &crate::reducibility::ReducibilityTable,
        entry: &scope::simp::SimpEntry,
    ) -> &[Option<SimpKey>; 2] {
        self.rules.get_or_insert(
            environment,
            entry.proof.as_ref().unwrap_or(&entry.declaration),
            rule_identity(entry),
            &RULE_KEYS,
            || simp_rule_keys(environment, table, entry),
        )
    }

    /// The `dsimp` facts of this environment, or of one it adds only declarations to.
    fn dsimp_facts(&mut self, environment: &SimpKeyEnvironment) -> &mut DsimpFacts {
        if self
            .dsimp
            .as_ref()
            .is_some_and(|facts| !environment.preserves_journals_from(&facts.anchor))
        {
            self.dsimp = None;
        }
        &mut self
            .dsimp
            .get_or_insert_with(|| Anchored::new(environment.clone(), DsimpFacts::default()))
            .value
    }

    /// Keep what `dsimp` found out in `environment` about constants it declares.
    fn record_dsimp_facts(
        &mut self,
        environment: &SimpKeyEnvironment,
        unfold: Vec<(Name, bool)>,
        rfl: Vec<(DsimpRflKey, bool)>,
    ) {
        let facts = self.dsimp_facts(environment);
        facts.unfold.extend(
            unfold
                .into_iter()
                .filter(|(name, _)| environment.contains(name)),
        );
        facts.rfl.extend(rfl.into_iter().filter(|(key, _)| {
            environment.contains(&key.0)
                && key
                    .1
                    .as_ref()
                    .is_none_or(|proof| environment.contains(proof))
        }));
        // The older facts hold here too; the new ones may be about constants added since.
        if let Some(facts) = &mut self.dsimp {
            facts.move_to(environment.clone());
        }
    }
}

pub(super) fn is_unexposed_simp_definition(
    env: &Environment,
    original_kinds: &crate::original_const_kinds::OriginalConstKinds,
    entry: &scope::simp::SimpEntry,
) -> bool {
    entry.proof.is_none()
        && !entry.reverse
        && matches!(
            original_kinds.get(&entry.declaration),
            Some(
                crate::original_const_kinds::OriginalConstKind::Defn
                    | crate::original_const_kinds::OriginalConstKind::Opaque
            )
        )
        && matches!(env.find(&entry.declaration), Some(ConstantInfo::Axiom(_)))
}

/// A registered rule's `[rewrite, prove]` keys, read from its admitted type: the
/// pattern it rewrites (oriented) and its stated left side. A refutation, an
/// unfolded definition and an unreadable shape are unkeyed.
fn simp_rule_keys(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    entry: &scope::simp::SimpEntry,
) -> [Option<SimpKey>; 2] {
    if entry.proof.is_none() && env.is_defn(&entry.declaration) == Some(true) {
        return [None, None];
    }
    let Some(statement) = env.statement(entry.proof.as_ref().unwrap_or(&entry.declaration)) else {
        return [None, None];
    };
    simp_type_keys(env, table, &statement.type_, entry.reverse, false)
}

/// If an unkeyed rule's oriented rewrite pattern is a flexible application
/// `?f a₁ … aₖ` (`k >= 1`) headed by a quantified parameter (`BVar`) whose
/// arguments contain no free locals (so Miller pattern abstraction cannot
/// apply and matching must use first-order approximation), return `k`.
fn simp_flexible_pattern_arity(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    type_: &Expr,
    reverse: bool,
) -> usize {
    let mut body = type_;
    let named = |text: &[&str]| Name::from_components(text.iter().copied());
    loop {
        match body.node() {
            ExprNode::ForallE { body: next, .. } => body = next,
            ExprNode::MData { expr, .. } => body = expr,
            ExprNode::App { .. } => {
                let (head, args) = simp_key_spine(body);
                if args.len() == 2
                    && matches!(head.node(), ExprNode::Const { name, .. }
                        if *name == named(&["autoParam"]) || *name == named(&["optParam"]))
                {
                    body = args[0];
                    continue;
                }
                break;
            }
            _ => break,
        }
    }
    let (head, args) = simp_key_spine(body);
    let pattern =
        match head.node() {
            ExprNode::Const { name, .. } if *name == named(&["Eq"]) && args.len() == 3 => {
                if reverse { args[2] } else { args[1] }
            }
            ExprNode::Const { name, .. } if *name == named(&["Iff"]) && args.len() == 2 => {
                if reverse {
                    args[1]
                } else {
                    args[0]
                }
            }
            ExprNode::Const { name, .. } if simp_key_unfolds(env, table, name) => return 0,
            _ => return 0,
        };
    if simp_key_noindex(pattern) {
        return 0;
    }
    let reduced = simp_key_head_beta(pattern);
    let (phead, pargs) = simp_key_spine(&reduced);
    if matches!(phead.node(), ExprNode::BVar { .. })
        && !pargs.is_empty()
        && pargs.iter().all(|arg| !arg.has_fvar())
    {
        pargs.len()
    } else {
        0
    }
}

/// If `term` has a rigid head that cannot beta-reduce, zeta-reduce, or
/// delta-unfold at `Abbreviations` transparency, return its exact application
/// arity (or `None` when the head may reduce/unfold into a larger application).
fn simp_rigid_app_arity(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    lctx: &LocalContext,
    term: &Expr,
    min_arity: usize,
) -> Option<usize> {
    let (head, args) = simp_key_spine(term);
    let rigid = match head.node() {
        ExprNode::Const { name, .. } => match env.find(name) {
            Some(
                ConstantInfo::Induct(_)
                | ConstantInfo::Ctor(_)
                | ConstantInfo::Axiom(_)
                | ConstantInfo::Opaque(_)
                | ConstantInfo::Thm(_),
            ) => true,
            Some(ConstantInfo::Defn(def)) => {
                let is_reducible = match table.get(name) {
                    Some(status) => status == crate::reducibility::Reducibility::Reducible,
                    None => def.hints == ReducibilityHints::Abbrev,
                };
                !is_reducible
            }
            _ => false,
        },
        ExprNode::FVar { id } => !lctx.find(id).is_some_and(|decl| decl.is_let()),
        ExprNode::Sort { .. } | ExprNode::ForallE { .. } => true,
        // A Nat literal expands only to `Nat.zero` (0 args) or `Nat.succ _` (1 arg).
        ExprNode::Lit { .. } => min_arity >= 2,
        _ => false,
    };
    rigid.then_some(args.len())
}

fn simp_type_keys(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    type_: &Expr,
    reverse: bool,
    propositional_only: bool,
) -> [Option<SimpKey>; 2] {
    let mut body = type_;
    let named = |text: &[&str]| Name::from_components(text.iter().copied());
    loop {
        match body.node() {
            ExprNode::ForallE { body: next, .. } => body = next,
            ExprNode::MData { expr, .. } => body = expr,
            ExprNode::App { .. } => {
                // Mirror `Expr.cleanupAnnotations`: header defaults (`:= by ...` / `:= val`)
                // wrap a local rule's type in `autoParam`/`optParam` around its `∀` telescope.
                let (head, args) = simp_key_spine(body);
                if args.len() == 2
                    && matches!(head.node(), ExprNode::Const { name, .. }
                        if *name == named(&["autoParam"]) || *name == named(&["optParam"]))
                {
                    body = args[0];
                    continue;
                }
                break;
            }
            _ => break,
        }
    }
    let (head, args) = simp_key_spine(body);
    let (forward, backward) = match head.node() {
        ExprNode::Const { name, .. } if *name == named(&["Eq"]) && args.len() == 3 => {
            (Some(args[1]), Some(args[2]))
        }
        ExprNode::Const { name, .. } if *name == named(&["Iff"]) && args.len() == 2 => {
            (Some(args[0]), Some(args[1]))
        }
        ExprNode::Const { name, .. } if *name == named(&["Not"]) && args.len() == 1 => {
            if let Some(lhs) = simp_bool_negated_eq_lhs(env, args[0]) {
                (Some(lhs), None)
            } else {
                (Some(args[0]), None)
            }
        }
        ExprNode::Const { name, levels } if *name == named(&["Ne"]) && args.len() == 3 => {
            if let Some(lhs) = simp_bool_ne_lhs(env, args[0], args[1], args[2]) {
                (Some(lhs), None)
            } else if !reverse
                && levels.len() == 1
                && simp_type_definitely_not_bool(env, table, args[0])
            {
                let eq_expr = equality::equation(
                    levels[0].clone(),
                    args[0].clone(),
                    args[1].clone(),
                    args[2].clone(),
                );
                return [simp_pattern_key(env, table, &eq_expr), None];
            } else {
                (None, None)
            }
        }
        // Conjunctive simp theorems and hypotheses (`P ∧ Q`) split into their conjuncts
        // during rule matching, matching `SimpTheorems.preprocess`; keep them unkeyed.
        ExprNode::Const { name, .. } if *name == named(&["And"]) && args.len() == 2 => (None, None),
        // A refutation `p → False` loses its premise binder above; keep it unkeyed.
        ExprNode::Const { name, .. } if *name == named(&["False"]) => (None, None),
        // A reducible conclusion may expose Eq/Iff instead of a proposition
        // fact. Keying the whole reduced conclusion would then exclude its
        // actual rewrite lhs. Leave that classification to the checked matcher.
        ExprNode::Const { name, .. } if simp_key_unfolds(env, table, name) => (None, None),
        ExprNode::Const { name, .. }
            if !propositional_only || simp_const_returns_prop(env, name, args.len()) =>
        {
            (Some(body), None)
        }
        _ => (None, None),
    };
    let pattern = if reverse { backward } else { forward };
    let key =
        |pattern: Option<&Expr>| pattern.and_then(|pattern| simp_pattern_key(env, table, pattern));
    [key(pattern), key(forward)]
}

/// Whether `name`'s declared type in `env` peels exactly `applied_arity`
/// leading `∀` binders to `Prop` (`Sort 0`). Lets `simp_local_rule_key` index
/// propositional locals (`0 < b`, `0 ≤ a + 1`, `b ∣ a`, ...) by head constant
/// while keeping non-Prop locals (`n : Nat`) unkeyed.
fn simp_const_returns_prop(env: &Environment, name: &Name, applied_arity: usize) -> bool {
    let Some(info) = env.find(name) else {
        return false;
    };
    let mut ty = &info.constant_val().type_;
    let mut binders = 0usize;
    while binders <= applied_arity {
        match ty.node() {
            ExprNode::ForallE { body, .. } => {
                ty = body;
                binders += 1;
            }
            ExprNode::MData { expr, .. } => ty = expr,
            ExprNode::Sort { level } => return binders == applied_arity && level.is_always_zero(),
            _ => return false,
        }
    }
    false
}

/// Whether `alpha` is a concrete non-reducible type application that cannot
/// reduce to `Bool` (so `Ne α a b` never fires `Bool.of_not_eq_true/false` and
/// exclusively rewrites `Eq α a b` to `False`).
fn simp_type_definitely_not_bool(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    alpha: &Expr,
) -> bool {
    let (head, _) = simp_key_spine(alpha);
    match head.node() {
        ExprNode::Const { name, .. } => {
            *name != Name::from_components(["Bool"])
                && !simp_key_unfolds(env, table, name)
                && matches!(
                    env.find(name),
                    Some(
                        ConstantInfo::Induct(_) | ConstantInfo::Axiom(_) | ConstantInfo::Opaque(_)
                    )
                )
        }
        _ => false,
    }
}

/// Whether `ty` is definitely a `Type u` (never `Prop`), so a non-let `FVar`
/// of type `ty` is never subject to proof irrelevance and cannot unify with any
/// distinct non-let `FVar`.
fn simp_type_is_definitely_non_prop(env: &Environment, ty: &Expr) -> bool {
    let ty = strip_outer_mdata(ty);
    if matches!(ty.node(), ExprNode::Sort { .. }) {
        return true;
    }
    let (head, _) = simp_key_spine(ty);
    let ExprNode::Const { name, .. } = head.node() else {
        return false;
    };
    let Some(info) = env.find(name) else {
        return false;
    };
    // Exclude 1-constructor inductives (structures / unit-like types), since
    // structure eta (`s =?= S.mk s.1 ...`) and unit-like eta (`u =?= Unit.unit`)
    // allow a bare `FVar` LHS to unify with constructor applications.
    let eligible = match info {
        ConstantInfo::Induct(ind) => ind.ctors.len() != 1,
        ConstantInfo::Axiom(_) | ConstantInfo::Opaque(_) => true,
        _ => false,
    };
    if !eligible {
        return false;
    }
    let mut sort = &info.constant_val().type_;
    let mut depth = 0usize;
    while depth < 64 {
        match sort.node() {
            ExprNode::ForallE { body, .. } => {
                sort = body;
                depth += 1;
            }
            ExprNode::MData { expr, .. } => sort = expr,
            ExprNode::Sort { level } => return level.is_never_zero(),
            _ => return false,
        }
    }
    false
}

/// Classify whether `term` can match an unquantified bare non-let `FVar` LHS
/// rule (at `Abbreviations` transparency).
fn simp_term_fvar_match_kind<'a>(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    lctx: &LocalContext,
    term: &'a Expr,
) -> FVarMatchKind<'a> {
    let stripped = strip_outer_mdata(term);
    match stripped.node() {
        ExprNode::FVar { id } => {
            if lctx.find(id).is_some_and(|decl| decl.value.is_none()) {
                return FVarMatchKind::Exact(id);
            }
            return FVarMatchKind::Any;
        }
        ExprNode::Lit { .. }
        | ExprNode::Sort { .. }
        | ExprNode::Lam { .. }
        | ExprNode::ForallE { .. } => return FVarMatchKind::None,
        _ => {}
    }
    let (head, _) = simp_key_spine(stripped);
    match head.node() {
        ExprNode::Const { name, .. } => match env.find(name) {
            Some(
                ConstantInfo::Induct(_)
                | ConstantInfo::Ctor(_)
                | ConstantInfo::Axiom(_)
                | ConstantInfo::Opaque(_)
                | ConstantInfo::Thm(_),
            ) => FVarMatchKind::None,
            Some(ConstantInfo::Defn(_)) if !simp_key_unfolds(env, table, name) => {
                FVarMatchKind::None
            }
            _ => FVarMatchKind::Any,
        },
        ExprNode::FVar { id } => {
            if lctx.find(id).is_some_and(|decl| decl.value.is_none()) {
                FVarMatchKind::None
            } else {
                FVarMatchKind::Any
            }
        }
        ExprNode::Lit { .. } | ExprNode::Sort { .. } | ExprNode::ForallE { .. } => {
            FVarMatchKind::None
        }
        _ => FVarMatchKind::Any,
    }
}

/// If `expr` is headed by a constant that cannot unfold at default transparency
/// (`Induct`/`Ctor`/`Axiom`/`Opaque`/`Thm`), return its name. Two propositions
/// headed by distinct strictly-rigid constants can never be definitionally equal.
fn simp_strictly_rigid_const_head<'a>(env: &Environment, expr: &'a Expr) -> Option<&'a Name> {
    let (head, _) = simp_key_spine(expr);
    let ExprNode::Const { name, .. } = head.node() else {
        return None;
    };
    matches!(
        env.find(name),
        Some(
            ConstantInfo::Induct(_)
                | ConstantInfo::Ctor(_)
                | ConstantInfo::Axiom(_)
                | ConstantInfo::Opaque(_)
                | ConstantInfo::Thm(_)
        )
    )
    .then_some(name)
}

/// Whether `env` declares the canonical `Bool.of_not_eq_true` / `Bool.of_not_eq_false`
/// helper (`{b : Bool} → ¬(b = true) → b = false` or symmetric).
fn simp_has_bool_of_not_eq(env: &Environment, name: &Name) -> bool {
    let Some(info) = env.find(name) else {
        return false;
    };
    if matches!(info, ConstantInfo::Axiom(a) if a.is_unsafe)
        || matches!(info, ConstantInfo::Defn(d) if d.safety != DefinitionSafety::Safe)
    {
        return false;
    }
    let val = info.constant_val();
    if !val.level_params.is_empty() {
        return false;
    }
    let ExprNode::ForallE {
        binder_type: b_ty,
        body: rest,
        ..
    } = val.type_.node()
    else {
        return false;
    };
    if !matches!(b_ty.node(), ExprNode::Const { name, levels }
        if *name == Name::from_components(["Bool"]) && levels.is_empty())
    {
        return false;
    }
    matches!(rest.node(), ExprNode::ForallE { .. })
}

fn simp_bool_ne_lhs<'a>(
    env: &Environment,
    alpha: &Expr,
    lhs: &'a Expr,
    rhs: &Expr,
) -> Option<&'a Expr> {
    if !matches!(alpha.node(), ExprNode::Const { name, levels }
        if *name == Name::from_components(["Bool"]) && levels.is_empty())
    {
        return None;
    }
    let ExprNode::Const { name, levels } = rhs.node() else {
        return None;
    };
    if !levels.is_empty() {
        return None;
    }
    if *name == Name::from_components(["Bool", "true"])
        && simp_has_bool_of_not_eq(env, &Name::from_components(["Bool", "of_not_eq_true"]))
    {
        return Some(lhs);
    }
    if *name == Name::from_components(["Bool", "false"])
        && simp_has_bool_of_not_eq(env, &Name::from_components(["Bool", "of_not_eq_false"]))
    {
        return Some(lhs);
    }
    None
}

fn simp_bool_negated_eq_lhs<'a>(env: &Environment, proposition: &'a Expr) -> Option<&'a Expr> {
    let (head, args) = simp_key_spine(proposition);
    if matches!(head.node(), ExprNode::Const { name, .. } if *name == Name::from_components(["Eq"]))
        && args.len() == 3
    {
        return simp_bool_ne_lhs(env, args[0], args[1], args[2]);
    }
    None
}

/// Conservatively return `false` only when `domain` is a fully applied constant whose
/// declared result sort is strictly above `Prop` (`Sort (Succ _)`, e.g. `Option α`, `Nat`,
/// `Bool`), avoiding polluting `simp_visited_target_index` with non-`Prop` quantifier domains.
fn simp_domain_may_be_prop(env: &Environment, mut domain: &Expr) -> bool {
    loop {
        match domain.node() {
            ExprNode::ForallE { body, .. } => domain = body,
            ExprNode::MData { expr, .. } => domain = expr,
            _ => break,
        }
    }
    let (head, args) = simp_key_spine(domain);
    if let ExprNode::Const { name, levels } = head.node()
        && let Some(info) = env.find(name)
        && info.constant_val().level_params.len() == levels.len()
    {
        let mut ty = &info.constant_val().type_;
        let mut arity = 0usize;
        loop {
            match ty.node() {
                ExprNode::ForallE { body, .. } => {
                    arity += 1;
                    ty = body;
                }
                ExprNode::MData { expr, .. } => ty = expr,
                _ => break,
            }
        }
        if arity == args.len()
            && let ExprNode::Sort { level } = ty.node()
            && matches!(level.normalize().view(), LevelView::Succ(_))
        {
            return false;
        }
    }
    true
}

/// A pattern's rigid head and argument keys. A head the pin's key path would
/// reduce at reducible transparency (an abbreviation other than a structure
/// projection) and numerals, which the pin keys as literals, stay unkeyed.
fn simp_pattern_key(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    pattern: &Expr,
) -> Option<SimpKey> {
    if simp_key_noindex(pattern) {
        return None;
    }
    let pattern = simp_key_eta_reduce(&simp_key_head_beta(pattern), 0);
    let (head, args) = simp_key_spine(&pattern);
    match head.node() {
        // The pin keys a `∀` as `.arrow` followed by its domain (and we also key its
        // body): `false_implies`, `forall_false`, `true_implies`, `and_imp`, `implies_true`,
        // `imp_false`, `imp_not_self` are only retrieved when a matching `∀` domain/body
        // exists in the target.
        ExprNode::ForallE {
            binder_type, body, ..
        } if args.is_empty() => {
            let mut keys = vec![
                simp_rule_arg_key(env, table, binder_type, 0),
                simp_rule_arg_key(env, table, body, 0),
            ];
            while keys.last() == Some(&SimpArgKey::Any) {
                keys.pop();
            }
            return Some(SimpKey::new(simp_arrow_key(), 2, keys, false));
        }
        ExprNode::Lam { .. } if args.is_empty() => {
            return Some(SimpKey::new(simp_other_key(), 0, Vec::new(), false));
        }
        ExprNode::Const { .. } => {}
        _ => return None,
    }
    let args: Vec<Expr> = args.into_iter().cloned().collect();
    simp_constant_key(env, table, head, &args, 0)
}

/// `term`, an application of a reducible head, unfolded with its actual arguments and
/// beta-reduced through at most 8 reducible heads, as the pin's `whnfR` reduces a target node
/// before keying it. `None` where the result may still reduce in ways this does not
/// perform: a recursor, quotient or matcher head, a projection. An application too short
/// to unfold is returned as it stands, its head still reducible: unfolding it would give a
/// lambda, which the pin's `reduceUntilBadKey` does not key, so the pin keys this term.
/// A local head is returned for the caller to key: only one without a value is rigid. A
/// sort head is returned too. The pin stops one unfolding short of a sort (a "bad key")
/// and keys the reducible head itself, but no rule key here is rooted at a reducible
/// constant, so both admit exactly the unkeyed rules.
fn simp_key_unfold_reducible(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    term: &Expr,
) -> Option<Expr> {
    let mut term = term.clone();
    for _ in 0..8 {
        let (head, args) = simp_key_spine(&term);
        let ExprNode::Const { name, .. } = head.node() else {
            break;
        };
        if !simp_key_unfolds(env, table, name) {
            break;
        }
        let Some(ConstantInfo::Defn(definition)) = env.find(name) else {
            return None;
        };
        let mut body = &definition.value;
        let mut parameters = 0usize;
        while let ExprNode::Lam { body: next, .. } = body.node() {
            if parameters == args.len() {
                // A partial application unfolds to a lambda, which the pin's
                // `reduceUntilBadKey` refuses as a key: it keeps this term.
                return Some(term);
            }
            body = next;
            parameters += 1;
        }
        let substituted: Vec<Expr> = args[..parameters]
            .iter()
            .map(|arg| (*arg).clone())
            .collect();
        let reduced = body.subst_loose(0, &substituted).ok()?;
        term = args[parameters..]
            .iter()
            .fold(reduced, |function, arg| Expr::app(function, (*arg).clone()));
        term = simp_key_head_beta(&term);
    }
    let (head, _) = simp_key_spine(&term);
    match head.node() {
        ExprNode::Const { name, .. } => {
            let stuck = matches!(
                env.find(name),
                Some(ConstantInfo::Rec(_) | ConstantInfo::Quot(_))
            ) || simp_key_unfolds(env, table, name)
                || matches!(name.leaf_view(), LeafView::Str(text)
                    if text.starts_with("match_") || text == "casesOn" || text == "rec")
                || env.find(name).is_none();
            (!stuck).then_some(term)
        }
        ExprNode::ForallE { .. }
        | ExprNode::Lit { .. }
        | ExprNode::FVar { .. }
        | ExprNode::Sort { .. } => Some(term),
        _ => None,
    }
}

/// `pattern` with a head beta redex reduced, as the pin's `DiscrTree.mkPath` reduces it before
/// keying: `Fin.induction_zero` states `(fun i => Fin.induction zero hs i) 0 = zero`, and was
/// unkeyed and tried at every node of every target. At most 8 redexes; a substitution this
/// cannot perform leaves the pattern as it is (unkeyed).
fn simp_key_head_beta(pattern: &Expr) -> Expr {
    let mut pattern = pattern.clone();
    for _ in 0..8 {
        let (head, args) = simp_key_spine(&pattern);
        let ExprNode::Lam { body, .. } = head.node() else {
            break;
        };
        let Some((first, rest)) = args.split_first() else {
            break;
        };
        let Ok(reduced) = body.subst_loose(0, std::slice::from_ref(*first)) else {
            break;
        };
        pattern = rest
            .iter()
            .fold(reduced, |function, arg| Expr::app(function, (*arg).clone()));
    }
    pattern
}

fn simp_key_strip_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

/// Strip eta-redexes (`fun x => f x` where `x` does not occur in `f`), matching
/// how Lean's `Simp` / `DiscrTree` normalizes eta-reducible lambdas when keying
/// arguments: `fun a => pure a` keys as `Pure.pure` (matching `bind_pure`),
/// while non-eta-reducible lambdas like `fun a => a` keep `SimpArgKey::Lam`.
fn simp_key_eta_reduce(expr: &Expr, depth: usize) -> Expr {
    if depth >= 8 {
        return expr.clone();
    }
    let stripped = simp_key_strip_mdata(expr);
    let ExprNode::Lam { body, .. } = stripped.node() else {
        return expr.clone();
    };
    let reduced_body = simp_key_eta_reduce(body, depth + 1);
    let body = simp_key_strip_mdata(&reduced_body);
    let ExprNode::App { f, a } = body.node() else {
        return expr.clone();
    };
    if !matches!(simp_key_strip_mdata(a).node(), ExprNode::BVar { idx: 0 }) || f.has_loose_bvar(0) {
        return expr.clone();
    }
    // `BVar(0)` does not occur in `f`, so substituting a dummy at index 0
    // lowers every remaining loose `BVar(k + 1)` to `BVar(k)`.
    match f.subst_loose(0, &[Expr::sort(Level::zero())]) {
        Ok(lowered) => simp_key_eta_reduce(&lowered, depth + 1),
        Err(_) => expr.clone(),
    }
}

/// The pin's `.arrow` key, which every `∀` is indexed under (dependent or not), and a rule
/// rooted at one is keyed by.
fn simp_arrow_key() -> Name {
    Name::from_components(["«arrow»"])
}

/// The pin's `.other` key: a `fun` in the target or a rule rooted at one, and in the target
/// an application headed by a metavariable, which the pin's `getMatch` keys as `.other` too.
/// An `.other` node retrieves no `.arrow` rule, and an `.arrow` node no `.other` rule.
fn simp_other_key() -> Name {
    Name::from_components(["«other»"])
}

/// The key of `head args` with a constant head, as the pin's `whnfR` reaches it: a
/// reducible head is unfolded with the actual arguments substituted for its parameters
/// (`Nat.Coprime m n` is keyed as `Eq Nat (Nat.gcd …) 1`, `a > b` under `LT.lt`), through at
/// most 8 reducible heads. Only heads are substituted, never terms: a parameter used as an
/// argument becomes that argument, and one used as the head resolves to the argument's head.
/// `None` where the result is not keyed: a partial application (a `fun`), a numeral, or a
/// head that is still a bound variable.
fn simp_constant_key(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    head: &Expr,
    args: &[Expr],
    depth: usize,
) -> Option<SimpKey> {
    const MAX_UNFOLDINGS: usize = 8;
    let ExprNode::Const { name, .. } = head.node() else {
        return None;
    };
    if *name == Name::from_components(["OfNat", "ofNat"]) {
        // `OfNat.ofNat Nat n _` can also match a raw `Literal::Nat(n)` (or `Nat.zero`/`Nat.succ`),
        // so leave Nat or polymorphic `OfNat.ofNat` patterns unkeyed. A rigid non-`Nat`
        // carrier (e.g. `BitVec`, `Int`, `Fin`, `UInt*`, `Int*`) can never match a raw `Nat`
        // literal, so key it directly under `OfNat.ofNat` (without unfolding the class projection)
        // to avoid trying rules like `BitVec.ofNat_eq_ofNat` on every node in the file.
        let rigid_non_nat = args.len() == 3 && {
            let (ty_head, _) = simp_key_spine(&args[0]);
            matches!(
                ty_head.node(),
                ExprNode::Const { name: ty_name, .. }
                    if *ty_name != Name::from_components(["Nat"])
                        && !simp_key_unfolds(env, table, ty_name)
                        && matches!(env.find(ty_name), Some(ConstantInfo::Induct(_)))
            )
        };
        if !rigid_non_nat {
            return None;
        }
        let arguments: Vec<&Expr> = args.iter().collect();
        let mut keys = simp_key_arguments(env, table, name, &arguments, 0);
        while keys.last() == Some(&SimpArgKey::Any) {
            keys.pop();
        }
        return Some(SimpKey::new(name.clone(), args.len(), keys, depth > 0));
    }
    if !simp_key_unfolds(env, table, name) {
        let arguments: Vec<&Expr> = args.iter().collect();
        let mut keys = simp_key_arguments(env, table, name, &arguments, 0);
        while keys.last() == Some(&SimpArgKey::Any) {
            keys.pop();
        }
        return Some(SimpKey::new(name.clone(), args.len(), keys, depth > 0));
    }
    if depth == MAX_UNFOLDINGS {
        return None;
    }
    let Some(ConstantInfo::Defn(definition)) = env.find(name) else {
        return None;
    };
    let mut body = &definition.value;
    let mut parameters = 0usize;
    loop {
        match body.node() {
            ExprNode::Lam { body: next, .. } => {
                body = next;
                parameters += 1;
            }
            ExprNode::MData { expr, .. } => body = expr,
            _ => break,
        }
    }
    if args.len() < parameters {
        return None;
    }
    // A loose bound variable of the body is a parameter; the outermost is index 0.
    let actual = |expr: &Expr| -> Expr {
        match expr.node() {
            ExprNode::BVar { idx } => usize::try_from(*idx)
                .ok()
                .and_then(|idx| parameters.checked_sub(idx + 1))
                .map_or_else(|| expr.clone(), |parameter| args[parameter].clone()),
            _ => expr.clone(),
        }
    };
    let (body_head, body_args) = simp_key_spine(body);
    let resolved_head = actual(body_head);
    let (next_head, head_args) = simp_key_spine(&resolved_head);
    let next_args: Vec<Expr> = head_args
        .into_iter()
        .cloned()
        .chain(body_args.into_iter().map(actual))
        .chain(args[parameters..].iter().cloned())
        .collect();
    simp_constant_key(env, table, next_head, &next_args, depth + 1)
}

/// The argument keys of a pattern `head args`, at the positions the pin's key
/// reads: an instance argument never, an implicit one only when it is a type, an
/// explicit one unless it may be a proof. A position counts only where the
/// binder type, read at the actual type arguments, shows that statically; an
/// undecided position is left open, as `Any`.
fn simp_key_arguments(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    head: &Name,
    args: &[&Expr],
    level: usize,
) -> Vec<SimpArgKey> {
    simp_key_argument_visibility(env, head, args)
        .into_iter()
        .zip(args)
        .map(|(keyed, arg)| {
            if keyed {
                simp_rule_arg_key(env, table, arg, level)
            } else {
                SimpArgKey::Any
            }
        })
        .collect()
}

/// Keep ignored proof, instance and non-type implicit arguments out of both
/// the cached key and the configuration-sensitive retrieval check.
fn simp_key_argument_visibility(env: &Environment, head: &Name, args: &[&Expr]) -> Vec<bool> {
    let Some(info) = env.find(head) else {
        return Vec::new();
    };
    let mut binders: Vec<&Expr> = Vec::new();
    let mut keys = Vec::new();
    let mut type_ = &info.constant_val().type_;
    while keys.len() < args.len() {
        match type_.node() {
            ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } => {
                let keyed = match binder_info {
                    BinderInfo::InstImplicit => false,
                    BinderInfo::Implicit | BinderInfo::StrictImplicit => {
                        simp_key_is_sort(binder_type)
                    }
                    BinderInfo::Default => {
                        !simp_key_arg_is_proof(env, binder_type, &binders, args, args[keys.len()])
                    }
                };
                keys.push(keyed);
                binders.push(binder_type);
                type_ = body;
            }
            ExprNode::MData { expr, .. } => type_ = expr,
            _ => break,
        }
    }
    keys
}

/// Whether an explicit argument is certainly a proof, which the pin's key never reads
/// (`DiscrTree.ignoreArg` asks `isProof`): its binder type, read at the actual type
/// arguments, is a proposition, or its own head is a theorem or returns one's statement.
/// Undecided is not a proof, as the pin's `isProof` answers false for a type it cannot yet
/// see: `ite c a b` at `Eq`'s side is keyed, so `ite_eq_left_iff` is never tried at
/// `List.length xs = List.length ys`.
fn simp_key_arg_is_proof(
    env: &Environment,
    binder_type: &Expr,
    binders: &[&Expr],
    args: &[&Expr],
    arg: &Expr,
) -> bool {
    let returns_prop = |name: &Name| {
        env.find(name).is_some_and(|info| {
            let mut result = &info.constant_val().type_;
            loop {
                match result.node() {
                    ExprNode::ForallE { body, .. } => result = body,
                    ExprNode::MData { expr, .. } => result = expr,
                    _ => break matches!(result.node(), ExprNode::Sort { level } if level.is_zero()),
                }
            }
        })
    };
    // A type is a proposition when its head returns `Prop`; a `∀` is one when its body is.
    let is_proposition = |type_: &Expr| {
        let mut type_ = type_;
        while let ExprNode::ForallE { body, .. } | ExprNode::MData { expr: body, .. } = type_.node()
        {
            type_ = body;
        }
        match simp_key_spine(type_).0.node() {
            ExprNode::Const { name, .. } => returns_prop(name),
            ExprNode::BVar { idx } => usize::try_from(*idx)
                .ok()
                .and_then(|idx| binders.len().checked_sub(idx + 1))
                .and_then(|binder| args.get(binder))
                .is_some_and(|actual| match simp_key_spine(actual).0.node() {
                    ExprNode::Const { name, .. } => returns_prop(name),
                    _ => false,
                }),
            _ => false,
        }
    };
    if is_proposition(binder_type) {
        return true;
    }
    let ExprNode::Const { name, .. } = simp_key_spine(arg).0.node() else {
        return false;
    };
    match env.find(name) {
        Some(ConstantInfo::Thm(_)) => true,
        Some(info) => {
            let mut result = &info.constant_val().type_;
            while let ExprNode::ForallE { body, .. } | ExprNode::MData { expr: body, .. } =
                result.node()
            {
                result = body;
            }
            matches!(simp_key_spine(result).0.node(), ExprNode::Const { name, .. } if returns_prop(name))
        }
        None => false,
    }
}

fn simp_key_is_sort(type_: &Expr) -> bool {
    matches!(
        simp_key_spine(simp_key_without_out_param(type_)).0.node(),
        ExprNode::Sort { .. }
    )
}

/// `outParam T` and `semiOutParam T` are `T` (reducible identities in `Init.Prelude`).
fn simp_key_without_out_param(type_: &Expr) -> &Expr {
    match simp_key_spine(type_) {
        (head, args)
            if args.len() == 1
                && matches!(head.node(), ExprNode::Const { name, .. }
                    if *name == Name::from_components(["outParam"])
                        || *name == Name::from_components(["semiOutParam"])) =>
        {
            args[0]
        }
        _ => type_,
    }
}

/// A rule's argument key: a numeral's value, the rigid constant the pin's key fixes
/// there, or `Any` for a pattern variable, a reducible head, and the `Nat` offsets
/// (`n + 1`, `Nat.succ n`) the pin leaves open as stars.
fn simp_rule_arg_key(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    arg: &Expr,
    level: usize,
) -> SimpArgKey {
    if simp_key_noindex(arg) {
        return SimpArgKey::Any;
    }
    let arg = simp_key_eta_reduce(&simp_key_head_beta(arg), 0);
    let arg = match simp_key_spine(&arg).0.node() {
        ExprNode::Const { name, .. } if simp_key_unfolds(env, table, name) => {
            simp_key_unfold_reducible(env, table, &arg)
                .map(|unfolded| simp_key_eta_reduce(&unfolded, 0))
                .unwrap_or(arg)
        }
        _ => arg,
    };
    if let Some(value) = simp_key_numeral(&arg) {
        return SimpArgKey::Lit(value);
    }
    let (head, args) = simp_key_spine(&arg);
    match head.node() {
        ExprNode::Lam { body, .. } if args.is_empty() => {
            simp_key_lambda_arg(env, table, None, body, level)
        }
        ExprNode::ForallE {
            binder_type, body, ..
        } if args.is_empty() => {
            if level + 1 >= SIMP_KEY_LEVELS {
                SimpArgKey::ArrowAny
            } else {
                SimpArgKey::Arrow(
                    Box::new(simp_rule_arg_key(env, table, binder_type, level + 1)),
                    Box::new(simp_rule_arg_key(env, table, body, level + 1)),
                )
            }
        }
        ExprNode::Sort { .. } if args.is_empty() => SimpArgKey::Sort,
        ExprNode::Const { name, .. }
            if simp_key_is_partial_projection(env, table, name, args.len()) =>
        {
            SimpArgKey::Lam
        }
        ExprNode::Const { name, .. }
            if !simp_key_is_numeral_or_offset(name, &args)
                && !simp_key_unfolds(env, table, name) =>
        {
            if level + 1 >= SIMP_KEY_LEVELS {
                return SimpArgKey::Const(name.clone());
            }
            let mut keys = simp_key_arguments(env, table, name, &args, level + 1);
            while keys.last() == Some(&SimpArgKey::Any) {
                keys.pop();
            }
            if keys.is_empty() {
                SimpArgKey::Const(name.clone())
            } else {
                SimpArgKey::App(name.clone(), keys)
            }
        }
        ExprNode::Proj {
            struct_name, idx, ..
        } => {
            if let Ok(idx) = usize::try_from(*idx)
                && let Some(projection) = simp_projection_function_in(env, struct_name, idx)
                && projection != Name::from_components(["OfNat", "ofNat"])
            {
                SimpArgKey::Const(projection)
            } else {
                SimpArgKey::Any
            }
        }
        _ => SimpArgKey::Any,
    }
}

/// A `no_index` term: the pin's `DiscrTree.hasNoindexAnnotation`, an `mdata` holding exactly
/// `noindex := true`, which its key path reads as a star (`pushArgs`).
fn simp_key_noindex(expr: &Expr) -> bool {
    matches!(expr.node(), ExprNode::MData { data, .. }
        if data.len() == 1 && data.get_bool(&Name::from_components(["noindex"]), false))
}

/// The value of a numeral as the pin's `DiscrTree` reads one (`isNumeral`,
/// `toNatLit?`): a raw literal, `OfNat.ofNat _ n _` over a numeral, `Nat.zero`,
/// and `Nat.succ` of a numeral whose value fits a word.
fn simp_key_numeral(expr: &Expr) -> Option<fln_core::expr::NatLit> {
    let (head, args) = simp_key_spine(expr);
    let named = |name: &Name, text: [&str; 2]| crate::is_spelled(name, &text);
    match (head.node(), args.as_slice()) {
        (
            ExprNode::Lit {
                literal: fln_core::expr::Literal::Nat(value),
            },
            [],
        ) => Some(value.clone()),
        (ExprNode::Const { name, .. }, [_, value, _]) if named(name, ["OfNat", "ofNat"]) => {
            simp_key_numeral(value)
        }
        (ExprNode::Const { name, .. }, []) if named(name, ["Nat", "zero"]) => {
            Some(fln_core::expr::NatLit::from_u64(0))
        }
        (ExprNode::Const { name, .. }, [value]) if named(name, ["Nat", "succ"]) => {
            let value = simp_key_numeral(value)?.to_u64()?.checked_add(1)?;
            Some(fln_core::expr::NatLit::from_u64(value))
        }
        _ => None,
    }
}

fn simp_key_is_numeral_or_offset(name: &Name, args: &[&Expr]) -> bool {
    let named = |text: &[&str]| crate::is_spelled(name, text);
    if named(&["OfNat", "ofNat"]) || named(&["Nat", "zero"]) || named(&["Nat", "succ"]) {
        return true;
    }
    (named(&["HAdd", "hAdd"]) || named(&["Add", "add"]) || named(&["Nat", "add"]))
        && args.last().is_some_and(|last| {
            let (head, _) = simp_key_spine(last);
            match head.node() {
                ExprNode::Lit { .. } => true,
                ExprNode::Const { name, .. } => crate::is_spelled(name, &["OfNat", "ofNat"]),
                _ => false,
            }
        })
}

/// A target's argument key: a numeral's value, its rigid constant head, `Other` for
/// a parameter or a sort, and `Any` for whatever may reduce or unify further (an
/// unread `Nat.succ`, a reducible head, a let-bound local, a binder, a metavariable).
fn simp_target_arg_key(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    lctx: &LocalContext,
    arg: &Expr,
    level: usize,
) -> SimpArgKey {
    simp_target_arg_key_with_bvar(env, table, lctx, arg, level, false)
}

fn simp_target_arg_key_with_bvar(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    lctx: &LocalContext,
    arg: &Expr,
    level: usize,
    bvar_rigid: bool,
) -> SimpArgKey {
    let arg = simp_key_eta_reduce(arg, 0);
    let arg = match simp_key_spine(&arg).0.node() {
        ExprNode::Const { name, .. } if simp_key_unfolds(env, table, name) => {
            simp_key_unfold_reducible(env, table, &arg)
                .map(|unfolded| simp_key_eta_reduce(&unfolded, 0))
                .unwrap_or(arg)
        }
        _ => arg,
    };
    if let Some(value) = simp_key_numeral(&arg) {
        return SimpArgKey::Lit(value);
    }
    let (head, args) = simp_key_spine(&arg);
    match head.node() {
        ExprNode::Const { name, .. } => {
            if simp_key_is_partial_projection(env, table, name, args.len()) {
                SimpArgKey::Lam
            } else if crate::is_spelled(name, &["OfNat", "ofNat"])
                // A `Nat.succ` whose value is not read here may still be a numeral.
                || crate::is_spelled(name, &["Nat", "succ"])
                || simp_key_unfolds(env, table, name)
            {
                SimpArgKey::Any
            } else if level + 1 >= SIMP_KEY_LEVELS || args.is_empty() {
                SimpArgKey::Const(name.clone())
            } else {
                // Every position: the rule's key leaves open the ones the pin ignores.
                SimpArgKey::App(
                    name.clone(),
                    args.iter()
                        .map(|arg| {
                            simp_target_arg_key_with_bvar(
                                env,
                                table,
                                lctx,
                                arg,
                                level + 1,
                                bvar_rigid,
                            )
                        })
                        .collect(),
                )
            }
        }
        ExprNode::Lam { body, .. } if args.is_empty() => {
            simp_key_lambda_arg(env, table, Some(lctx), body, level)
        }
        ExprNode::ForallE {
            binder_type, body, ..
        } if args.is_empty() => {
            if level + 1 >= SIMP_KEY_LEVELS {
                SimpArgKey::ArrowAny
            } else {
                SimpArgKey::Arrow(
                    Box::new(simp_target_arg_key_with_bvar(
                        env,
                        table,
                        lctx,
                        binder_type,
                        level + 1,
                        bvar_rigid,
                    )),
                    Box::new(simp_target_arg_key_with_bvar(
                        env,
                        table,
                        lctx,
                        body,
                        level + 1,
                        false,
                    )),
                )
            }
        }
        ExprNode::Proj {
            struct_name,
            idx,
            expr,
        } if simp_proj_receiver_is_stuck(env, table, lctx, expr, bvar_rigid, 0) => {
            if let Ok(idx) = usize::try_from(*idx)
                && let Some(projection) = simp_projection_function_in(env, struct_name, idx)
                && let Some(ConstantInfo::Induct(structure)) = env.find(struct_name)
            {
                if projection == Name::from_components(["OfNat", "ofNat"]) {
                    SimpArgKey::Any
                } else if level + 1 >= SIMP_KEY_LEVELS {
                    SimpArgKey::Const(projection)
                } else {
                    let mut keys = vec![SimpArgKey::Any; structure.num_params as usize];
                    keys.push(simp_target_arg_key_with_bvar(
                        env,
                        table,
                        lctx,
                        expr,
                        level + 1,
                        bvar_rigid,
                    ));
                    keys.extend(args.iter().map(|arg| {
                        simp_target_arg_key_with_bvar(env, table, lctx, arg, level + 1, bvar_rigid)
                    }));
                    SimpArgKey::App(projection, keys)
                }
            } else {
                SimpArgKey::Other
            }
        }
        ExprNode::FVar { id } => match lctx.find(id) {
            Some(local) if local.value.is_none() => SimpArgKey::Other,
            _ => SimpArgKey::Any,
        },
        ExprNode::BVar { .. } if bvar_rigid => SimpArgKey::Other,
        ExprNode::Sort { .. } if args.is_empty() => SimpArgKey::Sort,
        ExprNode::Sort { .. } => SimpArgKey::Other,
        _ => SimpArgKey::Any,
    }
}

/// The projection function behind a primitive projection: the structure's
/// constructor field name at `idx`, after its parameters.
fn simp_projection_function_in(env: &Environment, structure: &Name, idx: usize) -> Option<Name> {
    let ConstantInfo::Induct(inductive) = env.find(structure)? else {
        return None;
    };
    let [constructor] = inductive.ctors.as_slice() else {
        return None;
    };
    let ConstantInfo::Ctor(constructor) = env.find(constructor)? else {
        return None;
    };
    let mut type_ = &constructor.base.type_;
    let mut index = 0usize;
    while let ExprNode::ForallE {
        binder_name, body, ..
    } = type_.node()
    {
        if index == constructor.num_params as usize + idx {
            return match binder_name.leaf_view() {
                LeafView::Str(field) => Some(Name::str(structure.clone(), field)),
                _ => None,
            };
        }
        index += 1;
        type_ = body;
    }
    None
}

/// Whether `expr`, the receiver of a primitive `ExprNode::Proj`, cannot reduce
/// to a constructor at reducible transparency (matching Lean 4's `DiscrTree`,
/// where stuck `.proj s i a` is keyed as `.proj s i nargs` rather than `.star`
/// and therefore never admits structure-constructor rules like `BitVec.toNat_ofFin`
/// via structure eta).
fn simp_proj_receiver_is_stuck(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    lctx: &LocalContext,
    expr: &Expr,
    bvar_rigid: bool,
    depth: usize,
) -> bool {
    if depth >= 8 {
        return false;
    }
    let (head, args) = simp_key_spine(expr);
    match head.node() {
        ExprNode::FVar { id } => lctx.find(id).is_some_and(|local| local.value.is_none()),
        ExprNode::BVar { .. } => bvar_rigid,
        ExprNode::Proj { expr: inner, .. } => {
            simp_proj_receiver_is_stuck(env, table, lctx, inner, bvar_rigid, depth + 1)
        }
        ExprNode::Const { name, .. } => match env.find(name) {
            Some(ConstantInfo::Axiom(_) | ConstantInfo::Opaque(_) | ConstantInfo::Induct(_)) => {
                true
            }
            Some(ConstantInfo::Defn(def)) => {
                if simp_key_unfolds(env, table, name)
                    || matches!(
                        name.leaf_view(),
                        LeafView::Str(s)
                            if s.starts_with("match_")
                                || matches!(
                                    s,
                                    "casesOn" | "rec" | "recOn" | "brecOn" | "binductionOn"
                                )
                    )
                {
                    return false;
                }
                let mut body = &def.value;
                while let ExprNode::Lam { body: inner, .. } = body.node() {
                    body = inner;
                }
                if matches!(body.node(), ExprNode::Proj { .. }) {
                    args.last().is_some_and(|arg| {
                        simp_proj_receiver_is_stuck(env, table, lctx, arg, bvar_rigid, depth + 1)
                    })
                } else {
                    true
                }
            }
            _ => false,
        },
        _ => false,
    }
}

/// Key a single-binder lambda argument by its rigid non-reducible body head (and
/// its keyed arguments when within [`SIMP_KEY_LEVELS`]) when one is fixed
/// (e.g. `fun _ => Pure.pure ...` -> `LamHead`/`LamApp`), or on the target side
/// `LamOther` when the body is headed by a rigid non-let local of non-Prop,
/// non-unit-like type (e.g. `fun _ => y` in `g <*> y`) or a `Sort`.
/// Falls back to wildcard `SimpArgKey::Lam` for variables, nested lambdas,
/// reducible defs, numerals/offsets, partial projections, or 0-field constructors.
fn simp_key_lambda_arg(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    lctx: Option<&LocalContext>,
    body: &Expr,
    level: usize,
) -> SimpArgKey {
    let body = simp_key_head_beta(body);
    if simp_key_noindex(&body) || simp_key_numeral(&body).is_some() {
        return SimpArgKey::Lam;
    }
    let (head, args) = simp_key_spine(&body);
    match head.node() {
        ExprNode::ForallE {
            binder_type, body, ..
        } if args.is_empty() => {
            if level + 1 >= SIMP_KEY_LEVELS {
                SimpArgKey::LamHead(simp_arrow_key())
            } else {
                let (dom, bod) = match lctx {
                    Some(lctx) => (
                        simp_target_arg_key_with_bvar(
                            env,
                            table,
                            lctx,
                            binder_type,
                            level + 1,
                            false,
                        ),
                        simp_target_arg_key_with_bvar(env, table, lctx, body, level + 1, false),
                    ),
                    None => (
                        simp_rule_arg_key(env, table, binder_type, level + 1),
                        simp_rule_arg_key(env, table, body, level + 1),
                    ),
                };
                if dom == SimpArgKey::Any && bod == SimpArgKey::Any {
                    SimpArgKey::LamHead(simp_arrow_key())
                } else {
                    SimpArgKey::LamApp(simp_arrow_key(), vec![dom, bod])
                }
            }
        }
        ExprNode::Const { name, .. } => {
            if simp_key_is_numeral_or_offset(name, &args)
                || simp_key_unfolds(env, table, name)
                || simp_key_is_partial_projection(env, table, name, args.len())
                || matches!(
                    env.find(name),
                    Some(ConstantInfo::Ctor(ctor)) if ctor.num_fields == 0
                )
            {
                return SimpArgKey::Lam;
            }
            if level + 1 >= SIMP_KEY_LEVELS || args.is_empty() {
                return SimpArgKey::LamHead(name.clone());
            }
            let keys = match lctx {
                Some(lctx) => args
                    .iter()
                    .map(|arg| {
                        simp_target_arg_key_with_bvar(env, table, lctx, arg, level + 1, false)
                    })
                    .collect(),
                None => {
                    let mut keys = simp_key_arguments(env, table, name, &args, level + 1);
                    while keys.last() == Some(&SimpArgKey::Any) {
                        keys.pop();
                    }
                    keys
                }
            };
            if keys.is_empty() {
                SimpArgKey::LamHead(name.clone())
            } else {
                SimpArgKey::LamApp(name.clone(), keys)
            }
        }
        ExprNode::FVar { id } => {
            let Some(lctx) = lctx else {
                return SimpArgKey::Lam;
            };
            match lctx.find(id) {
                Some(local)
                    if local.value.is_none()
                        && !simp_key_type_may_be_prop_or_unit(
                            env,
                            table,
                            lctx,
                            &local.type_,
                            0,
                        ) =>
                {
                    SimpArgKey::LamOther
                }
                _ => SimpArgKey::Lam,
            }
        }
        ExprNode::Sort { .. } if lctx.is_some() => SimpArgKey::LamOther,
        _ => SimpArgKey::Lam,
    }
}

/// Conservatively checks whether `type_` might reduce to `Prop` or a 0-field
/// unit-like structure (where proof irrelevance or unit-eta could equate a rigid
/// local `FVar` with a constant-headed expression).
fn simp_key_type_may_be_prop_or_unit(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    lctx: &LocalContext,
    type_: &Expr,
    depth: usize,
) -> bool {
    if depth >= 8 {
        return true;
    }
    let stripped = simp_key_strip_mdata(type_);
    let (head, _) = simp_key_spine(stripped);
    match head.node() {
        ExprNode::Sort { level } => !level.is_never_zero(),
        ExprNode::ForallE { body, .. } => {
            simp_key_type_may_be_prop_or_unit(env, table, lctx, body, depth + 1)
        }
        ExprNode::FVar { id } => {
            let Some(local) = lctx.find(id) else {
                return true;
            };
            if local.value.is_some() {
                return true;
            }
            // A local type/constructor variable (`m : Type u → Type v`, `α : Type u`)
            // cannot be a 0-field struct; it can inhabit `Prop` only if its own sort
            // could be `Sort 0`.
            let mut sort = simp_key_strip_mdata(&local.type_);
            while let ExprNode::ForallE { body, .. } = sort.node() {
                sort = simp_key_strip_mdata(body);
            }
            !matches!(sort.node(), ExprNode::Sort { level } if level.is_never_zero())
        }
        ExprNode::Const { name, .. } => {
            if simp_key_unfolds(env, table, name) {
                if let Some(reduced) = simp_key_unfold_reducible(env, table, stripped) {
                    return simp_key_type_may_be_prop_or_unit(
                        env,
                        table,
                        lctx,
                        &reduced,
                        depth + 1,
                    );
                }
                return true;
            }
            let Some(info) = env.find(name) else {
                return true;
            };
            if let ConstantInfo::Induct(ind) = info
                && ind.ctors.len() == 1
                && let Some(ConstantInfo::Ctor(ctor)) = env.find(&ind.ctors[0])
                && ctor.num_fields == 0
            {
                return true;
            }
            let mut sort = simp_key_strip_mdata(&info.constant_val().type_);
            while let ExprNode::ForallE { body, .. } = sort.node() {
                sort = simp_key_strip_mdata(body);
            }
            !matches!(sort.node(), ExprNode::Sort { level } if level.is_never_zero())
        }
        _ => true,
    }
}

/// Whether `name` applied to `arity` arguments is a partially applied reducible
/// structure projection (e.g. `@Subtype.val α p`, which has 3 lambda parameters
/// in `fun α p s => s.1` but only 2 arguments). In the pin's `DiscrTree.reduce`
/// (`root := false`), `unfoldDefinition?` unfolds such a partial application to
/// `fun s => s.1`, which `pushArgs` keys as `Key.other` (`SimpArgKey::Lam`),
/// matching eta-expanded lambdas like `fun a => a.1` produced by `Functor.map_map`.
/// Saturated projections (`s.val`, `a + b`) stay rigid under their constant name.
fn simp_key_is_partial_projection(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    name: &Name,
    arity: usize,
) -> bool {
    let Some(ConstantInfo::Defn(definition)) = env.find(name) else {
        return false;
    };
    let mut value = &definition.value;
    let mut params = 0usize;
    loop {
        match value.node() {
            ExprNode::Lam { body, .. } => {
                value = body;
                params += 1;
            }
            ExprNode::MData { expr, .. } => value = expr,
            _ => break,
        }
    }
    if !matches!(value.node(), ExprNode::Proj { .. }) || arity >= params {
        return false;
    }
    match table.get(name) {
        Some(status) => status == crate::reducibility::Reducibility::Reducible,
        None => definition.hints == ReducibilityHints::Abbrev,
    }
}

/// Whether the key path may see through `name`: at reducible transparency, where the
/// pin's simp computes both a rule's keys and a target's. An instance is rigid there.
/// Unfolding instances admitted rules the pin never retrieves: `instAddNat` opens
/// `Nat.add`, whose recursor body mentions `Nat.succ`, so `Nat.succ_eq_add_one`
/// rewrote `3` to `2 + 1` at every step of `two + 1 = 3`, and every `Nat.add`-rooted
/// rule was tried at every `Eq` goal. Structure projections are rigid keys: the pin
/// keys `a + b` as `HAdd.hAdd`.
pub(super) fn simp_key_unfolds(
    env: &Environment,
    table: &crate::reducibility::ReducibilityTable,
    name: &Name,
) -> bool {
    let Some(ConstantInfo::Defn(definition)) = env.find(name) else {
        return false;
    };
    let mut value = &definition.value;
    while let ExprNode::Lam { body, .. } = value.node() {
        value = body;
    }
    if matches!(value.node(), ExprNode::Proj { .. }) {
        return false;
    }
    match table.get(name) {
        Some(status) => status == crate::reducibility::Reducibility::Reducible,
        None => definition.hints == ReducibilityHints::Abbrev,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_env::constants::{AxiomVal, ConstantVal};

    fn n(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }
    fn c(text: &str) -> Expr {
        Expr::const_(n(text), Vec::new())
    }
    fn bvar(index: u32) -> Expr {
        Expr::bvar(index).unwrap()
    }
    fn apps(head: Expr, args: &[Expr]) -> Expr {
        args.iter()
            .fold(head, |function, arg| Expr::app(function, arg.clone()))
    }
    fn pi(binder: Expr, body: Expr, info: BinderInfo) -> Expr {
        Expr::forall_e(Name::anonymous(), binder, body, info)
    }
    fn eq(type_: Expr, left: Expr, right: Expr) -> Expr {
        apps(
            Expr::const_(n("Eq"), vec![Level::one()]),
            &[type_, left, right],
        )
    }

    /// `Eq`, the data type `Nat` with `f` and `Nat.succ`, a class `C` with an
    /// operation `op`, and the rules `fx : ∀ a b : Nat, f a = b` (keyed by `f`) and
    /// `fne : ∀ a b : Nat, ¬ f a = b` (keyed by `Eq` at `Nat` with `f` on the left).
    fn environment() -> Environment {
        use BinderInfo::{Default, Implicit, InstImplicit};
        let type0 = Expr::sort(Level::one());
        let nat = c("Nat");
        let axioms = [
            (
                "Eq",
                vec![n("u")],
                pi(
                    Expr::sort(Level::param(n("u"))),
                    pi(
                        bvar(0),
                        pi(bvar(1), Expr::sort(Level::zero()), Default),
                        Default,
                    ),
                    Implicit,
                ),
            ),
            (
                "Not",
                Vec::new(),
                pi(
                    Expr::sort(Level::zero()),
                    Expr::sort(Level::zero()),
                    Default,
                ),
            ),
            ("Nat", Vec::new(), type0.clone()),
            (
                "List",
                Vec::new(),
                pi(type0.clone(), type0.clone(), Default),
            ),
            ("C", Vec::new(), pi(type0.clone(), type0.clone(), Default)),
            (
                "op",
                Vec::new(),
                pi(
                    type0,
                    pi(
                        Expr::app(c("C"), bvar(0)),
                        pi(bvar(1), pi(bvar(2), bvar(3), Default), Default),
                        InstImplicit,
                    ),
                    Implicit,
                ),
            ),
            ("f", Vec::new(), pi(nat.clone(), nat.clone(), Default)),
            (
                "Nat.succ",
                Vec::new(),
                pi(nat.clone(), nat.clone(), Default),
            ),
            (
                "fx",
                Vec::new(),
                pi(
                    nat.clone(),
                    pi(
                        nat.clone(),
                        eq(nat.clone(), Expr::app(c("f"), bvar(1)), bvar(0)),
                        Default,
                    ),
                    Default,
                ),
            ),
            (
                "fne",
                Vec::new(),
                pi(
                    nat.clone(),
                    pi(
                        nat.clone(),
                        Expr::app(c("Not"), eq(nat, Expr::app(c("f"), bvar(1)), bvar(0))),
                        Default,
                    ),
                    Default,
                ),
            ),
        ];
        axioms
            .into_iter()
            .fold(Environment::new(), |env, (name, level_params, type_)| {
                env.add_decl(ConstantInfo::Axiom(AxiomVal {
                    base: ConstantVal {
                        name: n(name),
                        level_params,
                        type_,
                    },
                    is_unsafe: false,
                }))
                .unwrap()
            })
    }

    fn with_axiom(env: &Environment, name: &str, type_: Expr) -> Environment {
        env.add_decl(ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: n(name),
                level_params: Vec::new(),
                type_,
            },
            is_unsafe: false,
        }))
        .unwrap()
    }

    fn global(name: &str, order: usize) -> scope::simp::SimpEntry {
        scope::simp::SimpEntry {
            declaration: n(name),
            proof: None,
            priority: 1000,
            reverse: false,
            post: true,
            order,
        }
    }

    #[test]
    fn threads_read_a_common_table_once_and_again_only_when_its_journal_changes() {
        let status = crate::reducibility::Reducibility::Reducible;
        let env = crate::reducibility::register(&environment(), &n("fne"), status).unwrap();
        let journal = crate::reducibility::extension_name();
        let table = CommonTable::default();
        let failed = table.get_or_read(&env, &[&journal], || Err::<usize, _>("unreadable"));
        assert_eq!(failed.err(), Some("unreadable"));
        let reads = std::sync::atomic::AtomicUsize::new(0);
        let read = |env: &Environment| {
            let Ok(table) = table.get_or_read(env, &[&journal], || {
                let read = reads.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                Ok::<_, std::convert::Infallible>(read)
            });
            table.value
        };
        std::thread::scope(|scope| {
            let readers = [(); 8].map(|()| scope.spawn(|| read(&env)));
            assert_eq!(readers.map(|reader| reader.join().unwrap()), [0; 8]);
        });
        assert_eq!(read(&with_axiom(&env, "later", c("Nat"))), 0);
        let mark =
            |env: &Environment, name| crate::reducibility::register(env, &n(name), status).unwrap();
        // It says nothing about a declaration that came later, but something about "f".
        let later = mark(&with_axiom(&env, "later", c("Nat")), "later");
        let latest = mark(&with_axiom(&later, "latest", c("Nat")), "latest");
        assert_eq!([&later, &latest, &later].map(read), [0; 3]);
        assert_eq!(read(&mark(&later, "f")), 1);
        assert_eq!(read(&mark(&env, "f")), 2);
    }

    /// A fact found out about a later declaration is not told of another one of the same name,
    /// even if the facts were seen to hold in an environment both come from.
    #[test]
    fn facts_about_a_later_declaration_stay_in_its_branch() {
        let status = crate::reducibility::Reducibility::Reducible;
        let env = crate::reducibility::register(&environment(), &n("fne"), status).unwrap();
        let mark =
            |env: &Environment, name| crate::reducibility::register(env, &n(name), status).unwrap();
        let mut memo = RuleFactMemo::default();
        let mut perm = |env: &Environment, name: &str, compute: Option<bool>| {
            let name = n(name);
            let compute = || StatementFacts {
                permutes: compute.expect("this fact is known"),
                ..StatementFacts::default()
            };
            memo.get_or_insert(env, &name, name.clone(), &RULE_STATEMENTS, compute)
                .permutes
        };
        assert!(perm(&env, "f", Some(true)));
        let first = mark(&with_axiom(&env, "first", c("Nat")), "first");
        assert!(perm(&first, "first", Some(true)));
        let shared = mark(&with_axiom(&first, "shared", c("Nat")), "shared");
        assert!(perm(&shared, "first", None) && perm(&shared, "f", None));
        for permutes in [true, false] {
            let branch = mark(&with_axiom(&shared, "own", c("Nat")), "own");
            assert_eq!(perm(&branch, "own", Some(permutes)), permutes);
            assert_eq!(perm(&branch, "own", None), permutes);
            assert!(perm(&branch, "f", None));
        }
    }

    #[test]
    fn a_job_that_stores_a_common_table_is_not_told_of_later_look_ups() {
        let (observed, observations) = environment().observed();
        let table = CommonTable::default();
        let Ok(stored) =
            table.get_or_read(&observed, &[], || Ok::<_, std::convert::Infallible>(()));
        assert!(!stored.anchor.contains(&n("later")));
        assert!(!observations.was_absent(&n("later")));
        let mut memo = RuleFactMemo::default();
        for name in ["f", "later"] {
            let known = n(name);
            let facts = StatementFacts::default;
            memo.get_or_insert(&observed, &known, known.clone(), &RULE_STATEMENTS, facts);
        }
        let known = n("latest");
        let facts = StatementFacts::default;
        memo.get_or_insert(
            &environment(),
            &known,
            known.clone(),
            &RULE_STATEMENTS,
            facts,
        );
        assert!(!observations.was_absent(&known));
    }

    /// What is common to all threads answers for the constants it has seen. A constant declared
    /// since is looked at where it is, because another branch may declare it differently.
    #[test]
    fn common_rule_facts_answer_only_for_constants_they_were_read_with() {
        let env = environment();
        let table = crate::reducibility::table(&env).unwrap();
        let facts = RuleFacts::of(&env, &table, &[global("fx", 0), global("later", 1)]);
        assert_eq!(facts.keys.len(), 1);
        let mut memo = RuleFactMemo::default();
        memo.adopt(Anchored::new(env.observed().0, Arc::new(facts)));
        let mut perm = |env: &Environment, name: &str, compute: Option<bool>| {
            let name = n(name);
            let facts = memo.get_or_insert(env, &name, name.clone(), &RULE_STATEMENTS, || {
                StatementFacts {
                    permutes: compute.expect("a fact that is known"),
                    ..StatementFacts::default()
                }
            });
            facts.permutes
        };
        assert!(!perm(&env, "fx", None));
        for value in [true, false] {
            let branch = with_axiom(&env, "later", eq(c("Nat"), c("Nat"), c("Nat")));
            assert_eq!(perm(&branch, "later", Some(value)), value);
            assert_eq!(perm(&branch, "later", None), value);
            assert!(!perm(&branch, "fx", None));
        }
    }

    /// Two threads that select the same registered rules share one index, and each is charged what
    /// building it cost.
    #[test]
    fn threads_share_the_index_of_the_registered_rules() {
        let env = environment();
        let selections = [
            vec![global("fx", 0), global("fne", 1)],
            vec![global("fne", 0), global("fx", 1)],
        ];
        let first = Context::new(&env, Budget::DEFAULT);
        let common = Arc::clone(&first.simp_key_cache.lock().common);
        let index = |entries: &[scope::simp::SimpEntry]| {
            let mut context = Context::new(&env, Budget::DEFAULT);
            context.simp_key_cache = SimpKeyCache::default();
            context.simp_key_cache.lock().common = Arc::clone(&common);
            let rules: Vec<_> = entries.iter().cloned().map(SimpRule::registered).collect();
            let index = context.build_post_rule_index(&rules).unwrap();
            let again = context.build_post_rule_index(&rules).unwrap();
            let at_f = |index: &PostRuleIndex| {
                let RulesByHead { own, shared } = &index.by_head;
                let list = own
                    .get(&n("f"))
                    .or_else(|| shared.as_ref()?.rules.lists.get(&n("f")));
                Arc::clone(list.unwrap())
            };
            assert!(Arc::ptr_eq(&at_f(&index), &at_f(&again)));
            let spent = context.txn.budget.heartbeats_consumed;
            (at_f(&index), spent, common.indexes.lock().unwrap().len())
        };
        let (built, cost, kept) = index(&selections[0]);
        let (shared, charged, still_kept) =
            std::thread::scope(|scope| scope.spawn(|| index(&selections[0])).join().unwrap());
        assert!(Arc::ptr_eq(&built, &shared));
        assert_eq!((cost, kept), (charged, still_kept));
        let (other, _, kept) = index(&selections[1]);
        assert!(!Arc::ptr_eq(&built, &other));
        assert_eq!(kept, still_kept + 1);
        assert_eq!((built[0].0, other[0].0), (0, 1));
    }

    /// What the calls share is what a call selects for itself from the same set.
    #[test]
    fn the_shared_default_rules_are_those_a_call_selects() {
        use crate::original_const_kinds::{
            OriginalConstKind, OriginalConstKindEntry, register_module,
        };
        let statement =
            |env: &Environment, name: &str| env.statement(&n(name)).unwrap().type_.clone();
        let register = |env: &Environment, name: &str, reverse: bool| {
            scope::simp::update(env, &n(name), Some((1000, reverse))).unwrap()
        };
        let mut env = environment();
        let type_ = statement(&env, "fx");
        for name in ["hidden", "both", "later"] {
            env = with_axiom(&env, name, type_.clone());
        }
        // Where its body is visible, `hidden` is a definition to unfold and not a theorem.
        let kind = OriginalConstKindEntry {
            axioms: None,
            declaration: n("hidden"),
            kind: OriginalConstKind::Defn,
        };
        env = register_module(&env, &[kind]).unwrap();
        for (name, reverse) in [
            ("fx", false),
            ("hidden", false),
            ("both", true),
            ("both", false),
            ("fne", false),
        ] {
            env = register(&env, name, reverse);
        }
        let common = Arc::new(Common::default());
        let select = |env: &Environment, changed: bool| {
            let mut context = Context::new(env, Budget::DEFAULT);
            context.simp_key_cache = SimpKeyCache::default();
            context.simp_key_cache.lock().common = Arc::clone(&common);
            if changed {
                // No rule has this name, but the call can no longer use the shared selection.
                context.source_scope.local_simp_erased.insert(n("absent"));
            }
            let none = Syntax::node(n("null"), Vec::new());
            let store = SimpRuleStore::default();
            let before = context.txn.budget.heartbeats_consumed;
            let call = context.simp_rule_selection(false, false, &none, &none, &store);
            let call = call.unwrap();
            let rules = call.rules.iter().filter_map(simp_rule_entry);
            let rules: Vec<_> = rules
                .map(|rule| scope::simp::SimpEntry::clone(&rule))
                .collect();
            let mut erased = call.erased;
            erased.remove(&n("absent"));
            (
                rules,
                erased,
                context.txn.budget.heartbeats_consumed - before,
            )
        };
        let shared = select(&env, false);
        assert!(!common.unchanged_defaults.0.lock().unwrap().is_empty());
        assert_eq!(shared, select(&env, true));
        assert_eq!(shared, select(&env, false));
        let names = |rules: &[scope::simp::SimpEntry]| -> Vec<Name> {
            rules.iter().map(|rule| rule.declaration.clone()).collect()
        };
        assert!(names(&shared.0).contains(&n("fx")) && !names(&shared.0).contains(&n("hidden")));
        // A rule registered later is selected, by both ways alike.
        let env = register(&env, "later", false);
        let more = select(&env, false);
        assert!(names(&more.0).contains(&n("later")));
        assert_eq!(more, select(&env, true));
    }

    /// All that a call can see of `index`.
    fn described(index: &PostRuleIndex) -> Vec<String> {
        let PostRuleIndex {
            permute,
            node_permute,
            global_permute,
            global_has_perm_rule,
            by_head: RulesByHead { own, shared },
            by_fvar,
            unkeyed,
            unfold_rules,
            unfold_rule_defs,
            undeclared,
            premise_unfold_rules,
            procedure_rules,
            dsimprocs,
            prove_rules,
            pre_theorems,
            conditionals,
            conditional_rules,
            conditional_selections,
            unfold_def_names,
            discharger_rule,
            has_local_assumption,
            has_decide,
            has_auto_unfold,
            groups,
            local_locations,
            local_permutes,
        } = index;
        let mut all = shared
            .as_ref()
            .map_or_else(Vec::new, |shared| shared.rules.described());
        all.push(format!("{:?}", shared.as_ref().map(|shared| shared.start)));
        assert!(own.is_empty() && by_fvar.is_empty());
        assert!(local_locations.is_empty() && local_permutes.is_empty());
        let permute = [permute, node_permute, global_permute, global_has_perm_rule];
        let defs: BTreeSet<_> = unfold_rule_defs.iter().collect();
        let names: BTreeSet<_> = unfold_def_names.iter().collect();
        let selected: BTreeSet<_> = conditional_selections.definitions.keys().collect();
        let has = [has_local_assumption, has_decide, has_auto_unfold];
        all.push(format!("{permute:?} {unkeyed:?} {unfold_rules:?} {defs:?}"));
        all.push(format!("{premise_unfold_rules:?} {procedure_rules:?}"));
        all.push(format!("{undeclared:?}"));
        all.push(format!("{dsimprocs:?} {prove_rules:?} {pre_theorems:?}"));
        all.push(format!(
            "{conditionals:?} {conditional_rules:?} {selected:?}"
        ));
        all.push(format!("{names:?} {discharger_rule:?} {has:?} {groups:?}"));
        all
    }

    /// What a call of `simp` with the default set, and some rules of its own before it, finds in
    /// the tables of `cache`, and what the index was charged.
    fn tables_of_a_call(env: &Environment, cache: &SimpKeyCache, before: usize) -> Vec<String> {
        let mut context = Context::new(env, Budget::DEFAULT);
        context.simp_key_cache = cache.clone();
        let none = Syntax::node(n("null"), Vec::new());
        let store = SimpRuleStore::default();
        let call = context.simp_rule_selection(false, false, &none, &none, &store);
        let call = call.unwrap();
        let mut rules = vec![SimpRule::Decide; before];
        rules.extend(call.rules);
        let erased: BTreeSet<_> = call.erased.into_iter().collect();
        let entries = registered_entries(&rules);
        let mut all = vec![format!("{entries:?} {erased:?}")];
        let spent = context.txn.budget.heartbeats_consumed;
        let index = context.build_post_rule_index(&rules).unwrap();
        let spent = context.txn.budget.heartbeats_consumed - spent;
        all.push(format!("charged {spent}"));
        all.extend(described(&index));
        let candidates = context.default_candidates().unwrap();
        all.extend(candidates.unwrap().described());
        let set = context.dsimp_set_from_rules(rules, SimpConfig::default(), false);
        let set = set.unwrap();
        for (rule, is_reflexive) in &set.rewrites {
            all.push(format!("{:?} {is_reflexive:?}", simp_rule_entry(rule)));
        }
        for heads in [&set.rewrites_by_head, &set.pre_rewrites_by_head] {
            let heads: std::collections::BTreeMap<_, _> = heads.iter().collect();
            all.push(format!("{heads:?}"));
        }
        let definitions = set.definitions.iter().map(|selected| match selected {
            unfold::Selection::Global(definition) => Some(&definition.base.name),
            _ => None,
        });
        let definitions: Vec<_> = definitions.collect();
        let unkeyed = (&set.unkeyed_rewrites, &set.pre_unkeyed_rewrites);
        all.push(format!(
            "{definitions:?} {unkeyed:?} {}",
            set.has_pre_rewrites
        ));
        all
    }

    /// Require that a step that asks the index of the default set, with `before` rules of the call
    /// ahead of it and an undeclared one behind it, looks at every rule that may rewrite in
    /// `targets`. How many of them that were, and at how many it looked.
    fn looked_at(
        env: &Environment,
        cache: &SimpKeyCache,
        before: usize,
        targets: &[Expr],
    ) -> (usize, usize) {
        let mut context = Context::new(env, Budget::DEFAULT);
        context.simp_key_cache = cache.clone();
        let none = Syntax::node(n("null"), Vec::new());
        let store = SimpRuleStore::default();
        let call = context.simp_rule_selection(false, false, &none, &none, &store);
        let mut rules = vec![SimpRule::Decide; before];
        rules.extend(call.unwrap().rules);
        rules.push(SimpRule::registered(global("nowhere", 0)));
        let index = context.build_post_rule_index(&rules).unwrap();
        let (mut all, mut some) = (0, 0);
        for target in targets {
            for target in [
                context.simp_target_index(target).unwrap().unwrap(),
                context.simp_visited_target_index(target).unwrap().unwrap(),
            ] {
                let target = Some(&target);
                let admitted = |place: &usize| {
                    context.simp_rule_admitted(&rules[*place], target, SimpKeySide::Rewrite)
                };
                let places = index.places(&rules, target).unwrap();
                assert!(places.is_sorted_by(|a, b| a < b));
                let expected: Vec<_> = (0..rules.len()).filter(admitted).collect();
                let found: Vec<_> = places.iter().copied().filter(admitted).collect();
                assert_eq!(found, expected);
                assert!(found.contains(&(rules.len() - 1)));
                all += expected.len();
                some += places.len();
            }
        }
        assert!(index.places(&rules[1..], None).is_none());
        (all, some)
    }

    /// The tables made from earlier ones are those a thread without any makes, after every step
    /// of a history that registers and erases rules of all kinds and returns to abandoned
    /// branches.
    #[test]
    fn tables_that_follow_the_registered_rules_are_those_made_anew() {
        use crate::journal_memo::testing::{anew, random};
        use crate::reducibility::Reducibility;
        use fln_env::constants::{DefinitionVal, ReducibilityHints};

        let name = |at: usize| n(&format!("rule{at}"));
        let f = |a: Expr| Expr::app(c("f"), a);
        let g = |a: Expr, b: Expr| apps(c("g"), &[a, b]);
        let same = |a: Expr, b: Expr| eq(c("Nat"), a, b);
        let for_two = |body: Expr| {
            let inner = pi(c("Nat"), body, BinderInfo::Default);
            pi(c("Nat"), inner, BinderInfo::Default)
        };
        let (a, b) = (bvar(1), bvar(0));
        let statements = [
            for_two(same(f(a.clone()), b.clone())),
            for_two(same(f(Expr::app(c("Nat.succ"), a.clone())), b.clone())),
            for_two(same(f(c("z")), b.clone())),
            for_two(Expr::app(c("Not"), same(f(a.clone()), b.clone()))),
            for_two(same(g(f(a.clone()), b.clone()), b.clone())),
            // It is a permutation.
            for_two(same(g(a.clone(), b.clone()), g(b.clone(), a.clone()))),
            for_two(same(a, b)),
            // It has no variable.
            same(f(c("z")), c("z")),
        ];
        let declare = |env: &Environment, at: usize, kind: usize| match statements.get(kind) {
            Some(statement) => with_axiom(env, &format!("rule{at}"), statement.clone()),
            None => env
                .add_decl(ConstantInfo::Defn(DefinitionVal {
                    base: ConstantVal {
                        name: name(at),
                        level_params: Vec::new(),
                        type_: c("Nat"),
                    },
                    value: c("z"),
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: vec![name(at)],
                }))
                .unwrap(),
        };
        let mut random = random();
        let binary = pi(c("Nat"), c("Nat"), BinderInfo::Default);
        let binary = pi(c("Nat"), binary, BinderInfo::Default);
        let mut start = with_axiom(&with_axiom(&environment(), "z", c("Nat")), "g", binary);
        // Enough rules at `f` for a filter.
        for at in 0..60 {
            let kind = if at < 40 {
                at % 3
            } else {
                random(statements.len() + 1)
            };
            start = declare(&start, at, kind);
            start = scope::simp::update(&start, &name(at), Some((1000, false))).unwrap();
        }
        let cache = SimpKeyCache::default();
        let mut history = vec![(start, 60)];
        let (mut followed, mut registered) = (0, 0);
        let (mut admitted, mut looked, mut rules) = (0, 0, 0);
        let z = c("z");
        let targets = [
            same(f(z.clone()), z.clone()),
            same(
                g(z.clone(), f(Expr::app(c("Nat.succ"), z.clone()))),
                z.clone(),
            ),
            Expr::app(c("Not"), same(z.clone(), g(z.clone(), z.clone()))),
            for_two(same(g(bvar(0), z.clone()), f(bvar(1)))),
            c("Nat"),
        ];
        let mut last: Option<Arc<SharedRules>> = None;
        for step in 0..600 {
            let from = if random(8) == 0 {
                random(history.len())
            } else {
                history.len() - 1
            };
            let (env, mut names) = history[from].clone();
            let picked = name(random(names));
            let priority = [100, 1000, 1000, 5000][random(4)];
            let next = match random(12) {
                0..=2 => {
                    names += 1;
                    Some(declare(&env, names - 1, random(statements.len() + 1)))
                }
                3..=6 => {
                    let rule = (priority, random(4) == 0, random(3) > 0);
                    scope::simp::update_in_phase(&env, &picked, Some(rule)).ok()
                }
                7 => scope::simp::update(&env, &picked, None).ok(),
                8 => {
                    let proof = name(random(names));
                    let post = random(3) > 0;
                    let register = scope::simp::register_proof_in_phase;
                    register(&env, &picked, &proof, priority, post).ok()
                }
                9 | 10 => scope::simp::defeq::register_imported(&env, &picked).ok(),
                _ => {
                    let status = [Reducibility::Reducible, Reducibility::Irreducible][random(2)];
                    crate::reducibility::register(&env, &picked, status).ok()
                }
            };
            // Some rules cannot be registered in some way.
            let Some(next) = next else {
                continue;
            };
            registered += 1;
            let before = random(3);
            let expected = anew(|| tables_of_a_call(&next, &SimpKeyCache::default(), before));
            let found = tables_of_a_call(&next, &cache, before);
            for (found, expected) in found.iter().zip(&expected) {
                assert_eq!(found, expected, "step {step}");
            }
            assert_eq!(found.len(), expected.len(), "step {step}");
            let (all, some) = looked_at(&next, &cache, before, &targets);
            (admitted, looked) = (admitted + all, looked + some);
            rules += 2 * targets.len() * names;
            // A list under some head is the very same one if the index was made from the last.
            let memo = cache.lock();
            let index = &memo.default_indexes[0].value.index;
            let shared = &index.by_head.shared.as_ref().unwrap().rules;
            if let Some(last) = &last
                && !Arc::ptr_eq(last, shared)
                && (shared.lists.iter())
                    .any(|(head, list)| last.lists.get(head).is_some_and(|l| Arc::ptr_eq(l, list)))
            {
                followed += 1;
            }
            last = Some(Arc::clone(shared));
            drop(memo);
            history.push((next, names));
        }
        assert!(registered > 400, "{registered}");
        assert!(followed > 60, "{followed}");
        // It looks at few more than those, and not at all rules.
        assert!(
            admitted <= looked && looked < rules * 3 / 4,
            "{admitted} {looked} {rules}"
        );
    }

    #[test]
    fn keys_read_type_arguments_and_leave_instances_proofs_and_offsets_open() {
        let env = environment();
        let table = crate::reducibility::table(&env).unwrap();
        let key = |pattern: Expr| simp_pattern_key(&env, &table, &pattern).unwrap();
        // `f a = b` at `Nat`: the type and the left side's head are keyed.
        let at_nat = key(eq(c("Nat"), Expr::app(c("f"), bvar(0)), bvar(1)));
        assert_eq!(at_nat.head, n("Eq"));
        assert_eq!(
            at_nat.args,
            [SimpArgKey::Const(n("Nat")), SimpArgKey::Const(n("f"))]
        );
        // At a pattern variable's type a side is keyed when its own head shows it is data
        // (`f` returns `Nat`); a pattern variable stays open.
        let polymorphic = key(eq(bvar(2), Expr::app(c("f"), bvar(0)), bvar(1)));
        assert_eq!(
            polymorphic.args,
            [SimpArgKey::Any, SimpArgKey::Const(n("f"))]
        );
        let open = key(eq(bvar(2), bvar(0), Expr::app(c("f"), bvar(1))));
        assert_eq!(
            open.args,
            [SimpArgKey::Any, SimpArgKey::Any, SimpArgKey::Const(n("f"))]
        );
        // A head beta redex is keyed as the head it reduces to (`(fun i => f i) a` as `f`),
        // and its argument stays open.
        let redex = key(Expr::app(
            Expr::lam(
                Name::anonymous(),
                c("Nat"),
                Expr::app(c("f"), bvar(0)),
                BinderInfo::Default,
            ),
            bvar(0),
        ));
        assert_eq!(redex.head, n("f"));
        assert!(redex.args.is_empty());
        // An instance argument is never keyed; a `Nat` offset is left open.
        let operation = key(apps(
            c("op"),
            &[
                c("Nat"),
                bvar(3),
                Expr::app(c("Nat.succ"), bvar(0)),
                Expr::app(c("f"), bvar(1)),
            ],
        ));
        assert_eq!(
            operation.args,
            [
                SimpArgKey::Const(n("Nat")),
                SimpArgKey::Any,
                SimpArgKey::Any,
                SimpArgKey::Const(n("f")),
            ]
        );
    }

    #[test]
    fn a_rule_is_admitted_only_where_its_argument_keys_can_match_and_skipping_is_free() {
        let env = environment();
        let mut context = Context::new(&env, Budget::DEFAULT);
        for name in ["x", "y"] {
            context
                .txn
                .lctx
                .add_param(FVarId(n(name)), n(name), c("Nat"), BinderInfo::Default);
        }
        context
            .txn
            .lctx
            .add_let(FVarId(n("z")), n("z"), c("Nat"), c("Nat"));
        let rule = |name: &str| {
            SimpRule::registered(scope::simp::SimpEntry {
                declaration: n(name),
                proof: None,
                priority: 1000,
                reverse: false,
                post: true,
                order: 0,
            })
        };
        let (rewrite, refutation) = (rule("fx"), rule("fne"));
        let local = |name: &str| Expr::fvar(FVarId(n(name)));
        // Each target with whether `fx` (head `f`) and `fne` (`f _ = _` at `Nat`) may match.
        let cases = [
            // A parameter is rigid: `f a = b` cannot match `x = y`.
            (eq(c("Nat"), local("x"), local("y")), false, false),
            (
                eq(c("Nat"), Expr::app(c("f"), local("x")), local("y")),
                true,
                true,
            ),
            // Nested anywhere in the target, as an argument of another application.
            (
                eq(
                    c("Nat"),
                    Expr::app(
                        c("Nat.succ"),
                        eq(c("Nat"), Expr::app(c("f"), local("x")), local("y")),
                    ),
                    local("y"),
                ),
                true,
                true,
            ),
            // Another type at `Eq`'s keyed type argument.
            (
                eq(
                    Expr::app(c("List"), c("Nat")),
                    Expr::app(c("f"), local("x")),
                    local("y"),
                ),
                true,
                false,
            ),
            // A let-bound local may unfold to anything; its value is not read.
            (eq(c("Nat"), local("z"), local("y")), false, true),
        ];
        for (target, rewrites, refutes) in cases {
            let before = context.txn.budget.heartbeats_consumed;
            let index = context.simp_target_index(&target).unwrap();
            assert_eq!(context.txn.budget.heartbeats_consumed, before + 1);
            for _ in 0..1000 {
                assert_eq!(
                    context.simp_rule_admitted(&rewrite, index.as_ref(), SimpKeySide::Rewrite),
                    rewrites,
                    "{target:?}"
                );
                assert_eq!(
                    context.simp_rule_admitted(&refutation, index.as_ref(), SimpKeySide::Rewrite),
                    refutes,
                    "{target:?}"
                );
                assert!(context.simp_rule_admitted(
                    &SimpRule::Local(FVarId(n("x"))),
                    index.as_ref(),
                    SimpKeySide::Rewrite
                ));
            }
            assert_eq!(context.txn.budget.heartbeats_consumed, before + 1);
        }
    }

    #[test]
    fn a_function_argument_does_not_admit_rules_for_its_application() {
        let nat = c("Nat");
        let env = environment()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("higherOrder"),
                    level_params: Vec::new(),
                    type_: pi(
                        pi(nat.clone(), nat.clone(), BinderInfo::Default),
                        Expr::sort(Level::zero()),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap();
        let mut context = Context::new(&env, Budget::DEFAULT);
        let rule = SimpRule::registered(scope::simp::SimpEntry {
            declaration: n("fx"),
            proof: None,
            priority: 1000,
            reverse: false,
            post: true,
            order: 0,
        });
        let key = context.simp_rule_node_key(&rule).unwrap().unwrap();
        // `fx : ∀ a b, f a = b` has no rigid argument keys. Its omitted
        // wildcard must still count: passing `f` is not applying `f a`.
        assert!(key.args.is_empty());
        let passed = Expr::app(c("higherOrder"), c("f"));
        let index = context.simp_target_index(&passed).unwrap();
        assert!(!context.simp_rule_admitted(&rule, index.as_ref(), SimpKeySide::Rewrite));
        assert!(!context.simp_node_admits(&key, &c("f")).unwrap());
        let under_lambda = Expr::app(
            c("higherOrder"),
            Expr::lam(
                Name::anonymous(),
                nat,
                Expr::app(c("f"), bvar(0)),
                BinderInfo::Default,
            ),
        );
        let index = context.simp_target_index(&under_lambda).unwrap();
        assert!(context.simp_rule_admitted(&rule, index.as_ref(), SimpKeySide::Rewrite));
        assert!(
            context
                .simp_node_admits(&key, &Expr::app(c("f"), c("Nat.zero")))
                .unwrap()
        );
    }

    #[test]
    fn numerals_are_literal_keys_and_targets_unfold_only_reducible_definitions() {
        use fln_core::expr::{Literal, NatLit};
        use fln_env::constants::{DefinitionSafety, DefinitionVal};
        let numeral = |value: u64| Expr::lit(Literal::Nat(NatLit::from_u64(value)));
        let nat = c("Nat");
        let rule_type = |left: Expr, right: Expr| eq(nat.clone(), left, right);
        // `fzero : f 0 = 0` keys `f` at the literal 0; `succ_rule : ∀ n, Nat.succ n = n`
        // is rooted at `Nat.succ`. `wrap n := Nat.succ n` is a plain definition.
        let base = [
            (
                "fzero",
                rule_type(Expr::app(c("f"), numeral(0)), numeral(0)),
            ),
            (
                "succ_rule",
                pi(
                    nat.clone(),
                    rule_type(Expr::app(c("Nat.succ"), bvar(0)), bvar(0)),
                    BinderInfo::Default,
                ),
            ),
        ]
        .into_iter()
        .fold(environment(), |env, (name, type_)| {
            env.add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n(name),
                    level_params: Vec::new(),
                    type_,
                },
                is_unsafe: false,
            }))
            .unwrap()
        })
        .add_decl(ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: n("wrap"),
                level_params: Vec::new(),
                type_: pi(nat.clone(), nat.clone(), BinderInfo::Default),
            },
            value: Expr::lam(
                Name::anonymous(),
                nat.clone(),
                Expr::app(c("Nat.succ"), bvar(0)),
                BinderInfo::Default,
            ),
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![n("wrap")],
        }))
        .unwrap();
        let rule = |name: &str| {
            SimpRule::registered(scope::simp::SimpEntry {
                declaration: n(name),
                proof: None,
                priority: 1000,
                reverse: false,
                post: true,
                order: 0,
            })
        };
        let admitted = |env: &Environment, target: Expr, name: &str| {
            let mut context = Context::new(env, Budget::DEFAULT);
            context
                .txn
                .lctx
                .add_param(FVarId(n("x")), n("x"), nat.clone(), BinderInfo::Default);
            let index = context.simp_target_index(&target).unwrap();
            context.simp_rule_admitted(&rule(name), index.as_ref(), SimpKeySide::Rewrite)
        };
        let x = Expr::fvar(FVarId(n("x")));
        let f = |arg: Expr| Expr::app(c("f"), arg);
        // A numeral argument matches only its own value; `Nat.zero` is the numeral 0.
        assert!(admitted(&base, f(numeral(0)), "fzero"));
        assert!(admitted(&base, f(c("Nat.zero")), "fzero"));
        assert!(!admitted(&base, f(numeral(3)), "fzero"));
        assert!(!admitted(&base, f(x.clone()), "fzero"));
        // A numeral supplies no `Nat.succ` root; a written `Nat.succ` does.
        assert!(!admitted(&base, f(numeral(3)), "succ_rule"));
        assert!(admitted(
            &base,
            f(Expr::app(c("Nat.succ"), x.clone())),
            "succ_rule"
        ));
        // The target closure unfolds a reducible definition, never an instance-reducible one.
        let wrapped = f(Expr::app(c("wrap"), x));
        assert!(!admitted(&base, wrapped.clone(), "succ_rule"));
        for (status, expected) in [
            (crate::reducibility::Reducibility::ImplicitReducible, false),
            (crate::reducibility::Reducibility::Reducible, true),
        ] {
            let env = crate::reducibility::register(&base, &n("wrap"), status).unwrap();
            assert_eq!(
                admitted(&env, wrapped.clone(), "succ_rule"),
                expected,
                "{status:?}"
            );
        }
        // A rule rooted at a reducible head is keyed by its unfolding's head, as the pin's
        // `whnfR` keys it; a plain definition keys itself.
        let pattern = Expr::app(c("wrap"), bvar(0));
        let head = |env: &Environment| {
            let table = crate::reducibility::table(env).unwrap();
            simp_pattern_key(env, &table, &pattern).unwrap()
        };
        let reducible = crate::reducibility::register(
            &base,
            &n("wrap"),
            crate::reducibility::Reducibility::Reducible,
        )
        .unwrap();
        assert_eq!(head(&reducible).head, n("Nat.succ"));
        assert!(head(&reducible).args.is_empty());
        assert_eq!(head(&base).head, n("wrap"));
        // Unfolding substitutes the actual arguments, so the unfolded statement keeps its own
        // keys: `cop m n := f m = n` (like `Nat.Coprime`) is keyed as `Eq Nat (f _) _`.
        let cop = reducible
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: n("cop"),
                    level_params: Vec::new(),
                    type_: pi(
                        nat.clone(),
                        pi(nat.clone(), Expr::sort(Level::zero()), BinderInfo::Default),
                        BinderInfo::Default,
                    ),
                },
                value: Expr::lam(
                    Name::anonymous(),
                    nat.clone(),
                    Expr::lam(
                        Name::anonymous(),
                        nat.clone(),
                        eq(nat.clone(), Expr::app(c("f"), bvar(1)), bvar(0)),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![n("cop")],
            }))
            .unwrap();
        let cop = crate::reducibility::register(
            &cop,
            &n("cop"),
            crate::reducibility::Reducibility::Reducible,
        )
        .unwrap();
        let table = crate::reducibility::table(&cop).unwrap();
        let key = simp_pattern_key(&cop, &table, &apps(c("cop"), &[bvar(1), bvar(0)])).unwrap();
        assert_eq!(key.head, n("Eq"));
        assert_eq!(
            key.args,
            [SimpArgKey::Const(n("Nat")), SimpArgKey::Const(n("f"))]
        );
        // Partially applied, the unfolding is a `fun`: left open, as the pin's `.other`.
        assert!(simp_pattern_key(&cop, &table, &Expr::app(c("cop"), bvar(0))).is_none());
        // A rule rooted at a `∀` is keyed `.arrow` and admitted only where the target has a
        // `∀`; one rooted at a `fun` is keyed `.other` and admitted only where the target has
        // a `fun` or a metavariable head.
        let arrow_rule =
            simp_pattern_key(&cop, &table, &pi(c("Nat"), c("Nat"), BinderInfo::Default)).unwrap();
        assert_eq!(arrow_rule.head, simp_arrow_key());
        let other_rule = simp_pattern_key(
            &cop,
            &table,
            &Expr::lam(Name::anonymous(), c("Nat"), bvar(0), BinderInfo::Default),
        )
        .unwrap();
        assert_eq!(other_rule.head, simp_other_key());
        let mut context = Context::new(&base, Budget::DEFAULT);
        let plain = context.simp_target_index(&f(numeral(1))).unwrap().unwrap();
        assert!(!plain.admits(&arrow_rule) && !plain.admits(&other_rule));
        let index = |context: &mut Context, side: Expr| {
            context
                .simp_target_index(&eq(c("Nat"), f(numeral(1)), side))
                .unwrap()
                .unwrap()
        };
        let lambda = index(
            &mut context,
            Expr::lam(Name::anonymous(), c("Nat"), bvar(0), BinderInfo::Default),
        );
        assert!(lambda.admits(&other_rule) && !lambda.admits(&arrow_rule));
        let forall = index(&mut context, pi(c("Nat"), c("Nat"), BinderInfo::Default));
        assert!(forall.admits(&arrow_rule) && !forall.admits(&other_rule));
        let pending = index(
            &mut context,
            Expr::app(Expr::mvar(MVarId(n("pending"))), numeral(1)),
        );
        assert!(pending.admits(&other_rule) && !pending.admits(&arrow_rule));
    }

    #[test]
    fn a_rule_is_tried_only_at_the_nodes_its_key_admits() {
        let env = environment();
        let mut context = Context::new(&env, Budget::DEFAULT);
        for name in ["x", "y"] {
            context
                .txn
                .lctx
                .add_param(FVarId(n(name)), n(name), c("Nat"), BinderInfo::Default);
        }
        context.txn.lctx.add_param(
            FVarId(n("g")),
            n("g"),
            pi(c("Nat"), c("Nat"), BinderInfo::Default),
            BinderInfo::Default,
        );
        context.txn.lctx.add_let(
            FVarId(n("z")),
            n("z"),
            c("Nat"),
            Expr::app(c("f"), Expr::fvar(FVarId(n("x")))),
        );
        let rule = |name: &str| {
            SimpRule::registered(scope::simp::SimpEntry {
                declaration: n(name),
                proof: None,
                priority: 1000,
                reverse: false,
                post: true,
                order: 0,
            })
        };
        let local = |name: &str| Expr::fvar(FVarId(n(name)));
        let f_x = Expr::app(c("f"), local("x"));
        let equation = eq(c("Nat"), f_x.clone(), local("y"));
        let succ = Expr::app(c("Nat.succ"), local("x"));
        let binder = Expr::lam(Name::anonymous(), c("Nat"), bvar(0), BinderInfo::Default);
        // `fx : f a = b` rewrites at `f x` only; `fne : ¬ f a = b` at the equation only.
        let rewrite = context.simp_rule_node_key(&rule("fx")).unwrap().unwrap();
        let refutation = context.simp_rule_node_key(&rule("fne")).unwrap().unwrap();
        for (node, rewrites, refutes) in [
            (f_x, true, false),
            (equation, false, true),
            (succ, false, false),
            // A parameter, alone or applied, is the pin's `.fvar` key and a sort its
            // `.other` key: no constant-rooted rule is retrieved there. A let-bound local
            // is keyed by its value, so `z := f x` admits the rule rooted at `f` and not the
            // one rooted at the equation. A binder admits only a rule rooted at a binder.
            (local("x"), false, false),
            (Expr::app(local("g"), local("x")), false, false),
            (Expr::sort(Level::zero()), false, false),
            (local("z"), true, false),
            (binder, false, false),
            // A raw literal is a literal key: no constant-rooted rule matches it.
            (
                Expr::lit(fln_core::expr::Literal::Nat(
                    fln_core::expr::NatLit::from_u64(2),
                )),
                false,
                false,
            ),
        ] {
            assert_eq!(
                context.simp_node_admits(&rewrite, &node).unwrap(),
                rewrites,
                "{node:?}"
            );
            assert_eq!(
                context.simp_node_admits(&refutation, &node).unwrap(),
                refutes,
                "{node:?}"
            );
        }
        // Explicit and local rules are unkeyed and try every node.
        assert!(
            context
                .simp_rule_node_key(&SimpRule::Local(FVarId(n("x"))))
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn keys_compare_the_heads_of_an_arguments_own_arguments() {
        use fln_env::constants::{AxiomVal, ConstantVal};
        let nat = c("Nat");
        let f = |arg: Expr| Expr::app(c("f"), arg);
        // `fff : ∀ a b : Nat, f (f (f a)) = b` rewrites at `f (f (f _))`.
        let env = environment()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("fff"),
                    level_params: Vec::new(),
                    type_: pi(
                        nat.clone(),
                        pi(
                            nat.clone(),
                            eq(nat.clone(), f(f(f(bvar(1)))), bvar(0)),
                            BinderInfo::Default,
                        ),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap();
        let mut context = Context::new(&env, Budget::DEFAULT);
        for name in ["x", "y"] {
            context
                .txn
                .lctx
                .add_param(FVarId(n(name)), n(name), nat.clone(), BinderInfo::Default);
        }
        let rule = SimpRule::registered(scope::simp::SimpEntry {
            declaration: n("fff"),
            proof: None,
            priority: 1000,
            reverse: false,
            post: true,
            order: 0,
        });
        let key = context.simp_rule_node_key(&rule).unwrap().unwrap();
        assert_eq!(key.head, n("f"));
        assert_eq!(
            key.args,
            [SimpArgKey::App(n("f"), vec![SimpArgKey::Const(n("f"))])]
        );
        let local = |name: &str| Expr::fvar(FVarId(n(name)));
        for (node, admitted) in [
            (f(f(f(local("x")))), true),
            // The argument's head agrees and its own argument is a parameter.
            (f(f(local("x"))), false),
            (f(local("x")), false),
        ] {
            let target = eq(nat.clone(), node.clone(), local("y"));
            let index = context.simp_target_index(&target).unwrap();
            assert_eq!(
                context.simp_rule_admitted(&rule, index.as_ref(), SimpKeySide::Rewrite),
                admitted,
                "{target:?}"
            );
            assert_eq!(
                context.simp_node_admits(&key, &node).unwrap(),
                admitted,
                "{node:?}"
            );
        }
    }

    #[test]
    fn an_explicit_argument_is_keyed_unless_it_is_certainly_a_proof() {
        use fln_env::constants::{AxiomVal, ConstantVal};
        let nat = c("Nat");
        let u = Level::param(n("u"));
        // `g {α : Sort u} (x : α) : α` returns data or a proof depending on `α`;
        // `k (m : Nat) (h : m = m) : Nat` takes a proof.
        let env = [
            (
                "g",
                vec![n("u")],
                pi(
                    Expr::sort(u.clone()),
                    pi(bvar(0), bvar(1), BinderInfo::Default),
                    BinderInfo::Implicit,
                ),
            ),
            (
                "k",
                Vec::new(),
                pi(
                    nat.clone(),
                    pi(
                        eq(nat.clone(), bvar(0), bvar(0)),
                        nat.clone(),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
            ),
        ]
        .into_iter()
        .fold(environment(), |env, (name, level_params, type_)| {
            env.add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n(name),
                    level_params,
                    type_,
                },
                is_unsafe: false,
            }))
            .unwrap()
        });
        let table = crate::reducibility::table(&env).unwrap();
        let key = |pattern: Expr| simp_pattern_key(&env, &table, &pattern).unwrap();
        let sort_eq = |type_: Expr, left: Expr, right: Expr| {
            apps(
                Expr::const_(n("Eq"), vec![u.clone()]),
                &[type_, left, right],
            )
        };
        let g = |type_: Expr, arg: Expr| apps(Expr::const_(n("g"), vec![u.clone()]), &[type_, arg]);
        // At a `Sort u` the pin's `isProof` cannot see a proposition, so `g α x` is keyed.
        let undecided = key(sort_eq(bvar(2), g(bvar(2), bvar(1)), bvar(1)));
        assert_eq!(undecided.args, [SimpArgKey::Any, SimpArgKey::Const(n("g"))]);
        // A proof argument (`h : m = m`) is never keyed, even when it is a constant.
        let proof = key(apps(c("k"), &[bvar(1), c("fx")]));
        assert_eq!(proof.head, n("k"));
        assert!(proof.args.is_empty(), "{proof:?}");
    }

    #[test]
    fn a_reducible_target_node_is_keyed_by_its_unfolding() {
        use fln_env::constants::{DefinitionSafety, DefinitionVal};
        let nat = c("Nat");
        let prop = Expr::sort(Level::zero());
        let abbrev = |name: &str, type_: Expr, value: Expr| {
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: n(name),
                    level_params: Vec::new(),
                    type_,
                },
                value,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![n(name)],
            })
        };
        // `wrap a := f a` unfolds to an application of `f`; `imp p q := p → q` to an arrow.
        let env = environment()
            .add_decl(abbrev(
                "wrap",
                pi(nat.clone(), nat.clone(), BinderInfo::Default),
                Expr::lam(
                    Name::anonymous(),
                    nat.clone(),
                    Expr::app(c("f"), bvar(0)),
                    BinderInfo::Default,
                ),
            ))
            .unwrap()
            .add_decl(abbrev(
                "imp",
                pi(
                    prop.clone(),
                    pi(prop.clone(), prop.clone(), BinderInfo::Default),
                    BinderInfo::Default,
                ),
                Expr::lam(
                    Name::anonymous(),
                    prop.clone(),
                    Expr::lam(
                        Name::anonymous(),
                        prop.clone(),
                        pi(bvar(1), bvar(1), BinderInfo::Default),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
            ))
            .unwrap()
            // `apply g a := g a` unfolds to an application of a local, as `dsimp2`'s `eval`.
            .add_decl(abbrev(
                "apply",
                pi(
                    pi(nat.clone(), nat.clone(), BinderInfo::Default),
                    pi(nat.clone(), nat.clone(), BinderInfo::Default),
                    BinderInfo::Default,
                ),
                Expr::lam(
                    Name::anonymous(),
                    pi(nat.clone(), nat.clone(), BinderInfo::Default),
                    Expr::lam(
                        Name::anonymous(),
                        nat.clone(),
                        Expr::app(bvar(1), bvar(0)),
                        BinderInfo::Default,
                    ),
                    BinderInfo::Default,
                ),
            ))
            .unwrap();
        let mut context = Context::new(&env, Budget::DEFAULT);
        context
            .txn
            .lctx
            .add_param(FVarId(n("x")), n("x"), nat.clone(), BinderInfo::Default);
        context.txn.lctx.add_param(
            FVarId(n("g")),
            n("g"),
            pi(nat.clone(), nat.clone(), BinderInfo::Default),
            BinderInfo::Default,
        );
        for name in ["p", "q"] {
            context
                .txn
                .lctx
                .add_param(FVarId(n(name)), n(name), prop.clone(), BinderInfo::Default);
        }
        let rule = SimpRule::registered(scope::simp::SimpEntry {
            declaration: n("fx"),
            proof: None,
            priority: 1000,
            reverse: false,
            post: true,
            order: 0,
        });
        let key = context.simp_rule_node_key(&rule).unwrap().unwrap();
        let local = |name: &str| Expr::fvar(FVarId(n(name)));
        let binder = SimpKey::new(simp_arrow_key(), 0, Vec::new(), false);
        let other = SimpKey::new(simp_other_key(), 0, Vec::new(), false);
        let wrapped = Expr::app(c("wrap"), local("x"));
        let implication = apps(c("imp"), &[local("p"), local("q")]);
        assert!(context.simp_node_admits(&key, &wrapped).unwrap());
        assert!(!context.simp_node_admits(&binder, &wrapped).unwrap());
        assert!(!context.simp_node_admits(&key, &implication).unwrap());
        assert!(context.simp_node_admits(&binder, &implication).unwrap());
        assert!(!context.simp_node_admits(&other, &implication).unwrap());
        // A pending proof `?h x` is the pin's `.other` key: neither `fx`'s rule nor a rule
        // rooted at a `∀` is retrieved there.
        let pending = Expr::app(Expr::mvar(MVarId(n("pending"))), local("x"));
        assert!(!context.simp_node_admits(&key, &pending).unwrap());
        assert!(!context.simp_node_admits(&binder, &pending).unwrap());
        assert!(context.simp_node_admits(&other, &pending).unwrap());
        // `apply g x` is keyed as `g x`, the pin's `.fvar g 1`: neither rule is retrieved.
        let applied = apps(c("apply"), &[local("g"), local("x")]);
        assert!(!context.simp_node_admits(&key, &applied).unwrap());
        assert!(!context.simp_node_admits(&binder, &applied).unwrap());
        // `apply` and `apply g` unfold to lambdas, which the pin does not key: it keys them
        // by `apply` itself, where no rule key here is rooted.
        for short in [c("apply"), Expr::app(c("apply"), local("g"))] {
            assert!(!context.simp_node_admits(&key, &short).unwrap());
            assert!(!context.simp_node_admits(&binder, &short).unwrap());
            assert!(context.simp_root_index(&short).unwrap().is_some());
        }
        // Unfolding into `f x` still admits `f`'s rule: the filter follows the unfolding.
        let unfolds_to_f = apps(
            c("apply"),
            &[
                Expr::lam(
                    Name::anonymous(),
                    nat.clone(),
                    Expr::app(c("f"), bvar(0)),
                    BinderInfo::Default,
                ),
                local("x"),
            ],
        );
        assert!(context.simp_node_admits(&key, &unfolds_to_f).unwrap());
    }

    /// The source seed, which declares the structure `And` (`And.intro (left : a) (right : b)`).
    fn seeded_context() -> Context {
        use fln_env::environment::{DeclarationBudget, DeclarationCommitted};
        use fln_env::pmap::CollisionBudget;
        use fln_kernel::capability::{Published, admit};
        use fln_kernel::council::{Council, CouncilOutcome, convene};
        let mut env = Environment::new();
        let budget = Budget::for_stack_bytes(2 * 1024 * 1024);
        for declaration in crate::seed::source_seed_declarations() {
            let Outcome::Complete(admitted) = admit(&env, declaration, budget) else {
                panic!("seed nonanswer")
            };
            let CouncilOutcome::Agreed(checked) = convene(&Council::nobody_was_asked(), admitted)
            else {
                panic!("seed rejected")
            };
            env = match checked.publish(
                DeclarationBudget::default(),
                CollisionBudget::default(),
                None,
            ) {
                Outcome::Complete(Published::Committed(DeclarationCommitted::Published(
                    result,
                ))) => result.environment,
                Outcome::Complete(Published::BlockCommitted(result)) => result.environment,
                other => panic!("seed publication {other:?}"),
            };
        }
        Context::new(&env, budget)
    }

    /// A primitive projection `h.1` is keyed by its projection function, `And.left`, so a
    /// rule keyed by another head is not tried there. Unindexed, every rule was: each
    /// `*.sizeOf_spec` rule was tried at `hiddenSize.1 a` inside a `termination_by`
    /// measure, some 14,000 heartbeats apiece.
    #[test]
    fn a_primitive_projection_is_keyed_by_its_projection_function() {
        let mut context = seeded_context();
        let prop = Expr::sort(Level::zero());
        let mut local = |name: &str, type_: Expr| {
            let id = FVarId(n(name));
            context
                .txn
                .lctx
                .add_param(id.clone(), n(name), type_, BinderInfo::Default);
            Expr::fvar(id)
        };
        let p = local("p", prop.clone());
        let q = local("q", prop);
        let h = local("h", Expr::app(Expr::app(c("And"), p), q));
        let node = Expr::proj(n("And"), 0, h);
        let rule = |head: &str| SimpKey::new(n(head), 3, Vec::new(), false);
        assert!(context.simp_node_admits(&rule("And.left"), &node).unwrap());
        assert!(!context.simp_node_admits(&rule("Nat.succ"), &node).unwrap());
        assert!(!context.simp_node_admits(&rule("And.right"), &node).unwrap());
        let index = context.simp_target_index(&node).unwrap().unwrap();
        assert!(index.admits(&rule("And.left")));
    }

    fn discharger_body(parsed: &fln_parse::ParsedDefinition) -> &Syntax {
        let mut pending = vec![parsed.syntax()];
        while let Some(syntax) = pending.pop() {
            if let Syntax::Node { kind, args, .. } = syntax {
                if kind == &parser_kind(&["Tactic", "discharger"]) {
                    return &args[3];
                }
                pending.extend(args);
            }
        }
        panic!("parsed custom discharger");
    }

    fn discharger_context() -> (Context, Expr, Expr) {
        let mut context = seeded_context();
        let p = Expr::fvar(FVarId(n("P")));
        let h = Expr::fvar(FVarId(n("h")));
        context.txn.lctx.add_param(
            FVarId(n("P")),
            n("P"),
            Expr::sort(Level::zero()),
            BinderInfo::Default,
        );
        context
            .txn
            .lctx
            .add_param(FVarId(n("h")), n("h"), p.clone(), BinderInfo::Default);
        // A pre-existing goal must survive both success and failure unchanged.
        context.proof_goal(p.clone()).unwrap();
        (context, p, h)
    }

    #[test]
    fn custom_dischargers_return_closed_evidence_without_retaining_temporary_goals() {
        for tactic in ["exact h", "first | fail | exact h"] {
            let parsed = fln_parse::parse_definition(
                format!("theorem t : True := by simp (discharger := {tactic}) only").as_bytes(),
            )
            .unwrap();
            let (mut context, target, expected) = discharger_context();
            let mvars = context.txn.mvars.clone();
            let locals = context.txn.lctx.clone();
            let universes = context.txn.universes.assignments().clone();
            let before = context.txn.budget.heartbeats_consumed;
            let result = context
                .simp_tactic_discharge(discharger_body(&parsed), &target)
                .unwrap();
            assert_eq!(result, Some(expected));
            assert_eq!(context.txn.mvars, mvars);
            assert_eq!(context.txn.lctx, locals);
            assert_eq!(context.txn.universes.assignments(), &universes);
            assert_eq!(context.txn.budget.current_rec_depth, 0);
            assert_eq!(context.simp_discharge_depth, 0);
            assert!(context.txn.budget.heartbeats_consumed > before);
        }
    }

    #[test]
    fn custom_dischargers_use_ordinary_reduction_without_changing_simp_policy() {
        let (mut initial, _, _) = discharger_context();
        let target = Expr::fvar(FVarId(n("Q")));
        initial.txn.lctx.add_param(
            FVarId(n("Q")),
            n("Q"),
            Expr::sort(Level::zero()),
            BinderInfo::Default,
        );
        let wrapped = Expr::app(
            Expr::lam(
                Name::anonymous(),
                Expr::sort(Level::zero()),
                Expr::bvar(0).unwrap(),
                BinderInfo::Default,
            ),
            target.clone(),
        );
        initial.txn.lctx.add_param(
            FVarId(n("wrapped")),
            n("wrapped"),
            wrapped.clone(),
            BinderInfo::Default,
        );
        let policy = crate::source::reduce::SimpReductionConfig {
            beta: false,
            ..Default::default()
        };
        initial.simp_reductions = Some(policy);
        initial.simp_active_reductions = Some(policy);
        assert!(!initial.proof_types_match(&wrapped, &target).unwrap());
        for (tactic, expected) in [
            ("assumption", Some(Expr::fvar(FVarId(n("wrapped"))))),
            ("assumption; fail", None),
        ] {
            let parsed = fln_parse::parse_definition(
                format!("theorem t : True := by simp (discharger := {tactic}) only").as_bytes(),
            )
            .unwrap();
            let mut context = initial.clone();
            let result = context
                .simp_tactic_discharge(discharger_body(&parsed), &target)
                .unwrap();
            assert_eq!(result, expected, "{tactic}");
            assert_eq!(context.simp_reductions, Some(policy));
            assert_eq!(context.simp_active_reductions, Some(policy));
            assert_eq!(context.txn.mvars, initial.txn.mvars);
            assert_eq!(context.txn.lctx, initial.txn.lctx);
            if expected.is_none() {
                assert_eq!(context.next, initial.next);
            }
            assert_eq!(context.txn.budget.current_rec_depth, 0);
            assert!(!context.proof_types_match(&wrapped, &target).unwrap());
        }
    }

    #[test]
    fn failed_custom_dischargers_discard_local_changes_without_refunding_work() {
        for tactic in [
            "skip",
            "clear h; fail",
            "have temporary : P := h; fail",
            "exact h; fail",
        ] {
            let parsed = fln_parse::parse_definition(
                format!("theorem t : True := by simp (discharger := {tactic}) only").as_bytes(),
            )
            .unwrap();
            let (mut context, target, _) = discharger_context();
            let original = context.clone();
            assert_eq!(
                context
                    .simp_tactic_discharge(discharger_body(&parsed), &target)
                    .unwrap(),
                None,
                "{tactic}"
            );
            assert_eq!(context.txn.mvars, original.txn.mvars);
            assert_eq!(context.txn.lctx, original.txn.lctx);
            assert_eq!(context.txn.env, original.txn.env);
            assert_eq!(context.next, original.next);
            assert!(
                context.txn.budget.heartbeats_consumed > original.txn.budget.heartbeats_consumed
            );
        }
    }

    #[test]
    fn custom_dischargers_cannot_assign_an_enclosing_unresolved_universe() {
        for fallback in [false, true] {
            let tactic = if fallback {
                "first | exact consume A a | exact h"
            } else {
                "exact consume A a"
            };
            let parsed = fln_parse::parse_definition(
                format!("theorem t : True := by simp (discharger := {tactic}) only").as_bytes(),
            )
            .unwrap();
            let (mut context, target, evidence) = discharger_context();
            let universe = context.level().unwrap();
            let fln_core::level::LevelView::MVar(id) = universe.view() else {
                panic!("fresh universe");
            };
            let id = id.clone();
            let a_type = Expr::fvar(FVarId(n("A")));
            for (name, type_) in [
                ("A", Expr::sort(universe)),
                ("a", a_type),
                (
                    "consume",
                    pi(
                        Expr::sort(Level::one()),
                        pi(bvar(0), target.clone(), BinderInfo::Default),
                        BinderInfo::Default,
                    ),
                ),
            ] {
                context
                    .txn
                    .lctx
                    .add_param(FVarId(n(name)), n(name), type_, BinderInfo::Default);
            }
            let original = context.clone();
            assert_eq!(
                context
                    .simp_tactic_discharge(discharger_body(&parsed), &target)
                    .unwrap(),
                fallback.then_some(evidence),
                "the inadmissible first branch must fail before first chooses a result"
            );
            assert!(!context.txn.universes.is_assigned(&id));
            assert_eq!(context.txn.universes, original.txn.universes);
            assert_eq!(context.txn.mvars, original.txn.mvars);
            assert_eq!(context.txn.lctx, original.txn.lctx);
        }
    }

    #[test]
    fn custom_dischargers_retry_without_assigning_enclosing_expression_holes() {
        for fallback in [false, true] {
            let tactic = if fallback {
                "first | exact consume q | exact h"
            } else {
                "exact consume q"
            };
            let parsed = fln_parse::parse_definition(
                format!("theorem t : True := by simp (discharger := {tactic}) only").as_bytes(),
            )
            .unwrap();
            let (mut context, target, evidence) = discharger_context();
            let unknown = context.hole(c("Nat")).unwrap();
            let ExprNode::MVar { id } = unknown.node() else {
                panic!("fresh expression hole");
            };
            let id = id.clone();
            let predicate = Expr::fvar(FVarId(n("Q")));
            for (name, type_) in [
                (
                    "Q",
                    pi(c("Nat"), Expr::sort(Level::zero()), BinderInfo::Default),
                ),
                ("q", Expr::app(predicate.clone(), unknown)),
                (
                    "consume",
                    pi(
                        Expr::app(predicate, c("Nat.zero")),
                        target.clone(),
                        BinderInfo::Default,
                    ),
                ),
            ] {
                context
                    .txn
                    .lctx
                    .add_param(FVarId(n(name)), n(name), type_, BinderInfo::Default);
            }
            let original = context.clone();
            assert_eq!(
                context
                    .simp_tactic_discharge(discharger_body(&parsed), &target)
                    .unwrap(),
                fallback.then_some(evidence),
            );
            assert!(!context.txn.mvars.is_assigned(&id));
            assert_eq!(context.txn.mvars, original.txn.mvars);
            assert_eq!(context.txn.universes, original.txn.universes);
            assert_eq!(context.txn.lctx, original.txn.lctx);
        }
    }

    #[test]
    fn custom_discharger_scopes_allow_fresh_universes_in_either_orientation() {
        for reverse in [false, true] {
            let (mut context, _, _) = discharger_context();
            let outer = context.level().unwrap();
            let fln_core::level::LevelView::MVar(outer_id) = outer.view() else {
                panic!("outer universe");
            };
            let outer_id = outer_id.clone();
            context.start_simp_discharge_scope();
            let fresh = context.level().unwrap();
            let fln_core::level::LevelView::MVar(fresh_id) = fresh.view() else {
                panic!("fresh universe");
            };
            let fresh_id = fresh_id.clone();
            let old_sort = Expr::sort(outer.clone());
            let new_sort = Expr::sort(fresh);
            let (left, right) = if reverse {
                (&new_sort, &old_sort)
            } else {
                (&old_sort, &new_sort)
            };
            context
                .txn
                .unify(left, right, UnificationBudget::new(context.kernel))
                .unwrap();
            assert!(!context.txn.universes.is_assigned(&outer_id));
            assert_eq!(
                context.txn.universes.get_assignment(&fresh_id),
                Some(&outer)
            );
        }
    }

    #[test]
    fn custom_dischargers_leave_enclosing_pending_equations_suspended() {
        let parsed = fln_parse::parse_definition(
            b"theorem t : True := by simp (discharger := exact h) only",
        )
        .unwrap();
        let (mut context, target, evidence) = discharger_context();
        let unknown = context.hole(c("Nat")).unwrap();
        let original_mvars = context.txn.mvars.clone();
        context
            .equations
            .push(SourceEquation::inference(unknown.clone(), c("Nat.zero")));
        assert_eq!(
            context
                .simp_tactic_discharge(discharger_body(&parsed), &target)
                .unwrap(),
            Some(evidence)
        );
        assert_eq!(context.txn.mvars, original_mvars);
        assert_eq!(context.equations.len(), 1);
        assert_eq!(context.equations[0].sides, (unknown, c("Nat.zero")));
    }

    #[test]
    fn custom_discharger_budget_stops_are_typed_nonanswers_with_isolated_state() {
        let parsed = fln_parse::parse_definition(
            b"theorem t : True := by simp (discharger := exact h) only",
        )
        .unwrap();
        let body = discharger_body(&parsed);
        let (original, target, _) = discharger_context();
        let mut completed = original.clone();
        assert!(
            completed
                .simp_tactic_discharge(body, &target)
                .unwrap()
                .is_some()
        );
        let before = original.txn.budget.heartbeats_consumed;
        let work = completed.txn.budget.heartbeats_consumed - before;
        for allowance in [0, 1, work / 2, work - 1] {
            let mut limited = original.clone();
            limited.txn.budget.max_heartbeats = before + allowance;
            let problem = limited
                .simp_tactic_discharge(body, &target)
                .expect_err("budget stop must not become an unavailable premise");
            assert!(
                matches!(
                    &problem,
                    NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit)
                ) || matches!(&problem, NatDefinitionElabError::Inference(SourceInferenceError::Unification(reason)) if matches!(reason.as_ref(), UnificationError::HeartbeatLimit)),
                "{allowance}: {problem:?}"
            );
            assert!(!backtrack::recoverable(&problem));
            assert_eq!(limited.txn.mvars, original.txn.mvars);
            assert_eq!(limited.txn.lctx, original.txn.lctx);
            assert_eq!(limited.txn.env, original.txn.env);
            match &problem {
                NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit) => {
                    // The source meter increments before checking its bound.
                    assert!(limited.txn.budget.heartbeats_consumed > before + allowance);
                }
                NatDefinitionElabError::Inference(SourceInferenceError::Unification(reason))
                    if matches!(reason.as_ref(), UnificationError::HeartbeatLimit) =>
                {
                    // The unifier checks before executing its next step. It
                    // consumes exactly the remaining allowance, not a phantom
                    // step beyond it; the enclosing callback retains it all.
                    assert_eq!(limited.txn.budget.heartbeats_consumed, before + allowance);
                }
                _ => unreachable!("resource family checked above"),
            }
        }
        for host_limit in [false, true] {
            let mut limited = original.clone();
            if host_limit {
                limited.simp_discharge_depth = MAX_DISCHARGER_FRAMES;
            } else {
                limited.txn.budget.max_rec_depth = 0;
            }
            let problem = limited.simp_tactic_discharge(body, &target).unwrap_err();
            assert!(matches!(
                problem,
                NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit)
            ));
            assert!(!backtrack::recoverable(&problem));
            assert_eq!(limited.txn.mvars, original.txn.mvars);
            assert_eq!(limited.txn.lctx, original.txn.lctx);
        }
    }

    #[test]
    fn lambda_arg_key_and_local_equational_rules_filter_non_matching_nodes() {
        let nat = c("Nat");
        let fn_nat = pi(nat.clone(), nat.clone(), BinderInfo::Default);
        let lam_id = Expr::lam(Name::anonymous(), nat.clone(), bvar(0), BinderInfo::Default);
        let lam_const = Expr::lam(
            Name::anonymous(),
            nat.clone(),
            c("Nat.zero"),
            BinderInfo::Default,
        );
        let lam_eta = Expr::lam(
            Name::anonymous(),
            nat.clone(),
            Expr::app(c("const_fn"), bvar(0)),
            BinderInfo::Default,
        );
        let env = environment()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("map"),
                    level_params: Vec::new(),
                    type_: pi(
                        fn_nat.clone(),
                        pi(nat.clone(), nat.clone(), BinderInfo::Default),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("const_fn"),
                    level_params: Vec::new(),
                    type_: fn_nat.clone(),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("id_map_prime"),
                    level_params: Vec::new(),
                    type_: pi(
                        nat.clone(),
                        eq(
                            nat.clone(),
                            Expr::app(Expr::app(c("map"), lam_id.clone()), bvar(0)),
                            bvar(0),
                        ),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("const_map"),
                    level_params: Vec::new(),
                    type_: pi(
                        nat.clone(),
                        eq(
                            nat.clone(),
                            Expr::app(Expr::app(c("map"), c("const_fn")), bvar(0)),
                            bvar(0),
                        ),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap();
        let mut context = Context::new(&env, Budget::DEFAULT);
        let global_rule = SimpRule::registered(scope::simp::SimpEntry {
            declaration: n("id_map_prime"),
            proof: None,
            priority: 1000,
            reverse: false,
            post: true,
            order: 0,
        });
        let key = context.simp_rule_node_key(&global_rule).unwrap().unwrap();
        assert_eq!(key.args, vec![SimpArgKey::Lam]);
        let lam_target = Expr::app(Expr::app(c("map"), lam_const), c("Nat.zero"));
        let const_target = Expr::app(Expr::app(c("map"), c("const_fn")), c("Nat.zero"));
        let eta_target = Expr::app(Expr::app(c("map"), lam_eta), c("Nat.zero"));
        assert!(context.simp_node_admits(&key, &lam_target).unwrap());
        assert!(!context.simp_node_admits(&key, &const_target).unwrap());
        // Eta-reducible `fun a => const_fn a` keys as `const_fn`, matching `const_map`
        // (analogous to `y >>= fun a => pure a` matching `bind_pure`).
        let const_rule = SimpRule::registered(scope::simp::SimpEntry {
            declaration: n("const_map"),
            proof: None,
            priority: 1000,
            reverse: false,
            post: true,
            order: 1,
        });
        let const_key = context.simp_rule_node_key(&const_rule).unwrap().unwrap();
        assert_eq!(const_key.args, vec![SimpArgKey::Const(n("const_fn"))]);
        assert!(context.simp_node_admits(&const_key, &eta_target).unwrap());
        assert!(!context.simp_node_admits(&const_key, &lam_target).unwrap());
        assert!(!context.simp_node_admits(&key, &eta_target).unwrap());

        let local_eq_type = pi(
            nat.clone(),
            eq(
                nat.clone(),
                Expr::app(Expr::app(c("map"), lam_id), bvar(0)),
                bvar(0),
            ),
            BinderInfo::Default,
        );
        let local_eq_id = FVarId(n("h_map"));
        context.txn.lctx.add_param(
            local_eq_id.clone(),
            n("h_map"),
            local_eq_type.clone(),
            BinderInfo::Default,
        );
        let local_autoparam_id = FVarId(n("h_map_auto"));
        context.txn.lctx.add_param(
            local_autoparam_id.clone(),
            n("h_map_auto"),
            apps(c("autoParam"), &[local_eq_type, c("Nat.zero")]),
            BinderInfo::Default,
        );
        let local_nat_id = FVarId(n("n_val"));
        context
            .txn
            .lctx
            .add_param(local_nat_id.clone(), n("n_val"), nat, BinderInfo::Default);
        for id in [local_eq_id, local_autoparam_id] {
            let local_key = context
                .simp_rule_node_key(&SimpRule::Local(id))
                .unwrap()
                .unwrap();
            assert_eq!(local_key.head, n("map"));
            assert_eq!(local_key.arity, 2);
            assert_eq!(local_key.args, vec![SimpArgKey::Lam]);
            assert!(context.simp_node_admits(&local_key, &lam_target).unwrap());
            assert!(!context.simp_node_admits(&local_key, &const_target).unwrap());
        }
        assert!(
            context
                .simp_rule_node_key(&SimpRule::Local(local_nat_id))
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn arrow_keys_filter_by_domain_and_body_while_admitting_reducible_abbrevs() {
        use fln_core::level::Level;
        use fln_env::constants::{
            AxiomVal, ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
        };
        let n = |s: &str| Name::from_components(s.split('.'));
        let c = |s: &str| Expr::const_(n(s), Vec::new());
        let bvar = |i| Expr::bvar(i).unwrap();
        let pi = |d, b, info| Expr::forall_e(Name::anonymous(), d, b, info);
        let prop = Expr::sort(Level::zero());
        let eq = |ty, a, b| {
            Expr::app(
                Expr::app(Expr::app(Expr::const_(n("Eq"), vec![Level::one()]), ty), a),
                b,
            )
        };
        let env = Environment::new()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("Nat"),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("True"),
                    level_params: Vec::new(),
                    type_: prop.clone(),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("False"),
                    level_params: Vec::new(),
                    type_: prop.clone(),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: n("MyTrue"),
                    level_params: Vec::new(),
                    type_: prop.clone(),
                },
                value: c("True"),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![n("MyTrue")],
            }))
            .unwrap()
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: n("MyFalse"),
                    level_params: Vec::new(),
                    type_: prop.clone(),
                },
                value: c("False"),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![n("MyFalse")],
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("Eq"),
                    level_params: vec![n("u")],
                    type_: pi(
                        Expr::sort(Level::param(n("u"))),
                        pi(
                            bvar(0),
                            pi(bvar(1), prop.clone(), BinderInfo::Default),
                            BinderInfo::Default,
                        ),
                        BinderInfo::Implicit,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("false_implies"),
                    level_params: Vec::new(),
                    type_: pi(
                        prop.clone(),
                        eq(
                            prop.clone(),
                            pi(c("False"), bvar(0), BinderInfo::Default),
                            c("True"),
                        ),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("implies_true"),
                    level_params: Vec::new(),
                    type_: pi(
                        prop.clone(),
                        eq(
                            prop.clone(),
                            pi(bvar(0), c("True"), BinderInfo::Default),
                            c("True"),
                        ),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("imp_self"),
                    level_params: Vec::new(),
                    type_: pi(
                        prop.clone(),
                        eq(
                            prop.clone(),
                            pi(bvar(0), bvar(1), BinderInfo::Default),
                            c("True"),
                        ),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap();
        let table = crate::reducibility::table(&env).unwrap();
        let false_imp = simp_type_keys(
            &env,
            &table,
            &env.find(&n("false_implies")).unwrap().constant_val().type_,
            false,
            false,
        )[0]
        .clone()
        .unwrap();
        let imp_true = simp_type_keys(
            &env,
            &table,
            &env.find(&n("implies_true")).unwrap().constant_val().type_,
            false,
            false,
        )[0]
        .clone()
        .unwrap();
        let imp_self = simp_type_keys(
            &env,
            &table,
            &env.find(&n("imp_self")).unwrap().constant_val().type_,
            false,
            false,
        )[0]
        .clone()
        .unwrap();
        assert_eq!(false_imp.args, vec![SimpArgKey::Const(n("False"))]);
        assert_eq!(
            imp_true.args,
            vec![SimpArgKey::Any, SimpArgKey::Const(n("True"))]
        );
        assert!(imp_self.args.is_empty());

        let mut ctx = Context::new(&env, Budget::DEFAULT);
        // `∀ (x : Nat), ∀ (y : Nat), x = y`: neither `false_implies` nor `implies_true` admitted.
        let quant_eq = pi(
            c("Nat"),
            pi(
                c("Nat"),
                eq(c("Nat"), bvar(1), bvar(0)),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let idx = ctx.simp_target_index(&quant_eq).unwrap().unwrap();
        assert!(!idx.admits(&false_imp));
        assert!(!idx.admits(&imp_true));
        assert!(idx.admits(&imp_self));
        assert!(!ctx.simp_node_admits(&false_imp, &quant_eq).unwrap());
        assert!(!ctx.simp_node_admits(&imp_true, &quant_eq).unwrap());

        // `∀ (x : Nat), True`: `implies_true` is admitted, `false_implies` is not.
        let nat_to_true = pi(c("Nat"), c("True"), BinderInfo::Default);
        let idx_true = ctx.simp_target_index(&nat_to_true).unwrap().unwrap();
        assert!(idx_true.admits(&imp_true));
        assert!(!idx_true.admits(&false_imp));

        // Reducible aliases (`MyFalse`, `MyTrue`) remain conservatively admitted.
        let my_false_to_my_true = pi(c("MyFalse"), c("MyTrue"), BinderInfo::Default);
        let idx_abbrev = ctx
            .simp_target_index(&my_false_to_my_true)
            .unwrap()
            .unwrap();
        assert!(idx_abbrev.admits(&false_imp));
        assert!(idx_abbrev.admits(&imp_true));
    }

    #[test]
    fn partial_reducible_projection_keys_as_lambda_while_saturated_stays_rigid() {
        use fln_env::constants::{DefinitionSafety, DefinitionVal};

        let type0 = Expr::sort(Level::one());
        let prop = Expr::sort(Level::zero());
        let nat = c("Nat");
        let lam = |binder: Expr, body: Expr| {
            Expr::lam(Name::anonymous(), binder, body, BinderInfo::Default)
        };
        let env = environment()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("Box"),
                    level_params: Vec::new(),
                    type_: pi(type0.clone(), type0.clone(), BinderInfo::Default),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: n("Box.val"),
                    level_params: Vec::new(),
                    type_: pi(
                        type0.clone(),
                        pi(Expr::app(c("Box"), bvar(0)), bvar(1), BinderInfo::Default),
                        BinderInfo::Implicit,
                    ),
                },
                value: lam(
                    type0.clone(),
                    lam(
                        Expr::app(c("Box"), bvar(0)),
                        Expr::proj(n("Box"), 0, bvar(0)),
                    ),
                ),
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
                all: vec![n("Box.val")],
            }))
            .unwrap()
            .add_decl(ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: n("Box.semiVal"),
                    level_params: Vec::new(),
                    type_: pi(
                        type0.clone(),
                        pi(Expr::app(c("Box"), bvar(0)), bvar(1), BinderInfo::Default),
                        BinderInfo::Implicit,
                    ),
                },
                value: lam(
                    type0.clone(),
                    lam(
                        Expr::app(c("Box"), bvar(0)),
                        Expr::proj(n("Box"), 0, bvar(0)),
                    ),
                ),
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![n("Box.semiVal")],
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("map"),
                    level_params: Vec::new(),
                    type_: pi(
                        type0.clone(),
                        pi(
                            type0.clone(),
                            pi(
                                pi(bvar(1), bvar(1), BinderInfo::Default),
                                pi(bvar(2), bvar(2), BinderInfo::Default),
                                BinderInfo::Default,
                            ),
                            BinderInfo::Implicit,
                        ),
                        BinderInfo::Implicit,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("box"),
                    level_params: Vec::new(),
                    type_: Expr::app(c("Box"), nat.clone()),
                },
                is_unsafe: false,
            }))
            .unwrap()
            .add_decl(ConstantInfo::Axiom(AxiomVal {
                base: ConstantVal {
                    name: n("map_val"),
                    level_params: Vec::new(),
                    type_: pi(
                        Expr::app(c("Box"), nat.clone()),
                        eq(
                            nat.clone(),
                            apps(
                                c("map"),
                                &[
                                    Expr::app(c("Box"), nat.clone()),
                                    nat.clone(),
                                    Expr::app(c("Box.val"), nat.clone()),
                                    bvar(0),
                                ],
                            ),
                            apps(c("Box.val"), &[nat.clone(), bvar(0)]),
                        ),
                        BinderInfo::Default,
                    ),
                },
                is_unsafe: false,
            }))
            .unwrap();
        let _ = prop;
        let table = crate::reducibility::table(&env).unwrap();
        // Partially applied reducible projection `@Box.val Nat` (1 arg < 2 params) keys as Lam.
        let rule_key = simp_type_keys(
            &env,
            &table,
            &env.find(&n("map_val")).unwrap().constant_val().type_,
            false,
            false,
        )[0]
        .clone()
        .unwrap();
        assert_eq!(
            rule_key.args,
            vec![
                SimpArgKey::App(n("Box"), vec![SimpArgKey::Const(n("Nat"))]),
                SimpArgKey::Const(n("Nat")),
                SimpArgKey::Lam,
            ]
        );
        // Saturated `@Box.val Nat box` (2 args == 2 params) stays rigid.
        assert_eq!(
            simp_rule_arg_key(
                &env,
                &table,
                &apps(c("Box.val"), &[nat.clone(), c("box")]),
                0
            ),
            SimpArgKey::App(
                n("Box.val"),
                vec![SimpArgKey::Const(n("Nat")), SimpArgKey::Const(n("box"))]
            )
        );
        // Partially applied semireducible projection `@Box.semiVal Nat` stays rigid.
        assert_eq!(
            simp_rule_arg_key(&env, &table, &Expr::app(c("Box.semiVal"), nat.clone()), 0),
            SimpArgKey::App(n("Box.semiVal"), vec![SimpArgKey::Const(n("Nat"))])
        );
        // Target `(fun b => b.0)` under `map` matches the `Box.val` rule!
        let mut ctx = Context::new(&env, Budget::DEFAULT);
        let lam_target = apps(
            c("map"),
            &[
                Expr::app(c("Box"), nat.clone()),
                nat.clone(),
                lam(
                    Expr::app(c("Box"), nat.clone()),
                    Expr::proj(n("Box"), 0, bvar(0)),
                ),
                c("box"),
            ],
        );
        let idx = ctx.simp_target_index(&lam_target).unwrap().unwrap();
        assert!(idx.admits(&rule_key));
        // Target with `@Box.val Nat` directly ALSO matches!
        let proj_target = apps(
            c("map"),
            &[
                Expr::app(c("Box"), nat.clone()),
                nat.clone(),
                Expr::app(c("Box.val"), nat.clone()),
                c("box"),
            ],
        );
        let idx_proj = ctx.simp_target_index(&proj_target).unwrap().unwrap();
        assert!(idx_proj.admits(&rule_key));
        // Target with unrelated rigid function `f` is NOT admitted.
        let other_target = apps(
            c("map"),
            &[
                Expr::app(c("Box"), nat.clone()),
                nat.clone(),
                c("f"),
                c("box"),
            ],
        );
        let idx_other = ctx.simp_target_index(&other_target).unwrap().unwrap();
        assert!(!idx_other.admits(&rule_key));
    }
}
