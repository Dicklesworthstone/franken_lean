//! `fun_induction` and `fun_cases` tactics and on-demand functional induction /
//! functional cases principle synthesis (`Lean/Elab/Tactic/Induction.lean:1019-1155`,
//! `Lean/Meta/Tactic/FunInd.lean`, `Lean/Meta/Tactic/FunIndInfo.lean`).
//!
//! Every derived induction or cases principle is an ordinary closed proof term
//! constructed from `I.brecOn`, `WellFounded.fix` / `WellFounded.Nat.fix`,
//! `dite`/`Bool.dcond`, declared matchers, `I.casesOn`, and `f.eq_def`. Nothing
//! bypasses K1 or K2: the proof term applied by `eliminate_with_eliminator_expr`
//! is verified in full when the enclosing declaration is admitted.

use super::decision::{apps, constant};
use super::eliminate::add_local;
use super::equality_target;
use super::split::FunIndMatcherPlan;
use super::*;
use crate::lctx::LocalContext;
use fln_core::expr::{BinderInfo, Expr, ExprNode};
use fln_core::level::Level;
use fln_core::name::{LeafView, Name};
use fln_env::constants::{ConstantInfo, DefinitionSafety, DefinitionVal};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::source) enum FunIndParamKind {
    Dropped,
    Param,
    Target,
}

#[derive(Clone)]
pub(in crate::source) struct SynthesizedFunInd {
    pub(in crate::source) name: Name,
    pub(in crate::source) value: Expr,
    pub(in crate::source) type_: Expr,
    pub(in crate::source) level_params: Vec<Name>,
    pub(in crate::source) level_mask: Vec<bool>,
    pub(in crate::source) params: Vec<FunIndParamKind>,
}

/// Per-declaration cache of synthesized functional induction / cases principles
/// keyed by `(fn_name, cases, unfolding)` so `<;> fun_cases ...` reuses the same
/// principle across branches without re-deriving it.
#[derive(Clone, Default)]
pub(in crate::source) struct FunIndCache(HashMap<(Name, bool, bool), SynthesizedFunInd>);

struct FunIndBodyCtx {
    old_ih: Option<FVarId>,
    new_ih: Option<FVarId>,
    motive_id: FVarId,
    motive_index: usize,
    motive_arity: usize,
    unfolding: bool,
    fn_name: Name,
    fn_levels: Vec<Level>,
    /// Length = function arity; `Some(fixed_expr)` for fixed params, `None` for motive targets.
    fixed_arg_slots: Vec<Option<Expr>>,
    /// Accumulated recursive-call IH proofs from enclosing conditions/discriminants.
    inherited_ihs: Vec<Expr>,
    to_erase: Vec<FVarId>,
    to_clear: Vec<FVarId>,
}

struct LeafCase {
    case_id: FVarId,
    case_type: Expr,
}

fn spine(expr: &Expr) -> (&Expr, Vec<Expr>) {
    let mut head = expr;
    let mut args = Vec::new();
    loop {
        match head.node() {
            ExprNode::App { f, a } => {
                args.push(a.clone());
                head = f;
            }
            ExprNode::MData { expr, .. } => head = expr,
            _ => break,
        }
    }
    args.reverse();
    (head, args)
}

fn replace_fvar(expr: &Expr, id: &FVarId, value: &Expr) -> Result<Expr, NatDefinitionElabError> {
    expr.abstract_fvar(id, 0)
        .map_err(|_| failure(SourceInferenceError::Scope))?
        .subst_loose(0, std::slice::from_ref(value))
        .map_err(|_| failure(SourceInferenceError::Scope))
}

fn mentions_fvar(expr: &Expr, target: &FVarId) -> bool {
    let mut stack = vec![expr];
    let mut seen = HashSet::new();
    while let Some(e) = stack.pop() {
        if !e.has_fvar() || !seen.insert(e.allocation_identity()) {
            continue;
        }
        match e.node() {
            ExprNode::FVar { id } if id == target => return true,
            ExprNode::App { f, a } => {
                stack.push(f);
                stack.push(a);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(type_);
                stack.push(value);
                stack.push(body);
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
            _ => {}
        }
    }
    false
}

fn collect_level_params(expr: &Expr, out: &mut HashSet<Name>) {
    let mut stack = vec![expr];
    let mut seen = HashSet::new();
    while let Some(e) = stack.pop() {
        if !seen.insert(e.allocation_identity()) {
            continue;
        }
        match e.node() {
            ExprNode::Sort { level } => collect_level_names(level, out),
            ExprNode::Const { levels, .. } => {
                for l in levels {
                    collect_level_names(l, out);
                }
            }
            ExprNode::App { f, a } => {
                stack.push(f);
                stack.push(a);
            }
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprNode::LetE {
                type_, value, body, ..
            } => {
                stack.push(type_);
                stack.push(value);
                stack.push(body);
            }
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
            _ => {}
        }
    }
}

fn collect_level_names(level: &Level, out: &mut HashSet<Name>) {
    use fln_core::level::LevelView;
    let mut stack = vec![level];
    while let Some(l) = stack.pop() {
        match l.view() {
            LevelView::Param(name) => {
                out.insert(name.clone());
            }
            LevelView::Succ(inner) => stack.push(inner),
            LevelView::Max(lhs, rhs) | LevelView::IMax(lhs, rhs) => {
                stack.push(lhs);
                stack.push(rhs);
            }
            LevelView::Zero | LevelView::MVar(_) => {}
        }
    }
}

fn app_n(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(head, Expr::app)
}

fn fun_ind_name(fn_name: &Name, cases: bool, unfolding: bool) -> Name {
    let suffix = match (cases, unfolding) {
        (true, true) => "fun_cases_unfolding",
        (true, false) => "fun_cases",
        (false, true) => "induct_unfolding",
        (false, false) => "induct",
    };
    Name::str(fn_name.clone(), suffix)
}

/// If `name` is a reserved functional induction or functional cases theorem name
/// (`f.induct`, `f.induct_unfolding`, `f.fun_cases`, `f.fun_cases_unfolding`),
/// return `(f, cases, unfolding)`.
pub(crate) fn fun_ind_target(env: &Environment, name: &Name) -> Option<(Name, bool, bool)> {
    let LeafView::Str(suffix) = name.leaf_view() else {
        return None;
    };
    let (cases, unfolding) = match suffix {
        "induct" => (false, false),
        "induct_unfolding" => (false, true),
        "fun_cases" => (true, false),
        "fun_cases_unfolding" => (true, true),
        _ => return None,
    };
    let parent = name.parent();
    if crate::source::scope::is_reserved_name(env, name) {
        return Some((parent, cases, unfolding));
    }
    // Imported `.olean` structurally/well-founded recursive definitions omit
    // FrankenLean's `_fln_structural_obligation_*` marker and `_unsafe_rec`
    // companion, so also recognize safe definitions headed by `I.brecOn` or
    // `WellFounded.{Nat.}fix`.
    if !cases
        && let Some(ConstantInfo::Defn(def)) = env.find(&parent)
        && def.safety == DefinitionSafety::Safe
    {
        let mut body = &def.value;
        while let ExprNode::Lam { body: inner, .. } = body.node() {
            body = inner;
        }
        let (head, _) = spine(body);
        if let ExprNode::Const {
            name: head_name, ..
        } = head.node()
            && (is_brec_on(env, head_name).is_some()
                || *head_name == Name::from_components(["WellFounded", "fix"])
                || *head_name == Name::from_components(["WellFounded", "Nat", "fix"]))
        {
            return Some((parent, cases, unfolding));
        }
    }
    None
}

fn is_brec_on(env: &Environment, name: &Name) -> Option<Name> {
    let LeafView::Str("brecOn") = name.leaf_view() else {
        return None;
    };
    let parent = name.parent();
    matches!(env.find(&parent), Some(ConstantInfo::Induct(_))).then_some(parent)
}

fn split_goal_last_arg(goal: &Expr) -> Option<(Expr, Expr)> {
    let mut cur = goal;
    while let ExprNode::MData { expr, .. } = cur.node() {
        cur = expr;
    }
    match cur.node() {
        ExprNode::App { f, a } => Some((f.clone(), a.clone())),
        _ => None,
    }
}

/// Strip transparent `MData` wrappers.
fn strip_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

/// Unpack right-nested `PSigma.mk` applications into their leaf expressions.
fn unpack_psigma(expr: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut cursor = expr.clone();
    loop {
        let (head, args) = spine(&cursor);
        if matches!(head.node(), ExprNode::Const { name, .. } if *name == Name::from_components(["PSigma", "mk"]))
            && args.len() == 4
        {
            out.push(args[2].clone());
            cursor = args[3].clone();
        } else {
            out.push(cursor);
            break;
        }
    }
    out
}

impl Context {
    /// Entrypoint for `Lean.Parser.Tactic.funInduction` and `Lean.Parser.Tactic.funCases`
    /// (`Lean/Elab/Tactic/Induction.lean:1090-1155`).
    pub(in crate::source) fn fun_ind_proof_goal<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        mut goal: ProofGoal,
        args: &'a [Syntax],
        cases: bool,
    ) -> Result<(), NatDefinitionElabError> {
        let malformed = || error(TacticError::MalformedScript);
        let (keyword, target_term, generalizing_node, alts_node) = match (args, cases) {
            ([kw, term, generalizing, alts], false) => (kw, term, Some(generalizing), alts),
            ([kw, term, alts], true) => (kw, term, None, alts),
            _ => return Err(malformed()),
        };
        expect_atom(
            keyword,
            if cases { "fun_cases" } else { "fun_induction" },
            "functional elimination tactic",
        )?;
        self.require_declared_tactic(if cases {
            &["Lean", "Parser", "Tactic", "funCases"]
        } else {
            &["Lean", "Parser", "Tactic", "funInduction"]
        })?;

        let generalized = match generalizing_node {
            None => &[][..],
            Some(slot) => match expect_null_args(slot, "generalized locals")? {
                [] => &[][..],
                [kw, names] => {
                    expect_atom(kw, "generalizing", "generalizing keyword")?;
                    let names = expect_null_args(names, "generalized locals")?;
                    if names.is_empty() {
                        return Err(error(TacticError::InvalidGeneralization));
                    }
                    names
                }
                _ => return Err(malformed()),
            },
        };
        let (scoped, pre_tactic, rows) =
            match expect_null_args(alts_node, "elimination alternatives")? {
                [] => (false, None, &[][..]),
                [alts] => {
                    let parts = expect_node(
                        alts,
                        &parser_kind(&["Tactic", "inductionAlts"]),
                        3,
                        "elimination alternatives",
                    )?;
                    expect_atom(&parts[0], "with", "elimination alternatives")?;
                    let pre_tactic = match expect_null_args(&parts[1], "elimination pre-tactic")? {
                        [] => None,
                        [tactic] => Some(tactic),
                        _ => return Err(malformed()),
                    };
                    (
                        true,
                        pre_tactic,
                        expect_null_args(&parts[2], "elimination alternatives")?,
                    )
                }
                _ => return Err(malformed()),
            };

        let unfolding = self.txn.options.get_bool(
            &Name::from_components(["tactic", "fun_induction", "unfolding"]),
            true,
        );

        self.txn.lctx = goal.lctx.clone();
        // Mirror `elabFunTargetCall` (`Induction.lean:1031-1047`):
        // - bare identifier `fun_induction f`: search the goal for a unique eligible call
        // - applied term `fun_induction f x y ...`: elaborate with open `_` holes allowed
        let (fun_call, fun_ind) = if matches!(target_term, Syntax::Ident { .. }) {
            let (Some(fn_name), _) = self.resolve_unambiguous_identifier_name(target_term)? else {
                return Err(error(TacticError::UnsupportedEliminator));
            };
            let fun_ind = self.get_or_derive_fun_ind(&fn_name, cases, unfolding)?;
            let candidates = self.collect_fun_ind_calls(&goal, &fn_name, &fun_ind)?;
            if candidates.len() != 1 {
                return Err(error(TacticError::UnsupportedEliminator));
            }
            (candidates.into_iter().next().unwrap(), fun_ind)
        } else {
            let typed = self.term(target_term, None)?;
            self.resolve_instances(false)?;
            self.flush(false)?;
            let call = self.instantiate(&typed.value)?;
            let (head, _) = spine(&call);
            let ExprNode::Const { name: fn_name, .. } = head.node() else {
                return Err(error(TacticError::UnsupportedEliminator));
            };
            let fun_ind = self.get_or_derive_fun_ind(fn_name, cases, unfolding)?;
            (call, fun_ind)
        };

        let (head, fun_args) = spine(&fun_call);
        let ExprNode::Const {
            levels: fn_levels, ..
        } = head.node()
        else {
            return Err(error(TacticError::UnsupportedEliminator));
        };
        if fun_args.len() != fun_ind.params.len() || fn_levels.len() != fun_ind.level_mask.len() {
            return Err(error(TacticError::UnsupportedEliminator));
        }

        let elim_levels: Vec<Level> = fn_levels
            .iter()
            .zip(&fun_ind.level_mask)
            .filter(|(_, keep)| **keep)
            .map(|(lvl, _)| lvl.clone())
            .collect();
        let mut elim_params = Vec::new();
        let mut raw_targets = Vec::new();
        for (arg, &kind) in fun_args.into_iter().zip(&fun_ind.params) {
            match kind {
                FunIndParamKind::Dropped => {}
                FunIndParamKind::Param => elim_params.push(arg),
                FunIndParamKind::Target => raw_targets.push(arg),
            }
        }

        // Generalize non-FVar, let-bound, or repeated targets (`generalizeTargets`,
        // `Induction.lean:934-950`).
        let mut seen_target_ids = HashSet::new();
        let mut target_ids = Vec::with_capacity(raw_targets.len());
        for target_expr in raw_targets {
            self.tick()?;
            self.txn.lctx = goal.lctx.clone();
            let target_expr = self.instantiate(&target_expr)?;
            let keep_direct = if let ExprNode::FVar { id } = target_expr.node() {
                goal.lctx
                    .find(id)
                    .is_some_and(|local| local.value.is_none())
                    && seen_target_ids.insert(id.clone())
            } else {
                false
            };
            if keep_direct {
                let ExprNode::FVar { id } = target_expr.node() else {
                    unreachable!();
                };
                target_ids.push(id.clone());
            } else {
                let target_type = self
                    .known_type(&target_expr)?
                    .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
                let fresh = self.fresh_name()?;
                let (next_goal, new_id) = self.generalized_proof_goal(
                    proof,
                    goal,
                    fresh,
                    None,
                    Typed {
                        value: target_expr,
                        type_: target_type,
                    },
                )?;
                goal = next_goal;
                seen_target_ids.insert(new_id.clone());
                target_ids.push(new_id);
            }
        }

        self.txn.lctx = goal.lctx.clone();
        let mut target_locals = Vec::with_capacity(target_ids.len());
        for id in &target_ids {
            let local = goal
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| error(TacticError::EliminationLocal))?;
            target_locals.push(local);
        }

        // Build `elimExpr = mkAppN (funIndName.{elim_levels}) elim_params` and extract
        // `ElimInfo` from its remaining telescope (`getElimExprInfo`, `Induction.lean:1081-1082`).
        let mut elim_value =
            self.instantiate_params(&fun_ind.value, &fun_ind.level_params, &elim_levels)?;
        let mut elim_type =
            self.instantiate_params(&fun_ind.type_, &fun_ind.level_params, &elim_levels)?;
        for param in &elim_params {
            self.tick()?;
            let step = if matches!(elim_type.node(), ExprNode::ForallE { .. }) {
                elim_type
            } else {
                self.whnf(&elim_type)?
            };
            let ExprNode::ForallE {
                binder_type, body, ..
            } = step.node()
            else {
                return Err(error(TacticError::UnsupportedEliminator));
            };
            let param_inst = self.instantiate(param)?;
            if let Some(param_ty) = self.known_type(&param_inst)?
                && !self.proof_types_match(binder_type, &param_ty)?
            {
                return Err(error(TacticError::UnsupportedEliminator));
            }
            elim_value = Expr::app(elim_value, param_inst.clone());
            elim_type = self.substitute(body, &param_inst)?;
        }
        self.resolve_instances(false)?;
        self.flush(false)?;
        let elim_type = self.instantiate(&elim_type)?;
        let elim_value = self.instantiate(&elim_value)?;
        let elim_info = crate::custom_eliminators::extract_elim_info_from_type(
            &self.txn.env,
            &fun_ind.name,
            &elim_type,
        )
        .map_err(super::scope::eliminators::custom_error)?;
        if target_locals.len() != elim_info.targets_pos.len() {
            return Err(error(TacticError::UnsupportedEliminator));
        }

        self.eliminate_with_eliminator_expr(
            proof,
            goal,
            Typed {
                value: elim_value,
                type_: elim_type,
            },
            &elim_info,
            &target_locals,
            true,
            generalized,
            scoped,
            pre_tactic,
            rows,
            !cases,
        )?;
        Ok(())
    }

    fn collect_fun_ind_calls(
        &mut self,
        goal: &ProofGoal,
        fn_name: &Name,
        fun_ind: &SynthesizedFunInd,
    ) -> Result<Vec<Expr>, NatDefinitionElabError> {
        let mut roots = vec![self.instantiate(&goal.target)?];
        for local in goal.lctx.decls() {
            if !self.is_matrix_hypothesis(local) {
                roots.push(self.instantiate(&local.type_)?);
            }
        }
        let mut found: Vec<Expr> = Vec::new();
        let mut stack = roots;
        let mut seen = HashSet::new();
        while let Some(expr) = stack.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            let (head, args) = spine(&expr);
            if matches!(head.node(), ExprNode::Const { name, .. } if name == fn_name)
                && args.len() == fun_ind.params.len()
            {
                let mut seen_targets = HashSet::new();
                let eligible = args
                    .iter()
                    .zip(&fun_ind.params)
                    .all(|(arg, &kind)| match kind {
                        FunIndParamKind::Target => {
                            !arg.has_loose_bvars()
                                && matches!(arg.node(), ExprNode::FVar { id }
                                    if goal.lctx.find(id).is_some_and(|d| d.value.is_none())
                                        && seen_targets.insert(id.clone()))
                        }
                        _ => !arg.has_loose_bvars(),
                    });
                if eligible && !found.contains(&expr) {
                    found.push(expr.clone());
                }
            }
            match expr.node() {
                ExprNode::App { f, a } => {
                    stack.push(a.clone());
                    stack.push(f.clone());
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    stack.push(body.clone());
                    stack.push(binder_type.clone());
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    stack.push(body.clone());
                    stack.push(value.clone());
                    stack.push(type_.clone());
                }
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    stack.push(expr.clone());
                }
                _ => {}
            }
        }
        Ok(found)
    }

    /// Realize a reserved `f.induct` / `f.induct_unfolding` / `f.fun_cases` /
    /// `f.fun_cases_unfolding` theorem on demand and expose it as a checked
    /// auxiliary theorem in `self.txn.env` (`Lean/Meta/Tactic/FunInd.lean`).
    pub(in crate::source) fn realize_fun_ind_theorem(
        &mut self,
        name: &Name,
    ) -> Result<bool, NatDefinitionElabError> {
        if self.txn.env.contains(name) {
            return Ok(true);
        }
        let Some((parent, cases, unfolding)) = fun_ind_target(&self.txn.env, name) else {
            return Ok(false);
        };
        let synth = self.get_or_derive_fun_ind(&parent, cases, unfolding)?;
        if !self.txn.env.contains(&synth.name) {
            let thm_name = synth.name.clone();
            self.expose_auxiliary_declaration(Declaration::Thm(fln_env::constants::TheoremVal {
                base: fln_env::constants::ConstantVal {
                    name: thm_name.clone(),
                    level_params: synth.level_params,
                    type_: synth.type_,
                },
                value: synth.value,
                all: vec![thm_name],
            }))?;
        }
        Ok(self.txn.env.contains(name))
    }

    fn get_or_derive_fun_ind(
        &mut self,
        fn_name: &Name,
        cases: bool,
        unfolding: bool,
    ) -> Result<SynthesizedFunInd, NatDefinitionElabError> {
        let key = (fn_name.clone(), cases, unfolding);
        if let Some(cached) = self.fun_ind_cache.0.get(&key) {
            return Ok(cached.clone());
        }
        let Some(ConstantInfo::Defn(fn_def)) = self.txn.env.find(fn_name).cloned() else {
            return Err(error(TacticError::UnsupportedEliminator));
        };
        if fn_def.safety != DefinitionSafety::Safe {
            return Err(error(TacticError::UnsupportedEliminator));
        }

        // Fast path: if the principle is already admitted in `env` (e.g. from imported
        // `.olean`s), reuse it directly when we can recover its `FunIndInfo`.
        let principle_name = fun_ind_name(fn_name, cases, unfolding);
        if let Some(existing) =
            self.try_load_existing_fun_ind(&fn_def, &principle_name, unfolding)?
        {
            self.fun_ind_cache.0.insert(key, existing.clone());
            return Ok(existing);
        }

        // Ensure `f.eq_def` is realized and exposed into `self.txn.env` (and the module's
        // auxiliary declarations) before synthesis so unfolding proof terms referencing
        // `f.eq_def` remain admitted in the enclosing environment.
        let eq_def_name = Name::str(fn_name.clone(), "eq_def");
        if (cases || unfolding) && !self.txn.env.contains(&eq_def_name) {
            let decls = crate::source::equation_theorems::realize(
                &self.txn.env,
                &crate::source::equation_theorems::Request::Name(eq_def_name),
                self.kernel,
            )?;
            for decl in decls {
                let already = match &decl {
                    Declaration::Axiom(v) => self.txn.env.contains(&v.base.name),
                    Declaration::Defn(v) => self.txn.env.contains(&v.base.name),
                    Declaration::Thm(v) => self.txn.env.contains(&v.base.name),
                    Declaration::Opaque(v) => self.txn.env.contains(&v.base.name),
                    _ => false,
                };
                if !already {
                    self.expose_auxiliary_declaration(decl)?;
                }
            }
        }

        // Synthesize the principle in an isolated `Context` against `self.txn.env`.
        let mut synth = Context::new(&self.txn.env, self.kernel);
        synth.txn.budget = self.txn.budget.clone();
        synth.level_params = fn_def.base.level_params.clone();
        let derived = if cases {
            synth.derive_fun_cases(&fn_def, unfolding)
        } else {
            synth.derive_fun_induct(&fn_def, unfolding)
        };
        self.txn.budget.heartbeats_consumed = synth.txn.budget.heartbeats_consumed;
        let result = derived?;
        self.fun_ind_cache.0.insert(key, result.clone());
        Ok(result)
    }

    /// Recover `FunIndInfo` directly from an already-admitted unfolding principle
    /// (e.g. imported from Lean's `.olean` library): its conclusion has the exact
    /// form `motive targets... (f args...)`.
    fn try_load_existing_fun_ind(
        &self,
        fn_def: &DefinitionVal,
        principle_name: &Name,
        unfolding: bool,
    ) -> Result<Option<SynthesizedFunInd>, NatDefinitionElabError> {
        let Some(info) = self.txn.env.find(principle_name) else {
            return Ok(None);
        };
        if !unfolding {
            return Ok(None);
        }
        let val = info.constant_val();
        let mut cursor = val.type_.clone();
        let mut num_binders = 0usize;
        while let ExprNode::ForallE { body, .. } = cursor.node() {
            num_binders += 1;
            cursor = body.clone();
        }
        let (motive_head, motive_args) = spine(&cursor);
        let ExprNode::BVar { idx: motive_bvar } = motive_head.node() else {
            return Ok(None);
        };
        let motive_pos = num_binders
            .checked_sub(1 + *motive_bvar as usize)
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let Some(fn_call) = motive_args.last() else {
            return Ok(None);
        };
        let (fn_head, fn_args) = spine(fn_call);
        let ExprNode::Const {
            name: called_name,
            levels: called_levels,
        } = fn_head.node()
        else {
            return Ok(None);
        };
        if called_name != &fn_def.base.name || called_levels.len() != fn_def.base.level_params.len()
        {
            return Ok(None);
        }
        let target_positions: HashSet<usize> = motive_args[..motive_args.len() - 1]
            .iter()
            .filter_map(|arg| match arg.node() {
                ExprNode::BVar { idx } => num_binders.checked_sub(1 + *idx as usize),
                _ => None,
            })
            .collect();
        let mut params = Vec::with_capacity(fn_args.len());
        let mut used_param_positions = HashSet::new();
        for arg in &fn_args {
            match arg.node() {
                ExprNode::BVar { idx } => {
                    let Some(pos) = num_binders.checked_sub(1 + *idx as usize) else {
                        return Ok(None);
                    };
                    if target_positions.contains(&pos) {
                        params.push(FunIndParamKind::Target);
                    } else if pos < motive_pos && used_param_positions.insert(pos) {
                        params.push(FunIndParamKind::Param);
                    } else {
                        return Ok(None);
                    }
                }
                _ => return Ok(None),
            }
        }
        if used_param_positions.len() != motive_pos {
            return Ok(None);
        }
        let level_mask: Vec<bool> = fn_def
            .base
            .level_params
            .iter()
            .map(|p| val.level_params.contains(p))
            .collect();
        let const_levels: Vec<Level> = val.level_params.iter().cloned().map(Level::param).collect();
        Ok(Some(SynthesizedFunInd {
            name: principle_name.clone(),
            value: Expr::const_(principle_name.clone(), const_levels),
            type_: val.type_.clone(),
            level_params: val.level_params.clone(),
            level_mask,
            params,
        }))
    }

    /// Obtain `(eq_def_proof_for_xs, rhs_in_lctx)` for `fn_def` applied to `xs`.
    fn fun_ind_unfold_equation(
        &mut self,
        fn_def: &DefinitionVal,
        xs: &[LocalDecl],
    ) -> Result<(Expr, Expr), NatDefinitionElabError> {
        let eq_def_name = Name::str(fn_def.base.name.clone(), "eq_def");
        let fn_levels: Vec<Level> = fn_def
            .base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        if let Some(info) = self.txn.env.find(&eq_def_name).cloned() {
            let mut eq_type = self.instantiate_params(
                &info.constant_val().type_,
                &info.constant_val().level_params,
                &fn_levels,
            )?;
            let mut eq_proof = Expr::const_(eq_def_name, fn_levels);
            for local in xs {
                let step = if matches!(eq_type.node(), ExprNode::ForallE { .. }) {
                    eq_type
                } else {
                    self.whnf(&eq_type)?
                };
                let ExprNode::ForallE { body, .. } = step.node() else {
                    return Err(error(TacticError::UnsupportedEliminator));
                };
                let arg = Expr::fvar(local.id.clone());
                eq_proof = Expr::app(eq_proof, arg.clone());
                eq_type = self.substitute(body, &arg)?;
            }
            let Some((_, _, _, rhs)) = equality_target(&eq_type) else {
                return Err(error(TacticError::UnsupportedEliminator));
            };
            return Ok((eq_proof, rhs));
        }
        // Fallback: if `<f>._sunfold` exists and equals `f` definitionally, or `f` is
        // non-recursive, open `f.value` directly with `Eq.refl`.
        let sunfold_name = Name::str(fn_def.base.name.clone(), "_sunfold");
        let source_val = self
            .txn
            .env
            .find(&sunfold_name)
            .and_then(|info| match info {
                ConstantInfo::Defn(d) => Some(d.value.clone()),
                _ => None,
            })
            .unwrap_or_else(|| fn_def.value.clone());
        let mut rhs = source_val;
        for local in xs {
            if let ExprNode::Lam { body, .. } = rhs.node() {
                rhs = self.substitute(body, &Expr::fvar(local.id.clone()))?;
            } else {
                rhs = Expr::app(rhs, Expr::fvar(local.id.clone()));
            }
        }
        let lhs = app_n(
            Expr::const_(fn_def.base.name.clone(), fn_levels),
            xs.iter().map(|l| Expr::fvar(l.id.clone())),
        );
        let ty = self
            .known_type(&lhs)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let sort = self
            .known_type(&ty)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let sort = self.whnf(&sort)?;
        let ExprNode::Sort { level } = sort.node() else {
            return Err(error(TacticError::UnsupportedEliminator));
        };
        let eq_proof = apps(constant("Eq.refl", vec![level.clone()]), [ty, lhs]);
        Ok((eq_proof, rhs))
    }

    /// Compute `refinedArguments` (`FunInd.lean:1341-1379`): mark every parameter in `xs`
    /// that appears as a scrutinee of a tail `match` / `casesOn`, closed under reverse
    /// type dependencies.
    fn fun_ind_refined_arguments(
        &self,
        xs: &[LocalDecl],
        rhs: &Expr,
    ) -> Result<Vec<bool>, NatDefinitionElabError> {
        let mut mask = vec![false; xs.len()];
        let mut stack: Vec<Expr> = vec![rhs.clone()];
        while let Some(e) = stack.pop() {
            let e = strip_mdata(&e);
            match e.node() {
                ExprNode::Lam { body, .. } | ExprNode::LetE { body, .. } => {
                    stack.push(body.clone())
                }
                _ => {
                    let (head, args) = spine(e);
                    if let ExprNode::Const { name, .. } = head.node() {
                        if let Some(row) =
                            crate::source::matcher::journal::find(&self.txn.env, name)?
                            && args.len() >= row.arity()
                        {
                            for scrut in
                                &args[row.num_params + 1..row.num_params + 1 + row.num_discrs]
                            {
                                if let ExprNode::FVar { id } = strip_mdata(scrut).node()
                                    && let Some(i) = xs.iter().position(|x| &x.id == id)
                                {
                                    mask[i] = true;
                                }
                            }
                            for alt in &args[row.num_params + 1 + row.num_discrs..row.arity()] {
                                stack.push(alt.clone());
                            }
                            continue;
                        }
                        if (*name == Name::from_components(["ite"])
                            || *name == Name::from_components(["dite"]))
                            && args.len() >= 5
                        {
                            stack.push(args[3].clone());
                            stack.push(args[4].clone());
                            continue;
                        }
                        if *name == Name::from_components(["cond"]) && args.len() >= 4 {
                            stack.push(args[2].clone());
                            stack.push(args[3].clone());
                            continue;
                        }
                        if let Some((major_pos, minor_range)) =
                            self.rec_or_cases_on_positions(name, args.len())
                        {
                            if let ExprNode::FVar { id } = strip_mdata(&args[major_pos]).node()
                                && let Some(i) = xs.iter().position(|x| &x.id == id)
                            {
                                mask[i] = true;
                            }
                            for alt in &args[minor_range] {
                                stack.push(alt.clone());
                            }
                        }
                    }
                }
            }
        }
        // Close under reverse type dependencies (`getParamRevDeps`).
        loop {
            let mut grew = false;
            for j in 0..xs.len() {
                if mask[j] {
                    continue;
                }
                if (0..j).any(|i| mask[i] && mentions_fvar(&xs[j].type_, &xs[i].id)) {
                    mask[j] = true;
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        Ok(mask)
    }

    fn rec_or_cases_on_positions(
        &self,
        name: &Name,
        arity: usize,
    ) -> Option<(usize, std::ops::Range<usize>)> {
        let leaf = match name.leaf_view() {
            LeafView::Str(s) => s,
            _ => return None,
        };
        let ind_name = name.parent();
        let rec_name = Name::str(ind_name, "rec");
        let Some(ConstantInfo::Rec(rec)) = self.txn.env.find(&rec_name) else {
            return None;
        };
        if rec.num_motives != 1 {
            return None;
        }
        let np = rec.num_params as usize;
        let nm = rec.num_motives as usize;
        let ni = rec.num_indices as usize;
        let nr = rec.num_minors as usize;
        let base = np + nm + ni + 1 + nr;
        if arity < base {
            return None;
        }
        match leaf {
            "rec" => Some((np + nm + nr + ni, (np + nm)..(np + nm + nr))),
            "casesOn" | "recOn" => Some((np + nm + ni, (np + nm + ni + 1)..base)),
            _ => None,
        }
    }

    /// Derive `f.fun_cases` or `f.fun_cases_unfolding` (`FunInd.lean:1392-1474`).
    fn derive_fun_cases(
        &mut self,
        fn_def: &DefinitionVal,
        unfolding: bool,
    ) -> Result<SynthesizedFunInd, NatDefinitionElabError> {
        let fn_levels: Vec<Level> = fn_def
            .base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        // Open parameters matching the arity of `f.eq_def` (or `f.value`).
        let mut xs = Vec::new();
        let mut ty_cursor = fn_def.base.type_.clone();
        let mut val_cursor = fn_def.value.clone();
        while let ExprNode::Lam { body: vbody, .. } = val_cursor.node() {
            let step = if matches!(ty_cursor.node(), ExprNode::ForallE { .. }) {
                ty_cursor.clone()
            } else {
                self.whnf(&ty_cursor)?
            };
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body: tbody,
                binder_info,
            } = step.node()
            else {
                break;
            };
            let id = FVarId(self.fresh_name()?);
            let name = if binder_name.is_anonymous() {
                Name::from_components(["x"])
            } else {
                binder_name.clone()
            };
            self.txn
                .lctx
                .add_param(id.clone(), name, binder_type.clone(), *binder_info);
            let decl = self.txn.lctx.find(&id).expect("inserted param").clone();
            xs.push(decl);
            let fvar = Expr::fvar(id);
            ty_cursor = self.substitute(tbody, &fvar)?;
            val_cursor = self.substitute(vbody, &fvar)?;
        }
        let return_type = ty_cursor;
        let (eq_proof, rhs) = self.fun_ind_unfold_equation(fn_def, &xs)?;
        let target_mask = self.fun_ind_refined_arguments(&xs, &rhs)?;

        let mut params = Vec::new();
        let mut targets = Vec::new();
        for (decl, &is_target) in xs.iter().zip(&target_mask) {
            if is_target {
                targets.push(decl.clone());
            } else {
                params.push(decl.clone());
            }
        }

        // Build `motiveType` in `params`-only context.
        let mut motive_type = Expr::sort(Level::zero());
        if unfolding {
            motive_type = Expr::forall_e(
                Name::from_components(["r"]),
                return_type,
                motive_type,
                BinderInfo::Default,
            );
        }
        for t in targets.iter().rev() {
            motive_type = Expr::forall_e(
                t.user_name.clone(),
                t.type_.clone(),
                motive_type
                    .abstract_fvar(&t.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
        }

        // Rebuild `lctx` as `[params..., motive, fresh_targets...]` so `motive.index` cleanly
        // separates fixed params from target/branch locals (`FunInd.lean:1419-1423`).
        let mut base_lctx = LocalContext::new();
        for p in &params {
            add_local(&mut base_lctx, p);
        }
        let motive_id = FVarId(self.fresh_name()?);
        base_lctx.add_param(
            motive_id.clone(),
            Name::from_components(["motive"]),
            motive_type.clone(),
            BinderInfo::Default,
        );
        let motive_index = base_lctx.len() - 1;

        let mut fresh_targets = Vec::with_capacity(targets.len());
        let mut target_remap: Vec<(FVarId, Expr)> = Vec::new();
        for t in &targets {
            let fid = FVarId(self.fresh_name()?);
            let mut t_ty = t.type_.clone();
            for (old_id, new_expr) in &target_remap {
                t_ty = replace_fvar(&t_ty, old_id, new_expr)?;
            }
            base_lctx.add_param(fid.clone(), t.user_name.clone(), t_ty, BinderInfo::Default);
            let decl = base_lctx.find(&fid).expect("fresh target").clone();
            target_remap.push((t.id.clone(), Expr::fvar(fid)));
            fresh_targets.push(decl);
        }
        self.txn.lctx = base_lctx;

        let mut rhs_inst = rhs;
        let mut eq_proof_inst = eq_proof;
        for (old_id, new_expr) in &target_remap {
            rhs_inst = replace_fvar(&rhs_inst, old_id, new_expr)?;
            eq_proof_inst = replace_fvar(&eq_proof_inst, old_id, new_expr)?;
        }

        let mut all_args = Vec::with_capacity(xs.len());
        let mut p_idx = 0usize;
        let mut t_idx = 0usize;
        for &is_t in &target_mask {
            if is_t {
                all_args.push(Expr::fvar(fresh_targets[t_idx].id.clone()));
                t_idx += 1;
            } else {
                all_args.push(Expr::fvar(params[p_idx].id.clone()));
                p_idx += 1;
            }
        }
        let fn_call = app_n(
            Expr::const_(fn_def.base.name.clone(), fn_levels.clone()),
            all_args,
        );
        let motive_prefix = app_n(
            Expr::fvar(motive_id.clone()),
            fresh_targets.iter().map(|t| Expr::fvar(t.id.clone())),
        );
        let initial_goal = if unfolding {
            Expr::app(motive_prefix.clone(), fn_call)
        } else {
            motive_prefix.clone()
        };

        let mut bctx = FunIndBodyCtx {
            old_ih: None,
            new_ih: None,
            motive_id: motive_id.clone(),
            motive_index,
            motive_arity: fresh_targets.len() + usize::from(unfolding),
            unfolding,
            fn_name: fn_def.base.name.clone(),
            fn_levels: fn_levels.clone(),
            fixed_arg_slots: target_mask
                .iter()
                .enumerate()
                .map(|(i, &is_t)| (!is_t).then(|| Expr::fvar(xs[i].id.clone())))
                .collect(),
            inherited_ihs: Vec::new(),
            to_erase: Vec::new(),
            to_clear: Vec::new(),
        };
        let mut leaves = Vec::new();
        let body_proof = if unfolding {
            let rewritten_goal = Expr::app(motive_prefix.clone(), rhs_inst.clone());
            let inner =
                self.build_fun_ind_body(&mut bctx, &mut leaves, rewritten_goal, rhs_inst)?;
            self.wrap_motive_last_arg_eq(&motive_prefix, &eq_proof_inst, inner)?
        } else {
            self.build_fun_ind_body(&mut bctx, &mut leaves, initial_goal, rhs_inst)?
        };

        let mut term = self.close_lambda_decls(&fresh_targets, body_proof)?;
        term = self.abstract_fun_ind_leaves(motive_index, &leaves, term)?;
        let motive_decl = self.txn.lctx.find(&motive_id).expect("motive").clone();
        term = self.close_lambda_decls(&[motive_decl], term)?;

        // Mask unused fixed params (`mkLambdaFVarsMasked`, `FunInd.lean:1440`).
        let (params_mask, term) = self.close_masked_lambda_decls(&params, term)?;
        let term = self.instantiate(&term)?;

        let mut param_kinds = Vec::with_capacity(xs.len());
        let mut j = 0usize;
        for &is_t in &target_mask {
            if is_t {
                param_kinds.push(FunIndParamKind::Target);
            } else {
                param_kinds.push(if params_mask[j] {
                    FunIndParamKind::Param
                } else {
                    FunIndParamKind::Dropped
                });
                j += 1;
            }
        }
        self.finalize_synthesized_fun_ind(
            fun_ind_name(&fn_def.base.name, true, unfolding),
            fn_def,
            term,
            param_kinds,
        )
    }

    /// Derive `f.induct` or `f.induct_unfolding` for structurally recursive (`.brecOn`)
    /// or well-founded recursive (`WellFounded.fix` / `WellFounded.Nat.fix`) definitions.
    fn derive_fun_induct(
        &mut self,
        fn_def: &DefinitionVal,
        unfolding: bool,
    ) -> Result<SynthesizedFunInd, NatDefinitionElabError> {
        if let Some(res) = self.try_derive_induct_structural(fn_def, unfolding)? {
            return Ok(res);
        }
        if let Some(res) = self.try_derive_induct_wf(fn_def, unfolding)? {
            return Ok(res);
        }
        Err(error(TacticError::UnsupportedEliminator))
    }

    /// Structural recursion functional induction (`FunInd.lean:1101-1331`) over `I.brecOn`.
    fn try_derive_induct_structural(
        &mut self,
        fn_def: &DefinitionVal,
        unfolding: bool,
    ) -> Result<Option<SynthesizedFunInd>, NatDefinitionElabError> {
        let fn_levels: Vec<Level> = fn_def
            .base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        let mut xs = Vec::new();
        let mut ty_cursor = fn_def.base.type_.clone();
        let mut val_cursor = fn_def.value.clone();
        while let ExprNode::Lam { body: vbody, .. } = val_cursor.node() {
            let step = if matches!(ty_cursor.node(), ExprNode::ForallE { .. }) {
                ty_cursor.clone()
            } else {
                self.whnf(&ty_cursor)?
            };
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body: tbody,
                binder_info,
            } = step.node()
            else {
                break;
            };
            let id = FVarId(self.fresh_name()?);
            let name = if binder_name.is_anonymous() {
                Name::from_components(["x"])
            } else {
                binder_name.clone()
            };
            self.txn
                .lctx
                .add_param(id.clone(), name, binder_type.clone(), *binder_info);
            let decl = self.txn.lctx.find(&id).expect("param").clone();
            xs.push(decl);
            let fvar = Expr::fvar(id);
            ty_cursor = self.substitute(tbody, &fvar)?;
            val_cursor = self.substitute(vbody, &fvar)?;
        }
        let return_type = ty_cursor;

        // Strip FrankenLean's `_fln_structural_obligation_*` let wrapper if present.
        while let ExprNode::LetE {
            decl_name,
            value,
            body,
            ..
        } = val_cursor.node()
        {
            if crate::source::recursion::structural_obligation_parameters(decl_name).is_some() {
                val_cursor = self.substitute(body, value)?;
            } else {
                break;
            }
        }
        let (head, brec_args) = spine(&val_cursor);
        let ExprNode::Const {
            name: brec_name,
            levels: brec_levels,
        } = head.node()
        else {
            return Ok(None);
        };
        let Some(ind_name) = is_brec_on(&self.txn.env, brec_name) else {
            return Ok(None);
        };
        let rec_name = Name::str(ind_name.clone(), "rec");
        let Some(ConstantInfo::Rec(rec_info)) = self.txn.env.find(&rec_name).cloned() else {
            return Ok(None);
        };
        if rec_info.num_motives != 1 || brec_levels.is_empty() {
            return Ok(None);
        }
        let np = rec_info.num_params as usize;
        let ni = rec_info.num_indices as usize;
        let min_arity = np + 1 + ni + 1 + 1;
        if brec_args.len() < min_arity {
            return Ok(None);
        }
        let ind_params = brec_args[..np].to_vec();
        let old_brec_motive = brec_args[np].clone();
        let brec_targets = brec_args[(np + 1)..(np + 1 + ni + 1)].to_vec();
        let brec_minor = brec_args[np + 1 + ni + 1].clone();
        let brec_extras = brec_args[(np + 1 + ni + 2)..].to_vec();

        // All brec targets and extras must be distinct FVars from `xs`.
        let mut varying_set = HashSet::new();
        for arg in brec_targets.iter().chain(&brec_extras) {
            let ExprNode::FVar { id } = strip_mdata(arg).node() else {
                return Ok(None);
            };
            if !xs.iter().any(|x| &x.id == id) || !varying_set.insert(id.clone()) {
                return Ok(None);
            }
        }
        let fixed_params: Vec<LocalDecl> = xs
            .iter()
            .filter(|x| !varying_set.contains(&x.id))
            .cloned()
            .collect();
        let varying_params: Vec<LocalDecl> = xs
            .iter()
            .filter(|x| varying_set.contains(&x.id))
            .cloned()
            .collect();
        // Fixed params must not depend on varying params.
        for fp in &fixed_params {
            if varying_params
                .iter()
                .any(|vp| mentions_fvar(&fp.type_, &vp.id))
            {
                return Ok(None);
            }
        }
        // Build `motiveType` in `fixed_params` context.
        let mut motive_type = Expr::sort(Level::zero());
        if unfolding {
            motive_type = Expr::forall_e(
                Name::from_components(["r"]),
                return_type,
                motive_type,
                BinderInfo::Default,
            );
        }
        for vp in varying_params.iter().rev() {
            motive_type = Expr::forall_e(
                vp.user_name.clone(),
                vp.type_.clone(),
                motive_type
                    .abstract_fvar(&vp.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
        }

        // Capture `f.eq_def` (in full `xs` context) before rebuilding `lctx`.
        let eq_def_template = if unfolding {
            Some(self.fun_ind_unfold_equation(fn_def, &xs)?)
        } else {
            None
        };

        // Rebuild `lctx` as `[fixed_params..., motive]` (`FunInd.lean:1185-1205`).
        let mut base_lctx = LocalContext::new();
        for fp in &fixed_params {
            add_local(&mut base_lctx, fp);
        }
        let motive_id = FVarId(self.fresh_name()?);
        base_lctx.add_param(
            motive_id.clone(),
            Name::from_components(["motive"]),
            motive_type.clone(),
            BinderInfo::Default,
        );
        let motive_index = base_lctx.len() - 1;
        self.txn.lctx = base_lctx;

        // Order of varying locals in `brecOn`: `brec_targets` (indices + major) then `brec_extras`.
        let brec_target_decls: Vec<LocalDecl> = brec_targets
            .iter()
            .map(|e| {
                let ExprNode::FVar { id } = strip_mdata(e).node() else {
                    unreachable!();
                };
                xs.iter().find(|x| &x.id == id).unwrap().clone()
            })
            .collect();
        let brec_extra_decls: Vec<LocalDecl> = brec_extras
            .iter()
            .map(|e| {
                let ExprNode::FVar { id } = strip_mdata(e).node() else {
                    unreachable!();
                };
                xs.iter().find(|x| &x.id == id).unwrap().clone()
            })
            .collect();

        // Build `new_brec_motive : (indices..., major) → Prop :=
        //   fun indices major => ∀ extras, motive varying... [f xs...]`
        let fn_call_xs = app_n(
            Expr::const_(fn_def.base.name.clone(), fn_levels.clone()),
            xs.iter().map(|x| Expr::fvar(x.id.clone())),
        );
        let mut motive_body = app_n(
            Expr::fvar(motive_id.clone()),
            varying_params.iter().map(|vp| Expr::fvar(vp.id.clone())),
        );
        if unfolding {
            motive_body = Expr::app(motive_body, fn_call_xs);
        }
        for extra in brec_extra_decls.iter().rev() {
            motive_body = Expr::forall_e(
                extra.user_name.clone(),
                extra.type_.clone(),
                motive_body
                    .abstract_fvar(&extra.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
        }
        let mut new_brec_motive = motive_body;
        for bt in brec_target_decls.iter().rev() {
            new_brec_motive = Expr::lam(
                bt.user_name.clone(),
                bt.type_.clone(),
                new_brec_motive
                    .abstract_fvar(&bt.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
        }

        // Build `Prop`-level `I.brecOn.{0, ind_levels...}` applied to `ind_params`, `new_brec_motive`,
        // and inspect its minor type!
        let mut new_brec_levels = brec_levels.clone();
        new_brec_levels[0] = Level::zero();
        let brec_head_prop = Expr::const_(brec_name.clone(), new_brec_levels);

        // Fresh target/extra locals inside the `brecOn` minor:
        let minor_checkpoint = self.txn.lctx.len();
        let mut minor_remap: Vec<(FVarId, Expr)> = Vec::new();
        let mut minor_targets = Vec::with_capacity(brec_target_decls.len());
        for bt in &brec_target_decls {
            let fid = FVarId(self.fresh_name()?);
            let mut ty = bt.type_.clone();
            for (old_id, new_e) in &minor_remap {
                ty = replace_fvar(&ty, old_id, new_e)?;
            }
            self.txn
                .lctx
                .add_param(fid.clone(), bt.user_name.clone(), ty, BinderInfo::Default);
            minor_targets.push(self.txn.lctx.find(&fid).unwrap().clone());
            minor_remap.push((bt.id.clone(), Expr::fvar(fid)));
        }

        // Infer `new_ih_type` (`I.below.{0, ...} ind_params new_brec_motive minor_targets...`)
        // and `old_ih_type` directly from `brecOn`'s type!
        let mut probe_app = app_n(brec_head_prop.clone(), ind_params.clone());
        probe_app = Expr::app(probe_app, new_brec_motive.clone());
        for mt in &minor_targets {
            probe_app = Expr::app(probe_app, Expr::fvar(mt.id.clone()));
        }
        let probe_ty = self
            .known_type(&probe_app)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let probe_ty = self.whnf(&probe_ty)?;
        let ExprNode::ForallE {
            binder_type: minor_expected_ty,
            ..
        } = probe_ty.node()
        else {
            return Ok(None);
        };
        let mut minor_ty_cursor = minor_expected_ty.clone();
        for mt in &minor_targets {
            let step = if matches!(minor_ty_cursor.node(), ExprNode::ForallE { .. }) {
                minor_ty_cursor
            } else {
                self.whnf(&minor_ty_cursor)?
            };
            let ExprNode::ForallE { body, .. } = step.node() else {
                return Ok(None);
            };
            minor_ty_cursor = self.substitute(body, &Expr::fvar(mt.id.clone()))?;
        }
        let step = if matches!(minor_ty_cursor.node(), ExprNode::ForallE { .. }) {
            minor_ty_cursor
        } else {
            self.whnf(&minor_ty_cursor)?
        };
        let ExprNode::ForallE {
            binder_type: new_ih_ty,
            body: minor_after_ih,
            ..
        } = step.node()
        else {
            return Ok(None);
        };
        let new_ih_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            new_ih_id.clone(),
            Name::from_components(["ih"]),
            new_ih_ty.clone(),
            BinderInfo::Default,
        );
        let new_ih_decl = self.txn.lctx.find(&new_ih_id).unwrap().clone();
        let mut minor_goal = self.substitute(minor_after_ih, &Expr::fvar(new_ih_id.clone()))?;

        // Infer `old_ih_type` from the original `I.brecOn` application.
        let mut old_probe_app = app_n(
            Expr::const_(brec_name.clone(), brec_levels.clone()),
            ind_params.clone(),
        );
        old_probe_app = Expr::app(old_probe_app, old_brec_motive);
        for mt in &minor_targets {
            old_probe_app = Expr::app(old_probe_app, Expr::fvar(mt.id.clone()));
        }
        let old_probe_ty = self
            .known_type(&old_probe_app)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let old_probe_ty = self.whnf(&old_probe_ty)?;
        let ExprNode::ForallE {
            binder_type: old_minor_ty,
            ..
        } = old_probe_ty.node()
        else {
            return Ok(None);
        };
        let mut old_minor_cursor = old_minor_ty.clone();
        for mt in &minor_targets {
            let step = if matches!(old_minor_cursor.node(), ExprNode::ForallE { .. }) {
                old_minor_cursor
            } else {
                self.whnf(&old_minor_cursor)?
            };
            let ExprNode::ForallE { body, .. } = step.node() else {
                return Ok(None);
            };
            old_minor_cursor = self.substitute(body, &Expr::fvar(mt.id.clone()))?;
        }
        let old_step = if matches!(old_minor_cursor.node(), ExprNode::ForallE { .. }) {
            old_minor_cursor
        } else {
            self.whnf(&old_minor_cursor)?
        };
        let ExprNode::ForallE {
            binder_type: old_ih_ty,
            ..
        } = old_step.node()
        else {
            return Ok(None);
        };
        let old_ih_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            old_ih_id.clone(),
            Name::from_components(["old_ih"]),
            old_ih_ty.clone(),
            BinderInfo::Default,
        );

        // Open `minor_extras` from `minor_goal` (and mirror into `minor_remap`).
        let mut minor_extras = Vec::with_capacity(brec_extra_decls.len());
        for be in &brec_extra_decls {
            let step = if matches!(minor_goal.node(), ExprNode::ForallE { .. }) {
                minor_goal
            } else {
                self.whnf(&minor_goal)?
            };
            let ExprNode::ForallE {
                binder_type, body, ..
            } = step.node()
            else {
                return Ok(None);
            };
            let fid = FVarId(self.fresh_name()?);
            self.txn.lctx.add_param(
                fid.clone(),
                be.user_name.clone(),
                binder_type.clone(),
                BinderInfo::Default,
            );
            minor_extras.push(self.txn.lctx.find(&fid).unwrap().clone());
            minor_remap.push((be.id.clone(), Expr::fvar(fid.clone())));
            minor_goal = self.substitute(body, &Expr::fvar(fid))?;
        }

        // The minor returns (fun x => motive x (f x)) t. Split off the
        // function result after beta reduction, or we rewrite t itself.
        let minor_goal = self.head_beta(minor_goal)?;

        // Open `brec_minor` applied to `minor_targets`, `old_ih`, `minor_extras`.
        let mut minor_body = brec_minor;
        for arg in minor_targets
            .iter()
            .map(|d| Expr::fvar(d.id.clone()))
            .chain(std::iter::once(Expr::fvar(old_ih_id.clone())))
            .chain(minor_extras.iter().map(|d| Expr::fvar(d.id.clone())))
        {
            minor_body = self.beta_apply_one(minor_body, arg)?;
        }

        let fixed_arg_slots: Vec<Option<Expr>> = xs
            .iter()
            .map(|x| (!varying_set.contains(&x.id)).then(|| Expr::fvar(x.id.clone())))
            .collect();

        let mut bctx = FunIndBodyCtx {
            old_ih: Some(old_ih_id.clone()),
            new_ih: Some(new_ih_id.clone()),
            motive_id: motive_id.clone(),
            motive_index,
            motive_arity: varying_params.len() + usize::from(unfolding),
            unfolding,
            fn_name: fn_def.base.name.clone(),
            fn_levels: fn_levels.clone(),
            fixed_arg_slots,
            inherited_ihs: Vec::new(),
            to_erase: vec![old_ih_id.clone(), new_ih_id.clone()],
            to_clear: Vec::new(),
        };
        let mut leaves = Vec::new();
        let transformed_body = if let Some((eq_proof_tmpl, rhs_tmpl)) = eq_def_template {
            let mut eq_p = eq_proof_tmpl;
            let mut rhs_cur = rhs_tmpl;
            for (old_id, new_e) in &minor_remap {
                eq_p = replace_fvar(&eq_p, old_id, new_e)?;
                rhs_cur = replace_fvar(&rhs_cur, old_id, new_e)?;
            }
            let Some((motive_prefix, _)) = split_goal_last_arg(&minor_goal) else {
                return Ok(None);
            };
            let rewritten_goal = Expr::app(motive_prefix.clone(), rhs_cur);
            let inner =
                self.build_fun_ind_body(&mut bctx, &mut leaves, rewritten_goal, minor_body)?;
            self.wrap_motive_last_arg_eq(&motive_prefix, &eq_p, inner)?
        } else {
            self.build_fun_ind_body(&mut bctx, &mut leaves, minor_goal, minor_body)?
        };
        if mentions_fvar(&transformed_body, &old_ih_id) {
            return Ok(None);
        }

        // Close transformed minor over `minor_targets`, `new_ih_decl`, `minor_extras`.
        let mut closed_minor = self.close_lambda_decls(&minor_extras, transformed_body)?;
        closed_minor = self.close_lambda_decls(&[new_ih_decl], closed_minor)?;
        closed_minor = self.close_lambda_decls(&minor_targets, closed_minor)?;
        self.txn.lctx.truncate(minor_checkpoint);

        // Build outer `fun varying... => I.brecOn.{0, ...} ind_params new_brec_motive targets closed_minor extras`.
        let outer_checkpoint = self.txn.lctx.len();
        let mut outer_remap: Vec<(FVarId, Expr)> = Vec::new();
        let mut outer_varying = Vec::with_capacity(varying_params.len());
        for vp in &varying_params {
            let fid = FVarId(self.fresh_name()?);
            let mut ty = vp.type_.clone();
            for (old_id, new_e) in &outer_remap {
                ty = replace_fvar(&ty, old_id, new_e)?;
            }
            self.txn
                .lctx
                .add_param(fid.clone(), vp.user_name.clone(), ty, BinderInfo::Default);
            outer_varying.push(self.txn.lctx.find(&fid).unwrap().clone());
            outer_remap.push((vp.id.clone(), Expr::fvar(fid)));
        }
        let mut final_call = app_n(brec_head_prop, ind_params);
        final_call = Expr::app(final_call, new_brec_motive);
        for bt in &brec_target_decls {
            let mapped = outer_remap
                .iter()
                .find(|(id, _)| id == &bt.id)
                .map(|(_, e)| e.clone())
                .unwrap();
            final_call = Expr::app(final_call, mapped);
        }
        final_call = Expr::app(final_call, closed_minor);
        for be in &brec_extra_decls {
            let mapped = outer_remap
                .iter()
                .find(|(id, _)| id == &be.id)
                .map(|(_, e)| e.clone())
                .unwrap();
            final_call = Expr::app(final_call, mapped);
        }
        let mut term = self.close_lambda_decls(&outer_varying, final_call)?;
        self.txn.lctx.truncate(outer_checkpoint);

        term = self.abstract_fun_ind_leaves(motive_index, &leaves, term)?;
        let motive_decl = self.txn.lctx.find(&motive_id).expect("motive").clone();
        term = self.close_lambda_decls(&[motive_decl], term)?;

        let (params_mask, term) = self.close_masked_lambda_decls(&fixed_params, term)?;
        let term = self.instantiate(&term)?;

        let mut param_kinds = Vec::with_capacity(xs.len());
        let mut f_idx = 0usize;
        for x in &xs {
            if varying_set.contains(&x.id) {
                param_kinds.push(FunIndParamKind::Target);
            } else {
                param_kinds.push(if params_mask[f_idx] {
                    FunIndParamKind::Param
                } else {
                    FunIndParamKind::Dropped
                });
                f_idx += 1;
            }
        }
        self.finalize_synthesized_fun_ind(
            fun_ind_name(&fn_def.base.name, false, unfolding),
            fn_def,
            term,
            param_kinds,
        )
        .map(Some)
    }

    /// Well-founded recursion functional induction (`FunInd.lean:795-905`) for unary
    /// `WellFounded.fix` / `WellFounded.Nat.fix` definitions.
    fn try_derive_induct_wf(
        &mut self,
        fn_def: &DefinitionVal,
        unfolding: bool,
    ) -> Result<Option<SynthesizedFunInd>, NatDefinitionElabError> {
        let fn_levels: Vec<Level> = fn_def
            .base
            .level_params
            .iter()
            .cloned()
            .map(Level::param)
            .collect();
        let mut xs = Vec::new();
        let mut ty_cursor = fn_def.base.type_.clone();
        let mut val_cursor = fn_def.value.clone();
        while let ExprNode::Lam { body: vbody, .. } = val_cursor.node() {
            let step = if matches!(ty_cursor.node(), ExprNode::ForallE { .. }) {
                ty_cursor.clone()
            } else {
                self.whnf(&ty_cursor)?
            };
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                body: tbody,
                binder_info,
            } = step.node()
            else {
                break;
            };
            let id = FVarId(self.fresh_name()?);
            let name = if binder_name.is_anonymous() {
                Name::from_components(["x"])
            } else {
                binder_name.clone()
            };
            self.txn
                .lctx
                .add_param(id.clone(), name, binder_type.clone(), *binder_info);
            xs.push(self.txn.lctx.find(&id).unwrap().clone());
            let fvar = Expr::fvar(id);
            ty_cursor = self.substitute(tbody, &fvar)?;
            val_cursor = self.substitute(vbody, &fvar)?;
        }
        let return_type = ty_cursor;

        let (head, fix_args) = spine(&val_cursor);
        let ExprNode::Const {
            name: fix_name,
            levels: fix_levels,
        } = head.node()
        else {
            return Ok(None);
        };
        let is_nat_fix = *fix_name == Name::from_components(["WellFounded", "Nat", "fix"])
            && fix_args.len() == 5;
        let is_wf_fix =
            *fix_name == Name::from_components(["WellFounded", "fix"]) && fix_args.len() == 6;
        if (!is_nat_fix && !is_wf_fix) || fix_levels.is_empty() {
            return Ok(None);
        }
        let target_arg = fix_args.last().unwrap();
        let unpacked = unpack_psigma(target_arg);
        // Currently handle unary well-founded recursion directly (multi-arg packed WF
        // falls back cleanly as UnsupportedEliminator).
        if unpacked.len() != 1 {
            return Ok(None);
        }
        let ExprNode::FVar { id: target_id } = strip_mdata(&unpacked[0]).node() else {
            return Ok(None);
        };
        let Some(target_pos) = xs.iter().position(|x| &x.id == target_id) else {
            return Ok(None);
        };
        let target_decl = xs[target_pos].clone();
        let fixed_params: Vec<LocalDecl> = xs
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != target_pos)
            .map(|(_, x)| x.clone())
            .collect();
        if fixed_params
            .iter()
            .any(|fp| mentions_fvar(&fp.type_, &target_decl.id))
        {
            return Ok(None);
        }

        let eq_def_template = if unfolding {
            Some(self.fun_ind_unfold_equation(fn_def, &xs)?)
        } else {
            None
        };

        let mut motive_type = Expr::sort(Level::zero());
        if unfolding {
            motive_type = Expr::forall_e(
                Name::from_components(["r"]),
                return_type,
                motive_type,
                BinderInfo::Default,
            );
        }
        motive_type = Expr::forall_e(
            target_decl.user_name.clone(),
            target_decl.type_.clone(),
            motive_type
                .abstract_fvar(&target_decl.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );

        let mut base_lctx = LocalContext::new();
        for fp in &fixed_params {
            add_local(&mut base_lctx, fp);
        }
        let motive_id = FVarId(self.fresh_name()?);
        base_lctx.add_param(
            motive_id.clone(),
            Name::from_components(["motive"]),
            motive_type,
            BinderInfo::Default,
        );
        let motive_index = base_lctx.len() - 1;
        self.txn.lctx = base_lctx;

        let fn_call_xs = app_n(
            Expr::const_(fn_def.base.name.clone(), fn_levels.clone()),
            xs.iter().map(|x| Expr::fvar(x.id.clone())),
        );
        let motive_arg = if unfolding {
            let body = Expr::app(
                Expr::app(
                    Expr::fvar(motive_id.clone()),
                    Expr::fvar(target_decl.id.clone()),
                ),
                fn_call_xs,
            );
            Expr::lam(
                target_decl.user_name.clone(),
                target_decl.type_.clone(),
                body.abstract_fvar(&target_decl.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            )
        } else {
            Expr::fvar(motive_id.clone())
        };

        let fix_prefix = if is_nat_fix {
            apps(
                Expr::const_(fix_name.clone(), vec![fix_levels[0].clone(), Level::zero()]),
                [fix_args[0].clone(), motive_arg, fix_args[2].clone()],
            )
        } else {
            apps(
                Expr::const_(fix_name.clone(), vec![fix_levels[0].clone(), Level::zero()]),
                [
                    fix_args[0].clone(),
                    motive_arg,
                    fix_args[2].clone(),
                    fix_args[3].clone(),
                ],
            )
        };
        let old_functional = &fix_args[fix_args.len() - 2];

        let fix_prefix_ty = self
            .known_type(&fix_prefix)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let fix_prefix_ty = self.whnf(&fix_prefix_ty)?;
        let ExprNode::ForallE {
            binder_type: new_fn_ty,
            ..
        } = fix_prefix_ty.node()
        else {
            return Ok(None);
        };
        let checkpoint = self.txn.lctx.len();
        let new_fn_whnf = self.whnf(new_fn_ty)?;
        let ExprNode::ForallE {
            binder_type: t_ty,
            body: after_t,
            ..
        } = new_fn_whnf.node()
        else {
            return Ok(None);
        };
        let t_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            t_id.clone(),
            target_decl.user_name.clone(),
            t_ty.clone(),
            BinderInfo::Default,
        );
        let t_decl = self.txn.lctx.find(&t_id).unwrap().clone();
        let after_t = self.substitute(after_t, &Expr::fvar(t_id.clone()))?;
        let after_t_whnf = self.whnf(&after_t)?;
        let ExprNode::ForallE {
            binder_type: new_ih_ty,
            body: goal_body,
            ..
        } = after_t_whnf.node()
        else {
            return Ok(None);
        };
        let new_ih_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            new_ih_id.clone(),
            Name::from_components(["ih"]),
            new_ih_ty.clone(),
            BinderInfo::Default,
        );
        let new_ih_decl = self.txn.lctx.find(&new_ih_id).unwrap().clone();
        let minor_goal = self.substitute(goal_body, &Expr::fvar(new_ih_id.clone()))?;
        let minor_goal = self.head_beta(minor_goal)?;

        // Open `old_functional` with `t_id` and a fresh `old_ih_id`.
        let old_opened_1 = self.beta_apply_one(old_functional.clone(), Expr::fvar(t_id.clone()))?;
        let old_opened_ty = self
            .known_type(&old_opened_1)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let old_opened_whnf = self.whnf(&old_opened_ty)?;
        let ExprNode::ForallE {
            binder_type: old_ih_ty,
            ..
        } = old_opened_whnf.node()
        else {
            return Ok(None);
        };
        let old_ih_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            old_ih_id.clone(),
            Name::from_components(["old_ih"]),
            old_ih_ty.clone(),
            BinderInfo::Default,
        );
        let minor_body = self.beta_apply_one(old_opened_1, Expr::fvar(old_ih_id.clone()))?;

        let fixed_arg_slots: Vec<Option<Expr>> = xs
            .iter()
            .enumerate()
            .map(|(i, x)| (i != target_pos).then(|| Expr::fvar(x.id.clone())))
            .collect();
        let mut bctx = FunIndBodyCtx {
            old_ih: Some(old_ih_id.clone()),
            new_ih: Some(new_ih_id.clone()),
            motive_id: motive_id.clone(),
            motive_index,
            motive_arity: 1 + usize::from(unfolding),
            unfolding,
            fn_name: fn_def.base.name.clone(),
            fn_levels: fn_levels.clone(),
            fixed_arg_slots,
            inherited_ihs: Vec::new(),
            to_erase: vec![old_ih_id.clone(), new_ih_id.clone()],
            to_clear: Vec::new(),
        };
        let mut leaves = Vec::new();
        let transformed = if let Some((eq_p, rhs_cur)) = eq_def_template {
            let eq_p = replace_fvar(&eq_p, &target_decl.id, &Expr::fvar(t_id.clone()))?;
            let rhs_cur = replace_fvar(&rhs_cur, &target_decl.id, &Expr::fvar(t_id.clone()))?;
            let Some((motive_prefix, _)) = split_goal_last_arg(&minor_goal) else {
                return Ok(None);
            };
            let rewritten_goal = Expr::app(motive_prefix.clone(), rhs_cur);
            let inner =
                self.build_fun_ind_body(&mut bctx, &mut leaves, rewritten_goal, minor_body)?;
            self.wrap_motive_last_arg_eq(&motive_prefix, &eq_p, inner)?
        } else {
            self.build_fun_ind_body(&mut bctx, &mut leaves, minor_goal, minor_body)?
        };
        if mentions_fvar(&transformed, &old_ih_id) {
            return Ok(None);
        }
        let closed_fn = self.close_lambda_decls(&[t_decl, new_ih_decl], transformed)?;
        self.txn.lctx.truncate(checkpoint);

        let outer_t_id = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            outer_t_id.clone(),
            target_decl.user_name.clone(),
            target_decl.type_.clone(),
            BinderInfo::Default,
        );
        let outer_t_decl = self.txn.lctx.find(&outer_t_id).unwrap().clone();
        let applied = Expr::app(
            Expr::app(fix_prefix, closed_fn),
            Expr::fvar(outer_t_id.clone()),
        );
        let mut term = self.close_lambda_decls(&[outer_t_decl], applied)?;
        self.txn.lctx.truncate(checkpoint);

        term = self.abstract_fun_ind_leaves(motive_index, &leaves, term)?;
        let motive_decl = self.txn.lctx.find(&motive_id).expect("motive").clone();
        term = self.close_lambda_decls(&[motive_decl], term)?;
        let (params_mask, term) = self.close_masked_lambda_decls(&fixed_params, term)?;
        let term = self.instantiate(&term)?;

        let mut param_kinds = Vec::with_capacity(xs.len());
        let mut f_idx = 0usize;
        for i in 0..xs.len() {
            if i == target_pos {
                param_kinds.push(FunIndParamKind::Target);
            } else {
                param_kinds.push(if params_mask[f_idx] {
                    FunIndParamKind::Param
                } else {
                    FunIndParamKind::Dropped
                });
                f_idx += 1;
            }
        }
        self.finalize_synthesized_fun_ind(
            fun_ind_name(&fn_def.base.name, false, unfolding),
            fn_def,
            term,
            param_kinds,
        )
        .map(Some)
    }

    fn finalize_synthesized_fun_ind(
        &mut self,
        name: Name,
        fn_def: &DefinitionVal,
        term: Expr,
        params: Vec<FunIndParamKind>,
    ) -> Result<SynthesizedFunInd, NatDefinitionElabError> {
        self.txn.lctx = LocalContext::new();
        let term = self.instantiate(&term)?;
        if term.has_fvar() || term.has_expr_mvar() || term.has_loose_bvars() {
            return Err(error(TacticError::UnsupportedEliminator));
        }
        let type_ = self
            .known_type(&term)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        // Inferred brecOn results still apply the abstracted motive lambda.
        // Expose its head before extracting the eliminator's target positions.
        let type_ = self.beta_telescope_result(&type_)?;
        let mut used_levels = HashSet::new();
        collect_level_params(&type_, &mut used_levels);
        collect_level_params(&term, &mut used_levels);
        let level_mask: Vec<bool> = fn_def
            .base
            .level_params
            .iter()
            .map(|p| used_levels.contains(p))
            .collect();
        let level_params: Vec<Name> = fn_def
            .base
            .level_params
            .iter()
            .zip(&level_mask)
            .filter(|(_, keep)| **keep)
            .map(|(p, _)| p.clone())
            .collect();
        Ok(SynthesizedFunInd {
            name,
            value: term,
            type_,
            level_params,
            level_mask,
            params,
        })
    }

    /// Recursively mirror tail branching (`ite`, `dite`, `cond`, declared matchers,
    /// `I.casesOn`/`I.rec`, `LetE`, `False.elim`/`absurd`, `<f>._f` unfolding) into a
    /// proof term whose leaves are fresh case metavariables (`FunInd.lean:613-755`).
    fn build_fun_ind_body(
        &mut self,
        bctx: &mut FunIndBodyCtx,
        leaves: &mut Vec<LeafCase>,
        goal: Expr,
        body: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        if let ExprNode::MData { expr: inner, .. } = body.node() {
            return self.build_fun_ind_body(bctx, leaves, goal, inner.clone());
        }
        let (head, args) = spine(&body);
        if matches!(head.node(), ExprNode::Lam { .. }) && !args.is_empty() {
            let mut reduced = head.clone();
            for a in args {
                reduced = self.beta_apply_one(reduced, a)?;
            }
            return self.build_fun_ind_body(bctx, leaves, goal, reduced);
        }
        // `let x := v; b` (including applied `(let x := v; fun y => b) a` emitted when
        // opening `I.rec` / `I.casesOn` minors with trailing extra arguments): bind `x` in
        // `lctx` (folding `v`), re-apply any trailing `args`, and mirror the opened body.
        if let ExprNode::LetE {
            decl_name,
            type_,
            value,
            body: let_body,
            non_dep,
        } = head.node()
        {
            let mut local_ihs = Vec::new();
            let type_f = self.fold_and_collect_ih(bctx, type_, &mut local_ihs)?;
            let value_f = self.fold_and_collect_ih(bctx, value, &mut local_ihs)?;
            let checkpoint = self.txn.lctx.len();
            let id = FVarId(self.fresh_name()?);
            self.txn.lctx.add_let(
                id.clone(),
                decl_name.clone(),
                type_f.clone(),
                value_f.clone(),
            );
            let saved_ih_len = bctx.inherited_ihs.len();
            bctx.inherited_ihs.extend(local_ihs);
            let mut opened = self.substitute(let_body, &Expr::fvar(id.clone()))?;
            for a in args {
                opened = self.beta_apply_one(opened, a)?;
            }
            let res = self.build_fun_ind_body(bctx, leaves, goal, opened);
            bctx.inherited_ihs.truncate(saved_ih_len);
            self.txn.lctx.truncate(checkpoint);
            let inner = res?;
            let abs = inner
                .abstract_fvar(&id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            return Ok(Expr::let_e(
                decl_name.clone(),
                type_f,
                value_f,
                abs,
                *non_dep,
            ));
        }
        if let ExprNode::Const { name, levels } = head.node() {
            // Unreachable branches (`False.elim`, `absurd`, any 0-constructor inductive
            // recursor like `False.rec`/`Empty.rec`/`PEmpty.rec`, or `I.noConfusion` on
            // clashing constructors): discharge directly with zero leaf cases.
            if (*name == Name::from_components(["False", "elim"])
                || *name == Name::from_components(["False", "rec"])
                || *name == Name::from_components(["False", "casesOn"])
                || *name == Name::from_components(["False", "recOn"]))
                && args.len() >= 2
            {
                let mut ihs = Vec::new();
                let pf = self.fold_and_collect_ih(bctx, &args[1], &mut ihs)?;
                let motive = Expr::lam(
                    Name::anonymous(),
                    constant("False", Vec::new()),
                    goal,
                    BinderInfo::Default,
                );
                return Ok(apps(
                    constant("False.rec", vec![Level::zero()]),
                    [motive, pf],
                ));
            }
            if *name == Name::from_components(["absurd"]) && args.len() >= 4 {
                let mut ihs = Vec::new();
                let prop = self.fold_and_collect_ih(bctx, &args[0], &mut ihs)?;
                let h1 = self.fold_and_collect_ih(bctx, &args[2], &mut ihs)?;
                let h2 = self.fold_and_collect_ih(bctx, &args[3], &mut ihs)?;
                return Ok(apps(
                    constant("absurd", vec![Level::zero()]),
                    [prop, goal, h1, h2],
                ));
            }
            if let LeafView::Str("rec" | "casesOn" | "recOn") = name.leaf_view()
                && !levels.is_empty()
                && let ind_name = name.parent()
                && let Some(ConstantInfo::Induct(ind_val)) = self.txn.env.find(&ind_name).cloned()
                && ind_val.ctors.is_empty()
                && let Some(ConstantInfo::Rec(rec_val)) = self
                    .txn
                    .env
                    .find(&Name::str(ind_name.clone(), "rec"))
                    .cloned()
                && rec_val.num_motives == 1
                && rec_val.num_minors == 0
            {
                let np = rec_val.num_params as usize;
                let ni = rec_val.num_indices as usize;
                if args.len() > np + 1 + ni {
                    let mut ihs = Vec::new();
                    let mut folded_params = Vec::with_capacity(np);
                    for p in &args[..np] {
                        folded_params.push(self.fold_and_collect_ih(bctx, p, &mut ihs)?);
                    }
                    let mut folded_indices = Vec::with_capacity(ni);
                    for ix in &args[(np + 1)..(np + 1 + ni)] {
                        folded_indices.push(self.fold_and_collect_ih(bctx, ix, &mut ihs)?);
                    }
                    let major = self.fold_and_collect_ih(bctx, &args[np + 1 + ni], &mut ihs)?;
                    let mut motive_domains = Vec::with_capacity(ni + 1);
                    let mut m_cur = args[np].clone();
                    for _ in 0..=ni {
                        if let ExprNode::Lam {
                            binder_name,
                            binder_type,
                            body,
                            binder_info,
                        } = m_cur.node()
                        {
                            let d_ty = self.fold_and_collect_ih(bctx, binder_type, &mut ihs)?;
                            motive_domains.push((binder_name.clone(), d_ty, *binder_info));
                            m_cur = body.clone();
                        } else {
                            break;
                        }
                    }
                    if motive_domains.len() == ni + 1 {
                        let mut const_motive = goal.clone();
                        for (bn, bt, bi) in motive_domains.into_iter().rev() {
                            const_motive = Expr::lam(bn, bt, const_motive, bi);
                        }
                        let mut new_levels = levels.clone();
                        new_levels[0] = Level::zero();
                        let mut proof = app_n(
                            Expr::const_(Name::str(ind_name, "rec"), new_levels),
                            folded_params,
                        );
                        proof = Expr::app(proof, const_motive);
                        for ix in folded_indices {
                            proof = Expr::app(proof, ix);
                        }
                        proof = Expr::app(proof, major);
                        return Ok(proof);
                    }
                }
            }
            if matches!(name.leaf_view(), LeafView::Str("noConfusion"))
                && !levels.is_empty()
                && let ind_name = name.parent()
                && let Some(ConstantInfo::Induct(ind_val)) = self.txn.env.find(&ind_name).cloned()
            {
                let np = ind_val.num_params as usize;
                let ni = ind_val.num_indices as usize;
                let base = np + ni + 4; // params, indices, P, v1, v2, h
                if args.len() >= base {
                    let mut ihs = Vec::new();
                    let mut new_args = Vec::with_capacity(base);
                    for (idx, a) in args[..base].iter().enumerate() {
                        if idx == np + ni {
                            new_args.push(goal.clone());
                        } else {
                            new_args.push(self.fold_and_collect_ih(bctx, a, &mut ihs)?);
                        }
                    }
                    let mut new_levels = levels.clone();
                    new_levels[0] = Level::zero();
                    let candidate = app_n(Expr::const_(name.clone(), new_levels), new_args);
                    if let Some(ty) = self.known_type(&candidate)?
                        && self.proof_types_match(&ty, &goal)?
                    {
                        return Ok(candidate);
                    }
                }
            }

            // `ite α c d t e` and `dite α c d t e` (`FunInd.lean:620-648`), including
            // over-applied conditionals `dite α c d t e extra...`.
            if (*name == Name::from_components(["ite"]) || *name == Name::from_components(["dite"]))
                && args.len() >= 5
            {
                let is_dite = *name == Name::from_components(["dite"]);
                let mut cond_ihs = Vec::new();
                let alpha = self.fold_and_collect_ih(bctx, &args[0], &mut cond_ihs)?;
                let c_expr = self.fold_and_collect_ih(bctx, &args[1], &mut cond_ihs)?;
                let d_expr = self.fold_and_collect_ih(bctx, &args[2], &mut cond_ihs)?;
                let t_raw = args[3].clone();
                let e_raw = args[4].clone();
                let trailing = &args[5..];
                let saved_ih_len = bctx.inherited_ihs.len();
                bctx.inherited_ihs.extend(cond_ihs);

                // Ensure `goal`'s last argument exposes `ite`/`dite` if `unfolding` and
                // `goal`'s last arg is still a reducible matcher/recursor head.
                let goal_aligned = if bctx.unfolding {
                    self.align_unfolding_goal_head(&goal, name)?
                } else {
                    goal.clone()
                };

                // Then branch (`h : c`).
                let then_cp = self.txn.lctx.len();
                let h_pos_id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    h_pos_id.clone(),
                    Name::from_components(["h"]),
                    c_expr.clone(),
                    BinderInfo::Default,
                );
                let h_pos_decl = self.txn.lctx.find(&h_pos_id).unwrap().clone();
                let mut t_opened = if is_dite {
                    self.beta_apply_one(t_raw, Expr::fvar(h_pos_id.clone()))?
                } else {
                    t_raw
                };
                for extra in trailing {
                    t_opened = self.beta_apply_one(t_opened, extra.clone())?;
                }
                let then_res = (|| -> Result<Expr, NatDefinitionElabError> {
                    if bctx.unfolding
                        && let Some((m_fn, m_arg)) = split_goal_last_arg(&goal_aligned)
                        && let Some((eq_p, new_rhs)) = self.ite_branch_eq_proof(
                            &m_arg,
                            &alpha,
                            &c_expr,
                            &d_expr,
                            &Expr::fvar(h_pos_id.clone()),
                            true,
                            is_dite,
                        )?
                    {
                        let inner = self.build_fun_ind_body(
                            bctx,
                            leaves,
                            Expr::app(m_fn.clone(), new_rhs),
                            t_opened,
                        )?;
                        return self.wrap_motive_last_arg_eq(&m_fn, &eq_p, inner);
                    }
                    self.build_fun_ind_body(bctx, leaves, goal_aligned.clone(), t_opened)
                })();
                self.txn.lctx.truncate(then_cp);
                let then_body = then_res?;
                let then_lam = self.close_lambda_decls(&[h_pos_decl], then_body)?;

                // Else branch (`h : ¬ c`).
                let else_cp = self.txn.lctx.len();
                let not_c = Expr::app(constant("Not", Vec::new()), c_expr.clone());
                let h_neg_id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    h_neg_id.clone(),
                    Name::from_components(["h"]),
                    not_c,
                    BinderInfo::Default,
                );
                let h_neg_decl = self.txn.lctx.find(&h_neg_id).unwrap().clone();
                let mut e_opened = if is_dite {
                    self.beta_apply_one(e_raw, Expr::fvar(h_neg_id.clone()))?
                } else {
                    e_raw
                };
                for extra in trailing {
                    e_opened = self.beta_apply_one(e_opened, extra.clone())?;
                }
                let else_res = (|| -> Result<Expr, NatDefinitionElabError> {
                    if bctx.unfolding
                        && let Some((m_fn, m_arg)) = split_goal_last_arg(&goal_aligned)
                        && let Some((eq_p, new_rhs)) = self.ite_branch_eq_proof(
                            &m_arg,
                            &alpha,
                            &c_expr,
                            &d_expr,
                            &Expr::fvar(h_neg_id.clone()),
                            false,
                            is_dite,
                        )?
                    {
                        let inner = self.build_fun_ind_body(
                            bctx,
                            leaves,
                            Expr::app(m_fn.clone(), new_rhs),
                            e_opened,
                        )?;
                        return self.wrap_motive_last_arg_eq(&m_fn, &eq_p, inner);
                    }
                    self.build_fun_ind_body(bctx, leaves, goal_aligned.clone(), e_opened)
                })();
                self.txn.lctx.truncate(else_cp);
                bctx.inherited_ihs.truncate(saved_ih_len);
                let else_body = else_res?;
                let else_lam = self.close_lambda_decls(&[h_neg_decl], else_body)?;

                return Ok(apps(
                    constant("dite", vec![Level::zero()]),
                    [goal_aligned, c_expr, d_expr, then_lam, else_lam],
                ));
            }

            // `cond α c t e` (`FunInd.lean:648-659`).
            if *name == Name::from_components(["cond"])
                && args.len() == 4
                && self
                    .txn
                    .env
                    .contains(&Name::from_components(["Bool", "dcond"]))
            {
                let mut cond_ihs = Vec::new();
                let c_expr = self.fold_and_collect_ih(bctx, &args[1], &mut cond_ihs)?;
                let t_raw = args[2].clone();
                let e_raw = args[3].clone();
                let saved_ih_len = bctx.inherited_ihs.len();
                bctx.inherited_ihs.extend(cond_ihs);
                let goal_aligned = if bctx.unfolding {
                    self.align_unfolding_goal_head(&goal, name)?
                } else {
                    goal.clone()
                };
                let bool_ty = constant("Bool", Vec::new());

                // True branch (`h : c = true`).
                let t_cp = self.txn.lctx.len();
                let ht_id = FVarId(self.fresh_name()?);
                let ht_ty = apps(
                    constant("Eq", vec![Level::one()]),
                    [
                        bool_ty.clone(),
                        c_expr.clone(),
                        constant("Bool.true", Vec::new()),
                    ],
                );
                self.txn.lctx.add_param(
                    ht_id.clone(),
                    Name::from_components(["h"]),
                    ht_ty,
                    BinderInfo::Default,
                );
                let ht_decl = self.txn.lctx.find(&ht_id).unwrap().clone();
                let t_res = (|| -> Result<Expr, NatDefinitionElabError> {
                    if bctx.unfolding
                        && let Some((m_fn, m_arg)) = split_goal_last_arg(&goal_aligned)
                        && let Some((eq_p, new_rhs)) =
                            self.cond_branch_eq_proof(&m_arg, &Expr::fvar(ht_id.clone()), true)?
                    {
                        let inner = self.build_fun_ind_body(
                            bctx,
                            leaves,
                            Expr::app(m_fn.clone(), new_rhs),
                            t_raw,
                        )?;
                        return self.wrap_motive_last_arg_eq(&m_fn, &eq_p, inner);
                    }
                    self.build_fun_ind_body(bctx, leaves, goal_aligned.clone(), t_raw)
                })();
                self.txn.lctx.truncate(t_cp);
                let t_lam = self.close_lambda_decls(&[ht_decl], t_res?)?;

                // False branch (`h : c = false`).
                let f_cp = self.txn.lctx.len();
                let hf_id = FVarId(self.fresh_name()?);
                let hf_ty = apps(
                    constant("Eq", vec![Level::one()]),
                    [bool_ty, c_expr.clone(), constant("Bool.false", Vec::new())],
                );
                self.txn.lctx.add_param(
                    hf_id.clone(),
                    Name::from_components(["h"]),
                    hf_ty,
                    BinderInfo::Default,
                );
                let hf_decl = self.txn.lctx.find(&hf_id).unwrap().clone();
                let f_res = (|| -> Result<Expr, NatDefinitionElabError> {
                    if bctx.unfolding
                        && let Some((m_fn, m_arg)) = split_goal_last_arg(&goal_aligned)
                        && let Some((eq_p, new_rhs)) =
                            self.cond_branch_eq_proof(&m_arg, &Expr::fvar(hf_id.clone()), false)?
                    {
                        let inner = self.build_fun_ind_body(
                            bctx,
                            leaves,
                            Expr::app(m_fn.clone(), new_rhs),
                            e_raw,
                        )?;
                        return self.wrap_motive_last_arg_eq(&m_fn, &eq_p, inner);
                    }
                    self.build_fun_ind_body(bctx, leaves, goal_aligned.clone(), e_raw)
                })();
                self.txn.lctx.truncate(f_cp);
                bctx.inherited_ihs.truncate(saved_ih_len);
                let f_lam = self.close_lambda_decls(&[hf_decl], f_res?)?;

                return Ok(apps(
                    constant("Bool.dcond", vec![Level::zero()]),
                    [goal_aligned, c_expr, t_lam, f_lam],
                ));
            }

            // Declared matcher `f.match_<n>` (`FunInd.lean:683-723`).
            if let Some(plan) = self.fun_ind_prepare_matcher(&body)? {
                return self.build_fun_ind_declared_matcher(bctx, leaves, goal, plan);
            }

            // Direct inductive `I.casesOn` / `I.recOn` / `I.rec` (e.g. inside FrankenLean's
            // `<f>._f` course-of-values functional).
            if let Some(split_proof) =
                self.try_build_fun_ind_inductive_rec(bctx, leaves, &goal, name, levels, &args)?
            {
                return Ok(split_proof);
            }

            // Unfold constant applications mentioning `old_ih` (e.g. `<f>._f`,
            // `FunInd.lean:750-752`).
            if let Some(old_ih) = &bctx.old_ih
                && args.iter().any(|a| mentions_fvar(a, old_ih))
                && let Some(ConstantInfo::Defn(defn)) = self.txn.env.find(name).cloned()
                && defn.base.level_params.len() == levels.len()
            {
                let mut unfolded =
                    self.instantiate_params(&defn.value, &defn.base.level_params, levels)?;
                for a in args {
                    unfolded = self.beta_apply_one(unfolded, a)?;
                }
                return self.build_fun_ind_body(bctx, leaves, goal, unfolded);
            }
        }

        // Leaf case (`FunInd.lean:499-515`).
        self.build_fun_ind_leaf(bctx, leaves, goal, body)
    }

    fn build_fun_ind_declared_matcher(
        &mut self,
        bctx: &mut FunIndBodyCtx,
        leaves: &mut Vec<LeafCase>,
        goal: Expr,
        plan: FunIndMatcherPlan,
    ) -> Result<Expr, NatDefinitionElabError> {
        let threads_ih = bctx.old_ih.as_ref().is_some_and(|old_ih| {
            plan.remaining.len() == 1
                && matches!(strip_mdata(&plan.remaining[0]).node(), ExprNode::FVar { id } if id == old_ih)
        });
        if !threads_ih && !plan.remaining.is_empty() {
            return self.build_fun_ind_leaf(bctx, leaves, goal, constant("Unit.unit", Vec::new()));
        }

        let mut discr_ihs = Vec::new();
        let mut folded_discrs = Vec::with_capacity(plan.discrs.len());
        for d in &plan.discrs {
            folded_discrs.push(self.fold_and_collect_ih(bctx, &d.value, &mut discr_ihs)?);
        }

        let new_ih_type = if threads_ih {
            let new_ih = bctx.new_ih.as_ref().unwrap();
            Some(self.txn.lctx.find(new_ih).unwrap().type_.clone())
        } else {
            None
        };
        let base_goal = if let Some(ref ih_ty) = new_ih_type {
            Expr::forall_e(
                Name::from_components(["ih"]),
                ih_ty.clone(),
                goal.clone(),
                BinderInfo::Default,
            )
        } else {
            goal.clone()
        };

        // `mkLambdaFVarsMasked` over `folded_discrs` (`FunInd.lean:531-544`).
        let mut mask = vec![false; folded_discrs.len()];
        let mut seen_discr_ids = HashSet::new();
        for (r, d) in folded_discrs.iter().enumerate() {
            if let ExprNode::FVar { id } = strip_mdata(d).node()
                && self
                    .txn
                    .lctx
                    .find(id)
                    .is_some_and(|decl| decl.value.is_none())
                && mentions_fvar(&base_goal, id)
                && seen_discr_ids.insert(id.clone())
            {
                mask[r] = true;
            }
        }

        // Revert any non-let local in `lctx` (other than `old_ih`/`new_ih`) whose type
        // transitively depends on a masked discriminant (e.g. `hk : i.natAbs ≤ k` when
        // matching on `k`), so abstracting masked discriminants into `splitter_motive`
        // keeps `motive_body` well-typed in K1/K2!
        let mut reverted_decls: Vec<LocalDecl> = Vec::new();
        let mut reverted_set: HashSet<FVarId> = HashSet::new();
        if !seen_discr_ids.is_empty() {
            for local in self.txn.lctx.decls() {
                if seen_discr_ids.contains(&local.id)
                    || bctx.old_ih.as_ref() == Some(&local.id)
                    || bctx.new_ih.as_ref() == Some(&local.id)
                    || local.value.is_some()
                {
                    continue;
                }
                if seen_discr_ids
                    .iter()
                    .chain(reverted_set.iter())
                    .any(|id| mentions_fvar(&local.type_, id))
                {
                    reverted_set.insert(local.id.clone());
                    reverted_decls.push(local.clone());
                }
            }
        }

        // Build `splitter_motive : (d_0 : T_0) → ... → (eqs...) → (reverted...) → [new_ih' →] goal`.
        let cp_motive = self.txn.lctx.len();
        let mut motive_vars: Vec<LocalDecl> = Vec::with_capacity(plan.discrs.len());
        for r in 0..plan.discrs.len() {
            let fid = FVarId(self.fresh_name()?);
            let mut ty = plan.discrs[r].type_.clone();
            for prev in 0..r {
                if mask[prev]
                    && let ExprNode::FVar { id: orig_id } = strip_mdata(&folded_discrs[prev]).node()
                {
                    ty = replace_fvar(&ty, orig_id, &Expr::fvar(motive_vars[prev].id.clone()))?;
                }
            }
            self.txn.lctx.add_param(
                fid.clone(),
                plan.motive_names[r].clone(),
                ty,
                BinderInfo::Default,
            );
            motive_vars.push(self.txn.lctx.find(&fid).unwrap().clone());
        }
        let mut motive_body = base_goal.clone();
        for rev in reverted_decls.iter().rev() {
            motive_body = Expr::forall_e(
                rev.user_name.clone(),
                rev.type_.clone(),
                motive_body
                    .abstract_fvar(&rev.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                rev.binder_info,
            );
        }
        for r in 0..plan.discrs.len() {
            if mask[r]
                && let ExprNode::FVar { id: orig_id } = strip_mdata(&folded_discrs[r]).node()
            {
                motive_body = replace_fvar(
                    &motive_body,
                    orig_id,
                    &Expr::fvar(motive_vars[r].id.clone()),
                )?;
            }
        }

        // `addEqualities := true`: for every non-Prop discriminant whose original type matches
        // its motive variable's type, add `d_orig = d_var` (witnessed by `Eq.refl d_orig`).
        let mut eq_witnesses = Vec::new();
        let mut eq_types_in_motive = Vec::new();
        for r in 0..plan.discrs.len() {
            let orig_ty = &plan.discrs[r].type_;
            if !self.fun_ind_is_prop(orig_ty)? && orig_ty == &motive_vars[r].type_ {
                let Some(u) = self.sort_level_of_type(orig_ty)? else {
                    continue;
                };
                let eq_ty = apps(
                    constant("Eq", vec![u.clone()]),
                    [
                        orig_ty.clone(),
                        folded_discrs[r].clone(),
                        Expr::fvar(motive_vars[r].id.clone()),
                    ],
                );
                let witness = apps(
                    constant("Eq.refl", vec![u]),
                    [orig_ty.clone(), folded_discrs[r].clone()],
                );
                eq_types_in_motive.push(eq_ty);
                eq_witnesses.push(witness);
            }
        }
        for eq_ty in eq_types_in_motive.iter().rev() {
            motive_body = Expr::forall_e(
                Name::from_components(["x"]),
                eq_ty.clone(),
                motive_body,
                BinderInfo::Default,
            );
        }
        let splitter_motive = self.close_lambda_decls(&motive_vars, motive_body)?;
        self.txn.lctx.truncate(cp_motive);

        let saved_ih_len = bctx.inherited_ihs.len();
        bctx.inherited_ihs.extend(discr_ihs);
        let mut branch_terms = Vec::with_capacity(plan.opened_alts.len());
        for (alt_index, alt) in plan.opened_alts.iter().enumerate() {
            let cp = self.txn.lctx.len();
            for field in &alt.fields {
                add_local(&mut self.txn.lctx, field);
            }
            let mut overlap_decls = Vec::with_capacity(alt.overlap_props.len());
            let mut overlap_ids = Vec::with_capacity(alt.overlap_props.len());
            for prop in &alt.overlap_props {
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    id.clone(),
                    Name::from_components(["h"]),
                    prop.clone(),
                    BinderInfo::Default,
                );
                overlap_ids.push(id.clone());
                overlap_decls.push(self.txn.lctx.find(&id).unwrap().clone());
            }

            let mut alt_target = splitter_motive.clone();
            for pat in &alt.patterns {
                alt_target = self.beta_apply_one(alt_target, pat.clone())?;
            }
            let mut eq_decls = Vec::with_capacity(eq_witnesses.len());
            for _ in 0..eq_witnesses.len() {
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    ..
                } = alt_target.node()
                else {
                    self.txn.lctx.truncate(cp);
                    bctx.inherited_ihs.truncate(saved_ih_len);
                    return Err(error(TacticError::UnsupportedEliminator));
                };
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    id.clone(),
                    binder_name.clone(),
                    binder_type.clone(),
                    BinderInfo::Default,
                );
                eq_decls.push(self.txn.lctx.find(&id).unwrap().clone());
                let next_alt_target = self.substitute(body, &Expr::fvar(id))?;
                alt_target = next_alt_target;
            }
            let mut opened_reverted = Vec::with_capacity(reverted_decls.len());
            for rev in &reverted_decls {
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = alt_target.node()
                else {
                    self.txn.lctx.truncate(cp);
                    bctx.inherited_ihs.truncate(saved_ih_len);
                    return Err(error(TacticError::UnsupportedEliminator));
                };
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    id.clone(),
                    binder_name.clone(),
                    binder_type.clone(),
                    *binder_info,
                );
                let _ = rev;
                opened_reverted.push(self.txn.lctx.find(&id).unwrap().clone());
                let next_alt_target = self.substitute(body, &Expr::fvar(id))?;
                alt_target = next_alt_target;
            }

            let mut alt_rhs = plan.alts[alt_index].clone();
            if alt.has_unit_thunk {
                alt_rhs = self.beta_apply_one(alt_rhs, constant("Unit.unit", Vec::new()))?;
            } else {
                for field in &alt.fields {
                    alt_rhs = self.beta_apply_one(alt_rhs, Expr::fvar(field.id.clone()))?;
                }
            }

            let saved_old_ih = bctx.old_ih.clone();
            let saved_new_ih = bctx.new_ih.clone();
            let saved_to_erase_len = bctx.to_erase.len();
            let saved_to_clear_len = bctx.to_clear.len();
            let mut new_ih_decl_opt = None;
            if threads_ih {
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    ..
                } = alt_target.node()
                else {
                    self.txn.lctx.truncate(cp);
                    bctx.inherited_ihs.truncate(saved_ih_len);
                    return Err(error(TacticError::UnsupportedEliminator));
                };
                let new_ih_p = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    new_ih_p.clone(),
                    binder_name.clone(),
                    binder_type.clone(),
                    BinderInfo::Default,
                );
                new_ih_decl_opt = Some(self.txn.lctx.find(&new_ih_p).unwrap().clone());
                let next_alt_target = self.substitute(body, &Expr::fvar(new_ih_p.clone()))?;
                alt_target = next_alt_target;

                let alt_rhs_ty = self
                    .known_type(&alt_rhs)?
                    .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
                let alt_rhs_whnf = self.whnf(&alt_rhs_ty)?;
                let ExprNode::ForallE {
                    binder_type: old_ih_p_ty,
                    ..
                } = alt_rhs_whnf.node()
                else {
                    self.txn.lctx.truncate(cp);
                    bctx.inherited_ihs.truncate(saved_ih_len);
                    return Err(error(TacticError::UnsupportedEliminator));
                };
                let old_ih_p = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    old_ih_p.clone(),
                    Name::from_components(["old_ih"]),
                    old_ih_p_ty.clone(),
                    BinderInfo::Default,
                );
                alt_rhs = self.beta_apply_one(alt_rhs, Expr::fvar(old_ih_p.clone()))?;
                bctx.old_ih = Some(old_ih_p.clone());
                bctx.new_ih = Some(new_ih_p.clone());
                bctx.to_erase.push(old_ih_p);
                bctx.to_erase.push(new_ih_p);
                for d in &folded_discrs {
                    if let ExprNode::FVar { id } = strip_mdata(d).node() {
                        bctx.to_clear.push(id.clone());
                    }
                }
                for rev in &reverted_decls {
                    bctx.to_clear.push(rev.id.clone());
                }
            }

            let branch_res = (|| -> Result<Expr, NatDefinitionElabError> {
                let (reduced_target, transports) = if bctx.unfolding {
                    self.fun_ind_reduce_matcher_branch(&alt_target, &plan, alt_index, &overlap_ids)?
                } else {
                    (alt_target.clone(), Vec::new())
                };
                let mut inner = self.build_fun_ind_body(bctx, leaves, reduced_target, alt_rhs)?;
                for transport in transports.into_iter().rev() {
                    inner = transport.apply(inner);
                }
                if let Some(new_ih_d) = new_ih_decl_opt {
                    inner = self.close_lambda_decls(&[new_ih_d], inner)?;
                }
                inner = self.close_lambda_decls(&opened_reverted, inner)?;
                inner = self.close_lambda_decls(&eq_decls, inner)?;
                inner = self.close_lambda_decls(&overlap_decls, inner)?;
                inner = self.close_lambda_decls(&alt.fields, inner)?;
                Ok(inner)
            })();
            bctx.old_ih = saved_old_ih;
            bctx.new_ih = saved_new_ih;
            bctx.to_erase.truncate(saved_to_erase_len);
            bctx.to_clear.truncate(saved_to_clear_len);
            self.txn.lctx.truncate(cp);
            branch_terms.push(branch_res?);
        }
        bctx.inherited_ihs.truncate(saved_ih_len);

        let mut proof = self.fun_ind_synthesize_matcher_proof(
            &plan,
            &splitter_motive,
            &folded_discrs,
            &branch_terms,
        )?;
        for w in eq_witnesses {
            proof = Expr::app(proof, w);
        }
        for rev in &reverted_decls {
            proof = Expr::app(proof, Expr::fvar(rev.id.clone()));
        }
        if threads_ih {
            proof = Expr::app(proof, Expr::fvar(bctx.new_ih.as_ref().unwrap().clone()));
        }
        Ok(proof)
    }

    /// Mirror a direct inductive `I.casesOn` / `I.recOn` / `I.rec` application inside
    /// a function body (e.g. FrankenLean's inline match lowering inside `<f>._f`).
    fn try_build_fun_ind_inductive_rec(
        &mut self,
        bctx: &mut FunIndBodyCtx,
        leaves: &mut Vec<LeafCase>,
        goal: &Expr,
        rec_const_name: &Name,
        rec_levels: &[Level],
        args: &[Expr],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let leaf = match rec_const_name.leaf_view() {
            LeafView::Str(s @ ("rec" | "casesOn" | "recOn")) => s,
            _ => return Ok(None),
        };
        let ind_name = rec_const_name.parent();
        let Some(ConstantInfo::Induct(ind_val)) = self.txn.env.find(&ind_name).cloned() else {
            return Ok(None);
        };
        let rec_name = Name::str(ind_name.clone(), "rec");
        let Some(ConstantInfo::Rec(rec_val)) = self.txn.env.find(&rec_name).cloned() else {
            return Ok(None);
        };
        if rec_val.num_motives != 1 || rec_levels.is_empty() {
            return Ok(None);
        }
        let cases_on_name = Name::str(ind_name.clone(), "casesOn");
        if !self.txn.env.contains(&cases_on_name) {
            return Ok(None);
        }
        let np = rec_val.num_params as usize;
        let ni = rec_val.num_indices as usize;
        let nr = rec_val.num_minors as usize;
        let base_arity = np + 1 + ni + 1 + nr;
        if args.len() < base_arity || ind_val.ctors.len() != nr {
            return Ok(None);
        }

        let ind_params = &args[..np];
        let old_motive = &args[np];
        let (indices, major, minors, extras) = if leaf == "rec" {
            (
                &args[(np + 1 + nr)..(np + 1 + nr + ni)],
                &args[np + 1 + nr + ni],
                &args[(np + 1)..(np + 1 + nr)],
                &args[base_arity..],
            )
        } else {
            (
                &args[(np + 1)..(np + 1 + ni)],
                &args[np + 1 + ni],
                &args[(np + 1 + ni + 1)..base_arity],
                &args[base_arity..],
            )
        };
        let is_rec = leaf == "rec";

        // Require `major` and `indices` to be non-let FVars (modulo `let x := y` aliases).
        fn resolve_fvar(lctx: &LocalContext, expr: &Expr) -> Option<FVarId> {
            let mut cur = expr.clone();
            for _ in 0..8 {
                let ExprNode::FVar { id } = strip_mdata(&cur).node() else {
                    return None;
                };
                let decl = lctx.find(id)?;
                if let Some(val) = &decl.value {
                    cur = val.clone();
                } else {
                    return Some(id.clone());
                }
            }
            None
        }

        let Some(major_id) = resolve_fvar(&self.txn.lctx, major) else {
            return Ok(None);
        };
        let mut index_ids = Vec::with_capacity(ni);
        for idx_arg in indices {
            let Some(id) = resolve_fvar(&self.txn.lctx, idx_arg) else {
                return Ok(None);
            };
            index_ids.push(id);
        }

        // Collect every non-let local in `lctx` that depends on `major_id` or `index_ids`
        // (excluding `old_ih`), so `casesOn` reverts and refines them (including `new_ih`
        // when `new_ih : I.below ... major`!).
        let mut target_set: HashSet<FVarId> = index_ids.iter().cloned().collect();
        target_set.insert(major_id.clone());
        let mut reverted_ids: Vec<FVarId> = Vec::new();
        for local in self.txn.lctx.decls() {
            if target_set.contains(&local.id)
                || bctx.old_ih.as_ref() == Some(&local.id)
                || local.value.is_some()
            {
                continue;
            }
            if target_set
                .iter()
                .chain(reverted_ids.iter())
                .any(|id| mentions_fvar(&local.type_, id))
            {
                reverted_ids.push(local.id.clone());
            }
        }

        // Inspect `old_motive indices major` to get dependent binder types for any `extras`
        // that are not already covered by `reverted_ids` (e.g. a computed `let 18 : k ≠ 0 := ...`).
        let mut old_motive_app = old_motive.clone();
        for id in &index_ids {
            old_motive_app = self.beta_apply_one(old_motive_app, Expr::fvar(id.clone()))?;
        }
        old_motive_app = self.beta_apply_one(old_motive_app, Expr::fvar(major_id.clone()))?;

        enum ExtraSource {
            Reverted(FVarId),
            OldIh,
            Appended(usize), // index into `motive_extra_decls`
            Unreverted(Expr),
        }

        let mut motive_extra_decls: Vec<LocalDecl> = Vec::new();
        let mut motive_extra_args: Vec<Expr> = Vec::new();
        for id in &reverted_ids {
            motive_extra_decls.push(self.txn.lctx.find(id).unwrap().clone());
            motive_extra_args.push(Expr::fvar(id.clone()));
        }
        let mut extra_sources = Vec::with_capacity(extras.len());
        let mut om_cursor = old_motive_app;
        for ex in extras {
            let resolved = resolve_fvar(&self.txn.lctx, ex);
            // Peel matching binder from `old_motive_app` if present so we have the
            // exact `major`-dependent domain type for computed extras.
            let mut om_step = om_cursor.clone();
            while let ExprNode::LetE { value, body, .. } = om_step.node() {
                om_step = self.substitute(body, value)?;
            }
            let om_binder = if let ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                ..
            } = om_step.node()
            {
                let res = Some((binder_name.clone(), binder_type.clone()));
                om_cursor = self.substitute(body, ex)?;
                res
            } else {
                None
            };
            if let Some(ref id) = resolved {
                if bctx.old_ih.as_ref() == Some(id) {
                    extra_sources.push(ExtraSource::OldIh);
                    if let Some(new_ih) = &bctx.new_ih
                        && !reverted_ids.contains(new_ih)
                    {
                        motive_extra_decls.push(self.txn.lctx.find(new_ih).unwrap().clone());
                        motive_extra_args.push(Expr::fvar(new_ih.clone()));
                    }
                    continue;
                }
                if reverted_ids.contains(id) {
                    extra_sources.push(ExtraSource::Reverted(id.clone()));
                    continue;
                }
            }
            if let Some((bname, bty)) = om_binder {
                let dep_on_target = target_set.iter().any(|id| mentions_fvar(&bty, id));
                if dep_on_target {
                    let synth_id = FVarId(self.fresh_name()?);
                    let uname = if bname.is_anonymous() {
                        Name::from_components(["x"])
                    } else {
                        bname
                    };
                    let idx = motive_extra_decls.len();
                    motive_extra_decls.push(LocalDecl {
                        id: synth_id,
                        user_name: uname,
                        type_: bty,
                        value: None,
                        binder_info: BinderInfo::Default,
                        index: 0,
                    });
                    motive_extra_args.push(ex.clone());
                    extra_sources.push(ExtraSource::Appended(idx));
                    continue;
                }
            }
            extra_sources.push(ExtraSource::Unreverted(ex.clone()));
        }

        // Build `new_motive : (indices..., major) → Prop`.
        let mut motive_body = goal.clone();
        for decl in motive_extra_decls.iter().rev() {
            motive_body = Expr::forall_e(
                decl.user_name.clone(),
                decl.type_.clone(),
                motive_body
                    .abstract_fvar(&decl.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
        }
        let major_decl = self.txn.lctx.find(&major_id).unwrap().clone();
        let mut new_motive = Expr::lam(
            major_decl.user_name.clone(),
            major_decl.type_.clone(),
            motive_body
                .abstract_fvar(&major_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        for id in index_ids.iter().rev() {
            let decl = self.txn.lctx.find(id).unwrap().clone();
            new_motive = Expr::lam(
                decl.user_name.clone(),
                decl.type_.clone(),
                new_motive
                    .abstract_fvar(id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                BinderInfo::Default,
            );
        }

        let mut cases_levels = rec_levels.to_vec();
        cases_levels[0] = Level::zero();
        let mut cases_prefix = app_n(
            Expr::const_(cases_on_name, cases_levels),
            ind_params.iter().cloned(),
        );
        cases_prefix = Expr::app(cases_prefix, new_motive);
        for id in &index_ids {
            cases_prefix = Expr::app(cases_prefix, Expr::fvar(id.clone()));
        }
        cases_prefix = Expr::app(cases_prefix, Expr::fvar(major_id.clone()));

        let mut cases_ty = self
            .known_type(&cases_prefix)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;

        let mut minor_tys = Vec::with_capacity(nr);
        for _ in 0..nr {
            let step = if matches!(cases_ty.node(), ExprNode::ForallE { .. }) {
                cases_ty
            } else {
                self.whnf(&cases_ty)?
            };
            let ExprNode::ForallE {
                binder_type: minor_ty,
                body: next_cases_ty,
                ..
            } = step.node()
            else {
                return Ok(None);
            };
            if next_cases_ty.has_loose_bvar(0) {
                return Ok(None);
            }
            minor_tys.push(minor_ty.clone());
            cases_ty = self.substitute(next_cases_ty, &constant("Unit.unit", Vec::new()))?;
        }

        let visit_order =
            self.fun_ind_cases_on_visit_order(&bctx.fn_name, &ind_name, np, ni, nr)?;
        let mut new_minors: Vec<Option<Expr>> = vec![None; nr];
        for ctor_idx in visit_order {
            let minor_ty = &minor_tys[ctor_idx];
            let Some(ConstantInfo::Ctor(ctor_val)) =
                self.txn.env.find(&ind_val.ctors[ctor_idx]).cloned()
            else {
                return Ok(None);
            };
            let nfields = ctor_val.num_fields as usize;

            let cp = self.txn.lctx.len();
            let mut mty_cur = minor_ty.clone();
            let mut field_decls = Vec::with_capacity(nfields);
            for _ in 0..nfields {
                let s = if matches!(mty_cur.node(), ExprNode::ForallE { .. }) {
                    mty_cur
                } else {
                    self.whnf(&mty_cur)?
                };
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    ..
                } = s.node()
                else {
                    self.txn.lctx.truncate(cp);
                    return Ok(None);
                };
                let fid = FVarId(self.fresh_name()?);
                let uname = if binder_name.is_anonymous() {
                    Name::from_components(["x"])
                } else {
                    binder_name.clone()
                };
                self.txn.lctx.add_param(
                    fid.clone(),
                    uname,
                    binder_type.clone(),
                    BinderInfo::Default,
                );
                field_decls.push(self.txn.lctx.find(&fid).unwrap().clone());
                mty_cur = self.substitute(body, &Expr::fvar(fid))?;
            }

            // Open the reverted/extra binders of `mty_cur`!
            let mut opened_extras = Vec::with_capacity(motive_extra_decls.len());
            let mut new_ih_in_branch: Option<FVarId> = None;
            let mut extra_fvar_map: HashMap<FVarId, FVarId> = HashMap::new();
            for orig_decl in &motive_extra_decls {
                let s = if matches!(mty_cur.node(), ExprNode::ForallE { .. }) {
                    mty_cur
                } else {
                    self.whnf(&mty_cur)?
                };
                let ExprNode::ForallE {
                    binder_type, body, ..
                } = s.node()
                else {
                    self.txn.lctx.truncate(cp);
                    return Ok(None);
                };
                let fid = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    fid.clone(),
                    orig_decl.user_name.clone(),
                    binder_type.clone(),
                    BinderInfo::Default,
                );
                if bctx.new_ih.as_ref() == Some(&orig_decl.id) {
                    new_ih_in_branch = Some(fid.clone());
                } else {
                    extra_fvar_map.insert(orig_decl.id.clone(), fid.clone());
                }
                opened_extras.push(self.txn.lctx.find(&fid).unwrap().clone());
                mty_cur = self.substitute(body, &Expr::fvar(fid))?;
            }
            let mut branch_goal = self.head_beta(mty_cur)?;
            // A compiled recursor can be paired with a source-level matcher
            // in eq_def. Reduce the selected branch without unfolding a
            // recursive call in its result.
            if bctx.unfolding
                && let Some((prefix, result)) = split_goal_last_arg(&branch_goal)
                && let ExprNode::Const { name, .. } = spine(&result).0.node()
                && crate::source::matcher::journal::matcher_shaped(name)
            {
                let reduced =
                    self.whnf_with_transparency(&result, UnificationTransparency::None, false)?;
                branch_goal = Expr::app(prefix, reduced);
            }

            // Open the original minor `minors[ctor_idx]`:
            let mut minor_body = minors[ctor_idx].clone();
            for fd in &field_decls {
                minor_body = self.beta_apply_one(minor_body, Expr::fvar(fd.id.clone()))?;
            }
            if is_rec {
                let mut rec_ih_count = 0usize;
                for fd in &field_decls {
                    let mut ft = fd.type_.clone();
                    while let ExprNode::ForallE { body, .. } = ft.node() {
                        ft = body.clone();
                    }
                    let (fh, _) = spine(&ft);
                    if matches!(fh.node(), ExprNode::Const { name, .. } if name == &ind_name) {
                        rec_ih_count += 1;
                    }
                }
                for _ in 0..rec_ih_count {
                    let ExprNode::Lam { body, .. } = minor_body.node() else {
                        self.txn.lctx.truncate(cp);
                        return Ok(None);
                    };
                    if body.has_loose_bvar(0) {
                        self.txn.lctx.truncate(cp);
                        return Ok(None);
                    }
                    minor_body = self.substitute(body, &constant("Unit.unit", Vec::new()))?;
                }
            }
            let saved_old_ih = bctx.old_ih.clone();
            let saved_new_ih = bctx.new_ih.clone();
            let saved_to_erase_len = bctx.to_erase.len();
            let saved_to_clear_len = bctx.to_clear.len();

            // Always switch to the refined `new_ih` (e.g. `Nat.below ... (k + 1)`) even when
            // `old_ih` was captured freely rather than passed as an extra arg to `Nat.rec`.
            if let Some(ref nih) = new_ih_in_branch {
                bctx.new_ih = Some(nih.clone());
                bctx.to_erase.push(nih.clone());
            }

            for src in &extra_sources {
                match src {
                    ExtraSource::OldIh => {
                        let old_minor_ty = self
                            .known_type(&minor_body)?
                            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
                        let old_minor_whnf = self.whnf(&old_minor_ty)?;
                        let ExprNode::ForallE {
                            binder_type: old_ih_b_ty,
                            ..
                        } = old_minor_whnf.node()
                        else {
                            self.txn.lctx.truncate(cp);
                            return Ok(None);
                        };
                        let old_ih_b = FVarId(self.fresh_name()?);
                        self.txn.lctx.add_param(
                            old_ih_b.clone(),
                            Name::from_components(["old_ih"]),
                            old_ih_b_ty.clone(),
                            BinderInfo::Default,
                        );
                        minor_body =
                            self.beta_apply_one(minor_body, Expr::fvar(old_ih_b.clone()))?;
                        bctx.old_ih = Some(old_ih_b.clone());
                        bctx.to_erase.push(old_ih_b);
                    }
                    ExtraSource::Reverted(orig_id) => {
                        let mapped = extra_fvar_map.get(orig_id).unwrap_or(orig_id);
                        minor_body = self.beta_apply_one(minor_body, Expr::fvar(mapped.clone()))?;
                    }
                    ExtraSource::Appended(idx) => {
                        let opened_id = &opened_extras[*idx].id;
                        minor_body =
                            self.beta_apply_one(minor_body, Expr::fvar(opened_id.clone()))?;
                    }
                    ExtraSource::Unreverted(expr) => {
                        minor_body = self.beta_apply_one(minor_body, expr.clone())?;
                    }
                }
            }
            // Clear eliminated original `major`, `indices`, and old reverted copies at leaf.
            bctx.to_clear.push(major_id.clone());
            bctx.to_clear.extend(index_ids.iter().cloned());
            bctx.to_clear.extend(reverted_ids.iter().cloned());

            let branch_res = (|| -> Result<Expr, NatDefinitionElabError> {
                let inner = self.build_fun_ind_body(bctx, leaves, branch_goal, minor_body)?;
                let inner = self.close_lambda_decls(&opened_extras, inner)?;
                self.close_lambda_decls(&field_decls, inner)
            })();
            bctx.old_ih = saved_old_ih;
            bctx.new_ih = saved_new_ih;
            bctx.to_erase.truncate(saved_to_erase_len);
            bctx.to_clear.truncate(saved_to_clear_len);
            self.txn.lctx.truncate(cp);
            let closed_minor = branch_res?;
            new_minors[ctor_idx] = Some(closed_minor);
        }

        let new_minors: Vec<Expr> = new_minors
            .into_iter()
            .map(|minor| minor.expect("every constructor branch visited"))
            .collect();
        let mut proof = app_n(cases_prefix, new_minors);
        for ex in motive_extra_args {
            proof = Expr::app(proof, ex);
        }
        Ok(Some(proof))
    }

    /// When a structurally recursive function's `<f>._f` splits directly via
    /// `I.casesOn` (constructor order) while its declared matcher `<f>.match_1`
    /// (referenced by `<f>._sunfold` or named `<f>.match_1`) orders the arms in
    /// source match order (e.g. `Expr.toPoly'.go` matching `.mulL`/`.mulR` before
    /// `.neg`), recover the permutation of `0..nr` matching the source arm order
    /// so `case1..caseN` in `<f>.induct` match Lean 4's declared-matcher order.
    fn fun_ind_cases_on_visit_order(
        &self,
        fn_name: &Name,
        ind_name: &Name,
        np: usize,
        ni: usize,
        nr: usize,
    ) -> Result<Vec<usize>, NatDefinitionElabError> {
        let mut candidates = Vec::new();
        let sunfold_name = Name::str(fn_name.clone(), "_sunfold");
        if let Some(ConstantInfo::Defn(sunfold)) = self.txn.env.find(&sunfold_name) {
            let mut stack = vec![&sunfold.value];
            let mut visited = HashSet::new();
            while let Some(expr) = stack.pop() {
                if !visited.insert(expr.allocation_identity()) {
                    continue;
                }
                match expr.node() {
                    ExprNode::Const { name, .. } => {
                        if crate::source::matcher::journal::matcher_shaped(name)
                            && !candidates.contains(name)
                        {
                            candidates.push(name.clone());
                        }
                    }
                    ExprNode::App { f, a } => {
                        stack.push(a);
                        stack.push(f);
                    }
                    ExprNode::Lam {
                        binder_type, body, ..
                    }
                    | ExprNode::ForallE {
                        binder_type, body, ..
                    } => {
                        stack.push(body);
                        stack.push(binder_type);
                    }
                    ExprNode::LetE {
                        type_, value, body, ..
                    } => {
                        stack.push(body);
                        stack.push(value);
                        stack.push(type_);
                    }
                    ExprNode::MData { expr: inner, .. } | ExprNode::Proj { expr: inner, .. } => {
                        stack.push(inner);
                    }
                    _ => {}
                }
            }
        }
        let direct_match = Name::str(fn_name.clone(), "match_1");
        if !candidates.contains(&direct_match) {
            candidates.push(direct_match);
        }

        let cases_on_name = Name::str(ind_name.clone(), "casesOn");
        let minor_offset = np + 1 + ni + 1;
        for matcher_name in candidates {
            let Some(row) = crate::source::matcher::journal::find(&self.txn.env, &matcher_name)?
            else {
                continue;
            };
            let Some(ConstantInfo::Defn(mdef)) = self.txn.env.find(&matcher_name) else {
                continue;
            };
            let num_alts = row.alt_fields.len();
            if num_alts == 0 {
                continue;
            }
            let outer_lams = row.num_params + 1 + row.num_discrs + num_alts;
            let mut cursor = &mdef.value;
            let mut peeled = 0usize;
            while peeled < outer_lams {
                cursor = strip_mdata(cursor);
                let ExprNode::Lam { body, .. } = cursor.node() else {
                    break;
                };
                cursor = body;
                peeled += 1;
            }
            if peeled != outer_lams {
                continue;
            }
            let (head, cases_args) = spine(strip_mdata(cursor));
            if !matches!(head.node(), ExprNode::Const { name, .. } if *name == cases_on_name)
                || cases_args.len() < minor_offset + nr
            {
                continue;
            }
            let mut alt_of_ctor: Vec<Option<usize>> = vec![None; nr];
            let mut any_found = false;
            for ctor_idx in 0..nr {
                let minor = &cases_args[minor_offset + ctor_idx];
                let mut best: Option<usize> = None;
                let mut stack: Vec<(&Expr, u32)> = vec![(minor, 0)];
                let mut visited = HashSet::new();
                while let Some((expr, depth)) = stack.pop() {
                    if !visited.insert((expr.allocation_identity(), depth)) {
                        continue;
                    }
                    match expr.node() {
                        ExprNode::BVar { idx } => {
                            if *idx >= depth {
                                let dist = (*idx - depth) as usize;
                                if dist < num_alts {
                                    let alt_idx = num_alts - 1 - dist;
                                    best = Some(best.map_or(alt_idx, |cur| cur.min(alt_idx)));
                                }
                            }
                        }
                        ExprNode::App { f, a } => {
                            stack.push((a, depth));
                            stack.push((f, depth));
                        }
                        ExprNode::Lam {
                            binder_type, body, ..
                        }
                        | ExprNode::ForallE {
                            binder_type, body, ..
                        } => {
                            stack.push((binder_type, depth));
                            if let Some(next_depth) = depth.checked_add(1) {
                                stack.push((body, next_depth));
                            }
                        }
                        ExprNode::LetE {
                            type_, value, body, ..
                        } => {
                            stack.push((type_, depth));
                            stack.push((value, depth));
                            if let Some(next_depth) = depth.checked_add(1) {
                                stack.push((body, next_depth));
                            }
                        }
                        ExprNode::MData { expr: inner, .. }
                        | ExprNode::Proj { expr: inner, .. } => {
                            stack.push((inner, depth));
                        }
                        _ => {}
                    }
                }
                if best.is_some() {
                    any_found = true;
                }
                alt_of_ctor[ctor_idx] = best;
            }
            if any_found {
                let mut order: Vec<usize> = (0..nr).collect();
                order.sort_by_key(|&c| (alt_of_ctor[c].unwrap_or(usize::MAX), c));
                return Ok(order);
            }
        }
        Ok((0..nr).collect())
    }

    fn build_fun_ind_leaf(
        &mut self,
        bctx: &mut FunIndBodyCtx,
        leaves: &mut Vec<LeafCase>,
        goal: Expr,
        body: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut ihs = bctx.inherited_ihs.clone();
        let _folded = self.fold_and_collect_ih(bctx, &body, &mut ihs)?;
        // Deduplicate IHs by inferred type (`FunInd.lean:419-427`).
        let mut unique_ihs: Vec<(Expr, Expr)> = Vec::new();
        for ih in ihs {
            if let Some(ty) = self.known_type(&ih)? {
                let ty = self.instantiate(&ty)?;
                if !unique_ihs.iter().any(|(_, existing)| existing == &ty) {
                    unique_ihs.push((ih, ty));
                }
            }
        }

        // Build cleaned leaf context: erase `to_erase` and clear unused `to_clear`.
        let erase_set: HashSet<FVarId> = bctx.to_erase.iter().cloned().collect();
        let clear_set: HashSet<FVarId> = bctx.to_clear.iter().cloned().collect();
        let mut leaf_goal = goal;
        for (idx, (_, ih_ty)) in unique_ihs.iter().enumerate().rev() {
            leaf_goal = Expr::forall_e(
                Name::str(Name::anonymous(), format!("ih{}", idx + 1)),
                ih_ty.clone(),
                leaf_goal,
                BinderInfo::Default,
            );
        }

        // Compute used locals starting from `leaf_goal` to decide which `to_clear` locals
        // are safely removable.
        let decls: Vec<LocalDecl> = self.txn.lctx.decls().to_vec();
        let mut kept: Vec<bool> = vec![true; decls.len()];
        for (i, d) in decls.iter().enumerate() {
            if erase_set.contains(&d.id) {
                kept[i] = false;
            }
        }
        // Drop unused let aliases in the same reverse pass. Otherwise an
        // alias of the original discriminant keeps it alive as a spurious
        // case binder, shifting every user-supplied name by one.
        for i in (bctx.motive_index + 1..decls.len()).rev() {
            if !kept[i] || (decls[i].value.is_none() && !clear_set.contains(&decls[i].id)) {
                continue;
            }
            let id = &decls[i].id;
            let used_in_goal = mentions_fvar(&leaf_goal, id);
            let used_later = (i + 1..decls.len()).any(|j| {
                kept[j]
                    && (mentions_fvar(&decls[j].type_, id)
                        || decls[j]
                            .value
                            .as_ref()
                            .is_some_and(|v| mentions_fvar(v, id)))
            });
            if !used_in_goal && !used_later {
                kept[i] = false;
            }
        }

        let mut leaf_lctx = LocalContext::new();
        for (i, d) in decls.iter().enumerate() {
            if kept[i] {
                add_local(&mut leaf_lctx, d);
            }
        }
        let leaf_motive_index = leaf_lctx
            .decls()
            .iter()
            .position(|d| d.id == bctx.motive_id)
            .unwrap_or(bctx.motive_index);
        let (case_type, case_id, mut term) =
            self.cleanup_and_lift_leaf(leaf_motive_index, &leaf_lctx, leaf_goal)?;
        leaves.push(LeafCase { case_id, case_type });
        for (ih_proof, _) in unique_ihs {
            term = Expr::app(term, ih_proof);
        }
        Ok(term)
    }

    /// Translate `old_ih` references inside `expr` into `new_ih` references, collecting
    /// any recursive-call IH proofs (`motive rec_args...`) and folding them back into
    /// `f rec_args...` (`FunInd.lean:348-414`).
    fn fold_and_collect_ih(
        &mut self,
        bctx: &FunIndBodyCtx,
        expr: &Expr,
        out_ihs: &mut Vec<Expr>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let Some(old_ih) = &bctx.old_ih else {
            return Ok(expr.clone());
        };
        if !mentions_fvar(expr, old_ih) {
            return Ok(expr.clone());
        }
        let new_ih = bctx.new_ih.as_ref().unwrap();
        self.tick()?;

        let (head, args) = spine(expr);
        // Handle `PProd.fst α β e` / `PProd.snd α β e` (re-inferring `PProd` / `And` types
        // when `old_ih` shifts from `Type` to `Prop`, `FunInd.lean:387-389`).
        if let ExprNode::Const { name, .. } = head.node()
            && (*name == Name::from_components(["PProd", "fst"])
                || *name == Name::from_components(["PProd", "snd"]))
            && args.len() >= 3
            && mentions_fvar(&args[2], old_ih)
        {
            let is_fst = *name == Name::from_components(["PProd", "fst"]);
            let inner = self.fold_and_collect_ih(bctx, &args[2], out_ihs)?;
            let mut result = self.mk_pprod_or_and_proj(inner, is_fst)?;
            for extra in &args[3..] {
                let a = self.fold_and_collect_ih(bctx, extra, out_ihs)?;
                result = Expr::app(result, a);
            }
            return self.check_rec_call_ih(bctx, result, out_ihs);
        }

        // Unfold constant applications applied directly to `old_ih` (`FunInd.lean:348-356`).
        if let ExprNode::Const { name, levels } = head.node()
            && args
                .iter()
                .any(|a| matches!(strip_mdata(a).node(), ExprNode::FVar { id } if id == old_ih))
            && let Some(info) = self.txn.env.find(name).cloned()
            && let Some(val) = match &info {
                ConstantInfo::Defn(d) => Some(&d.value),
                ConstantInfo::Thm(t) => Some(&t.value),
                _ => None,
            }
            && info.constant_val().level_params.len() == levels.len()
        {
            let mut unfolded =
                self.instantiate_params(val, &info.constant_val().level_params, levels)?;
            for a in args {
                unfolded = self.beta_apply_one(unfolded, a)?;
            }
            return self.fold_and_collect_ih(bctx, &unfolded, out_ihs);
        }

        let folded = match expr.node() {
            ExprNode::FVar { id } if id == old_ih => Expr::fvar(new_ih.clone()),
            ExprNode::App { f, a } => {
                let f2 = self.fold_and_collect_ih(bctx, f, out_ihs)?;
                let a2 = self.fold_and_collect_ih(bctx, a, out_ihs)?;
                Expr::app(f2, a2)
            }
            ExprNode::Proj {
                struct_name,
                idx,
                expr: inner,
            } => {
                let inner2 = self.fold_and_collect_ih(bctx, inner, out_ihs)?;
                if *struct_name == Name::from_components(["PProd"]) && (*idx == 0 || *idx == 1) {
                    self.mk_pprod_or_and_proj(inner2, *idx == 0)?
                } else {
                    Expr::proj(struct_name.clone(), *idx, inner2)
                }
            }
            ExprNode::MData { data, expr: inner } => {
                let inner2 = self.fold_and_collect_ih(bctx, inner, out_ihs)?;
                Expr::mdata(data.clone(), inner2)
            }
            ExprNode::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let ty2 = self.fold_and_collect_ih(bctx, binder_type, out_ihs)?;
                let cp = self.txn.lctx.len();
                let fid = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    fid.clone(),
                    binder_name.clone(),
                    ty2.clone(),
                    *binder_info,
                );
                let decl = self.txn.lctx.find(&fid).unwrap().clone();
                let mut inner_ihs = Vec::new();
                let opened = self.substitute(body, &Expr::fvar(fid.clone()))?;
                let body2 = self.fold_and_collect_ih(bctx, &opened, &mut inner_ihs)?;
                for ih in inner_ihs {
                    if mentions_fvar(&ih, &fid) {
                        out_ihs.push(self.close_lambda_decls(std::slice::from_ref(&decl), ih)?);
                    } else {
                        out_ihs.push(ih);
                    }
                }
                let res = self.close_lambda_decls(&[decl], body2)?;
                self.txn.lctx.truncate(cp);
                res
            }
            ExprNode::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let ty2 = self.fold_and_collect_ih(bctx, binder_type, out_ihs)?;
                let cp = self.txn.lctx.len();
                let fid = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    fid.clone(),
                    binder_name.clone(),
                    ty2.clone(),
                    *binder_info,
                );
                let decl = self.txn.lctx.find(&fid).unwrap().clone();
                let mut inner_ihs = Vec::new();
                let opened = self.substitute(body, &Expr::fvar(fid.clone()))?;
                let body2 = self.fold_and_collect_ih(bctx, &opened, &mut inner_ihs)?;
                for ih in inner_ihs {
                    if mentions_fvar(&ih, &fid) {
                        out_ihs.push(self.close_lambda_decls(std::slice::from_ref(&decl), ih)?);
                    } else {
                        out_ihs.push(ih);
                    }
                }
                let abs = body2
                    .abstract_fvar(&fid, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                self.txn.lctx.truncate(cp);
                Expr::forall_e(binder_name.clone(), ty2, abs, *binder_info)
            }
            ExprNode::LetE {
                decl_name,
                type_,
                value,
                body,
                non_dep,
            } => {
                let ty2 = self.fold_and_collect_ih(bctx, type_, out_ihs)?;
                let val2 = self.fold_and_collect_ih(bctx, value, out_ihs)?;
                let cp = self.txn.lctx.len();
                let fid = FVarId(self.fresh_name()?);
                self.txn
                    .lctx
                    .add_let(fid.clone(), decl_name.clone(), ty2.clone(), val2.clone());
                let mut inner_ihs = Vec::new();
                let opened = self.substitute(body, &Expr::fvar(fid.clone()))?;
                let body2 = self.fold_and_collect_ih(bctx, &opened, &mut inner_ihs)?;
                for ih in inner_ihs {
                    if mentions_fvar(&ih, &fid) {
                        let abs = ih
                            .abstract_fvar(&fid, 0)
                            .map_err(|_| failure(SourceInferenceError::Scope))?;
                        out_ihs.push(Expr::let_e(
                            decl_name.clone(),
                            ty2.clone(),
                            val2.clone(),
                            abs,
                            *non_dep,
                        ));
                    } else {
                        out_ihs.push(ih);
                    }
                }
                let abs = body2
                    .abstract_fvar(&fid, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                self.txn.lctx.truncate(cp);
                Expr::let_e(decl_name.clone(), ty2, val2, abs, *non_dep)
            }
            _ => expr.clone(),
        };
        self.check_rec_call_ih(bctx, folded, out_ihs)
    }

    fn mk_pprod_or_and_proj(
        &mut self,
        pair: Expr,
        is_fst: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        let pair_ty = self
            .known_type(&pair)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let pair_ty = self.whnf(&pair_ty)?;
        let (head, args) = spine(&pair_ty);
        if let ExprNode::Const { name, levels } = head.node() {
            if *name == Name::from_components(["PProd"]) && args.len() == 2 {
                let proj_name = if is_fst { "PProd.fst" } else { "PProd.snd" };
                return Ok(apps(
                    constant(proj_name, levels.clone()),
                    [args[0].clone(), args[1].clone(), pair],
                ));
            }
            if *name == Name::from_components(["And"]) && args.len() == 2 {
                let proj_name = if is_fst { "And.left" } else { "And.right" };
                return Ok(apps(
                    constant(proj_name, Vec::new()),
                    [args[0].clone(), args[1].clone(), pair],
                ));
            }
        }
        Ok(Expr::proj(
            Name::from_components(["PProd"]),
            u64::from(!is_fst),
            pair,
        ))
    }

    fn check_rec_call_ih(
        &mut self,
        bctx: &FunIndBodyCtx,
        expr: Expr,
        out_ihs: &mut Vec<Expr>,
    ) -> Result<Expr, NatDefinitionElabError> {
        let Some(ty) = self.known_type(&expr)? else {
            return Ok(expr);
        };
        let ty = self.whnf(&ty)?;
        let (head, args) = spine(&ty);
        if matches!(head.node(), ExprNode::FVar { id } if id == &bctx.motive_id)
            && args.len() == bctx.motive_arity
        {
            out_ihs.push(expr);
            let target_args = if bctx.unfolding {
                &args[..args.len() - 1]
            } else {
                &args[..]
            };
            let mut full_args = Vec::with_capacity(bctx.fixed_arg_slots.len());
            let mut t_idx = 0usize;
            for slot in &bctx.fixed_arg_slots {
                if let Some(fixed) = slot {
                    full_args.push(fixed.clone());
                } else {
                    full_args.push(target_args[t_idx].clone());
                    t_idx += 1;
                }
            }
            return Ok(app_n(
                Expr::const_(bctx.fn_name.clone(), bctx.fn_levels.clone()),
                full_args,
            ));
        }
        Ok(expr)
    }

    /// Abstract the leaf `case1..caseN` FVars directly into outer lambda binders on `term`.
    fn abstract_fun_ind_leaves(
        &mut self,
        _motive_index: usize,
        leaves: &[LeafCase],
        term: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let base_len = self.txn.lctx.len();
        let case_decls: Vec<LocalDecl> = leaves
            .iter()
            .enumerate()
            .map(|(idx, leaf)| LocalDecl {
                id: leaf.case_id.clone(),
                user_name: Name::str(Name::anonymous(), format!("case{}", idx + 1)),
                type_: leaf.case_type.clone(),
                value: None,
                binder_info: BinderInfo::Default,
                index: base_len + idx,
            })
            .collect();
        let term = self.instantiate(&term)?;
        self.close_lambda_decls(&case_decls, term)
    }

    /// Clean one leaf case (`cleanupAfter`, `FunInd.lean:446-484`) and build both its
    /// closed `case{k}` type and the direct proof term in `leaf_lctx` mentioning `case_id`.
    fn cleanup_and_lift_leaf(
        &mut self,
        motive_index: usize,
        leaf_lctx: &LocalContext,
        leaf_goal: Expr,
    ) -> Result<(Expr, FVarId, Expr), NatDefinitionElabError> {
        let saved_lctx = self.txn.lctx.clone();
        let mut lctx = leaf_lctx.clone();
        let mut goal = self.instantiate(&leaf_goal)?;
        // Proof transformer: takes a proof of the CURRENT `(lctx, goal)` and returns
        // a proof of the ORIGINAL `(leaf.lctx, leaf.goal)`.
        type ProofTransformer = Box<dyn FnOnce(Expr) -> Result<Expr, NatDefinitionElabError>>;
        let mut wrappers: Vec<ProofTransformer> = Vec::new();

        for first_pass in [true, false] {
            loop {
                self.tick()?;
                self.txn.lctx = lctx.clone();
                let mut changed = false;
                let decls: Vec<LocalDecl> = lctx.decls().to_vec();
                for (pos, decl) in decls.iter().enumerate() {
                    if pos <= motive_index {
                        continue;
                    }
                    if first_pass && !decl.user_name.has_macro_scopes() {
                        continue;
                    }
                    // 1. Clear unused `let` bindings (or clear value of `Prop`-typed `let`).
                    if decl.value.is_some() {
                        let used = mentions_fvar(&goal, &decl.id)
                            || decls[pos + 1..].iter().any(|d| {
                                mentions_fvar(&d.type_, &decl.id)
                                    || d.value.as_ref().is_some_and(|v| mentions_fvar(v, &decl.id))
                            });
                        if !used {
                            let mut next_lctx = LocalContext::new();
                            for (k, d) in decls.iter().enumerate() {
                                if k != pos {
                                    add_local(&mut next_lctx, d);
                                }
                            }
                            lctx = next_lctx;
                            changed = true;
                            break;
                        }
                        continue;
                    }
                    // 2. Substitute equality `h : x = rhs` or `h : rhs = x` where `x` is a
                    // non-let local after `motive_index` not appearing in `rhs` (`substVar?`).
                    if let Some((eq_level, alpha, left, right)) = equality_target(&decl.type_) {
                        let candidate = if let ExprNode::FVar { id: x_id } =
                            strip_mdata(&left).node()
                            && let Some(x_pos) = decls.iter().position(|d| &d.id == x_id)
                            && x_pos > motive_index
                            && decls[x_pos].value.is_none()
                            && !mentions_fvar(&right, x_id)
                        {
                            Some((x_pos, x_id.clone(), right.clone(), true))
                        } else if let ExprNode::FVar { id: x_id } = strip_mdata(&right).node()
                            && let Some(x_pos) = decls.iter().position(|d| &d.id == x_id)
                            && x_pos > motive_index
                            && decls[x_pos].value.is_none()
                            && !mentions_fvar(&left, x_id)
                        {
                            Some((x_pos, x_id.clone(), left.clone(), false))
                        } else {
                            None
                        };
                        if let Some((x_pos, x_id, rhs_expr, x_on_left)) = candidate {
                            // `rhs_expr` must only reference locals preceding `pos`, and must not
                            // depend on any local that itself depends on `x_id` or `h_id`.
                            let h_id = decl.id.clone();
                            let mut dep_positions: Vec<usize> = Vec::new();
                            let mut dep_ids: HashSet<FVarId> =
                                HashSet::from([x_id.clone(), h_id.clone()]);
                            for (k, d) in decls.iter().enumerate() {
                                if k == x_pos || k == pos {
                                    continue;
                                }
                                let uses_dep = dep_ids.iter().any(|id| {
                                    mentions_fvar(&d.type_, id)
                                        || d.value.as_ref().is_some_and(|v| mentions_fvar(v, id))
                                });
                                if uses_dep {
                                    dep_positions.push(k);
                                    dep_ids.insert(d.id.clone());
                                }
                            }
                            let rhs_depends_on_dep =
                                dep_ids.iter().any(|id| mentions_fvar(&rhs_expr, id));
                            let any_dep_is_let =
                                dep_positions.iter().any(|&k| decls[k].value.is_some());
                            if rhs_depends_on_dep || any_dep_is_let {
                                continue;
                            }
                            // Build `next_lctx` without `x_pos`, `pos`, and `dep_positions`,
                            // then re-append `dep_positions` at the end with `x := rhs_expr`
                            // and `h := Eq.refl rhs_expr`!
                            let dep_pos_set: HashSet<usize> =
                                dep_positions.iter().copied().collect();
                            let mut next_lctx = LocalContext::new();
                            for (k, d) in decls.iter().enumerate() {
                                if k != x_pos && k != pos && !dep_pos_set.contains(&k) {
                                    add_local(&mut next_lctx, d);
                                }
                            }
                            let eq_refl_rhs = apps(
                                constant("Eq.refl", vec![eq_level.clone()]),
                                [alpha.clone(), rhs_expr.clone()],
                            );
                            let mut fresh_deps = Vec::with_capacity(dep_positions.len());
                            let mut dep_remap: Vec<(FVarId, Expr)> = vec![
                                (x_id.clone(), rhs_expr.clone()),
                                (h_id.clone(), eq_refl_rhs),
                            ];
                            for &k in &dep_positions {
                                let old_d = &decls[k];
                                let fid = FVarId(self.fresh_name()?);
                                let mut new_ty = old_d.type_.clone();
                                for (old_id, repl) in &dep_remap {
                                    new_ty = replace_fvar(&new_ty, old_id, repl)?;
                                }
                                next_lctx.add_param(
                                    fid.clone(),
                                    old_d.user_name.clone(),
                                    new_ty,
                                    old_d.binder_info,
                                );
                                fresh_deps.push(next_lctx.find(&fid).unwrap().clone());
                                dep_remap.push((old_d.id.clone(), Expr::fvar(fid)));
                            }
                            let mut next_goal = goal.clone();
                            for (old_id, repl) in &dep_remap {
                                next_goal = replace_fvar(&next_goal, old_id, repl)?;
                            }

                            // Proof wrapper: given `body : next_goal` (in `next_lctx`),
                            // close `body` over `fresh_deps`, transport along `h` with `Eq.rec`,
                            // and apply to original `decls[k]` (`k in dep_positions`)!
                            let dep_orig_decls: Vec<LocalDecl> =
                                dep_positions.iter().map(|&k| decls[k].clone()).collect();
                            let h_symm_id = FVarId(self.fresh_name()?);
                            let orig_goal_for_motive = goal.clone();
                            let x_decl_name = decls[x_pos].user_name.clone();
                            let x_decl_ty = decls[x_pos].type_.clone();
                            wrappers.push(Box::new(move |body: Expr| {
                                let mut closed_body = body;
                                for fd in fresh_deps.iter().rev() {
                                    closed_body = Expr::lam(
                                        fd.user_name.clone(),
                                        fd.type_.clone(),
                                        closed_body
                                            .abstract_fvar(&fd.id, 0)
                                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                                        fd.binder_info,
                                    );
                                }
                                // Motive: `fun x' h' => ∀ dep_orig_decls..., orig_goal`
                                let mut rec_motive_body = orig_goal_for_motive;
                                for d in dep_orig_decls.iter().rev() {
                                    rec_motive_body = Expr::forall_e(
                                        d.user_name.clone(),
                                        d.type_.clone(),
                                        rec_motive_body
                                            .abstract_fvar(&d.id, 0)
                                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                                        d.binder_info,
                                    );
                                }
                                let rec_motive_abs = if mentions_fvar(&rec_motive_body, &h_id) {
                                    if x_on_left {
                                        let h_repl = apps(
                                            constant("Eq.symm", vec![eq_level.clone()]),
                                            [
                                                alpha.clone(),
                                                rhs_expr.clone(),
                                                Expr::fvar(x_id.clone()),
                                                Expr::fvar(h_symm_id.clone()),
                                            ],
                                        );
                                        replace_fvar(&rec_motive_body, &h_id, &h_repl)?
                                            .abstract_fvar(&h_symm_id, 0)
                                            .map_err(|_| failure(SourceInferenceError::Scope))?
                                            .abstract_fvar(&x_id, 1)
                                            .map_err(|_| failure(SourceInferenceError::Scope))?
                                    } else {
                                        rec_motive_body
                                            .abstract_fvar(&h_id, 0)
                                            .map_err(|_| failure(SourceInferenceError::Scope))?
                                            .abstract_fvar(&x_id, 1)
                                            .map_err(|_| failure(SourceInferenceError::Scope))?
                                    }
                                } else {
                                    rec_motive_body
                                        .abstract_fvar(&x_id, 1)
                                        .map_err(|_| failure(SourceInferenceError::Scope))?
                                };
                                let eq_motive_binder_ty = apps(
                                    constant("Eq", vec![eq_level.clone()]),
                                    [
                                        alpha.clone(),
                                        rhs_expr.clone(),
                                        Expr::bvar(0)
                                            .map_err(|_| failure(SourceInferenceError::Scope))?,
                                    ],
                                );
                                let rec_motive = Expr::lam(
                                    x_decl_name,
                                    x_decl_ty,
                                    Expr::lam(
                                        Name::anonymous(),
                                        eq_motive_binder_ty,
                                        rec_motive_abs,
                                        BinderInfo::Default,
                                    ),
                                    BinderInfo::Default,
                                );
                                // `Eq.rec.{0, u} α rhs rec_motive closed_body x (h or h.symm)`
                                let eq_arg = if x_on_left {
                                    apps(
                                        constant("Eq.symm", vec![eq_level.clone()]),
                                        [
                                            alpha.clone(),
                                            Expr::fvar(x_id.clone()),
                                            rhs_expr.clone(),
                                            Expr::fvar(h_id),
                                        ],
                                    )
                                } else {
                                    Expr::fvar(h_id)
                                };
                                let mut transported = apps(
                                    constant("Eq.rec", vec![Level::zero(), eq_level]),
                                    [
                                        alpha,
                                        rhs_expr,
                                        rec_motive,
                                        closed_body,
                                        Expr::fvar(x_id),
                                        eq_arg,
                                    ],
                                );
                                for d in &dep_orig_decls {
                                    transported = Expr::app(transported, Expr::fvar(d.id.clone()));
                                }
                                Ok(transported)
                            }));

                            lctx = next_lctx;
                            goal = next_goal;
                            changed = true;
                            break;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }

        // Lift every local after `motive_index` into the `case{k}` type!
        let remaining_decls: Vec<LocalDecl> = lctx.decls()[motive_index + 1..].to_vec();
        let mut case_type = goal;
        for d in remaining_decls.iter().rev() {
            let abs = case_type
                .abstract_fvar(&d.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            case_type = if let Some(val) = &d.value {
                Expr::let_e(
                    d.user_name.clone(),
                    d.type_.clone(),
                    val.clone(),
                    abs,
                    false,
                )
            } else {
                Expr::forall_e(d.user_name.clone(), d.type_.clone(), abs, d.binder_info)
            };
        }
        let case_id = FVarId(self.fresh_name()?);
        let mut proof = Expr::fvar(case_id.clone());
        for d in &remaining_decls {
            if d.value.is_none() {
                proof = Expr::app(proof, Expr::fvar(d.id.clone()));
            }
        }
        for wrapper in wrappers.into_iter().rev() {
            proof = wrapper(proof)?;
        }
        self.txn.lctx = saved_lctx;
        Ok((case_type, case_id, proof))
    }

    /// Transport `inner : motive_prefix rhs` back to `motive_prefix lhs`.
    /// Eq.mpr takes propositions here (Sort 0), while congrArg maps into
    /// Prop itself, a member of Sort 1 (FunInd.lean:550-570).
    fn wrap_motive_last_arg_eq(
        &mut self,
        motive_prefix: &Expr,
        eq_proof: &Expr,
        inner: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let eq_ty = self
            .known_type(eq_proof)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let Some((u, alpha, lhs, rhs)) = equality_target(&eq_ty) else {
            return Err(error(TacticError::UnsupportedEliminator));
        };
        let congr = apps(
            constant("congrArg", vec![u, Level::one()]),
            [
                alpha,
                Expr::sort(Level::zero()),
                lhs.clone(),
                rhs.clone(),
                motive_prefix.clone(),
                eq_proof.clone(),
            ],
        );
        Ok(apps(
            constant("Eq.mpr", vec![Level::zero()]),
            [
                Expr::app(motive_prefix.clone(), lhs),
                Expr::app(motive_prefix.clone(), rhs),
                congr,
                inner,
            ],
        ))
    }

    /// If `goal` is `m_fn m_arg` and `m_arg` reduces through `LetE`, beta, declared matchers,
    /// or iota-reducible recursors to expose `expected_head` (`ite`/`dite`/`cond`), replace
    /// `m_arg` with that defeq reduction — stopping BEFORE unfolding `expected_head` itself!
    fn align_unfolding_goal_head(
        &mut self,
        goal: &Expr,
        expected_head: &Name,
    ) -> Result<Expr, NatDefinitionElabError> {
        let Some((m_fn, mut cur)) = split_goal_last_arg(goal) else {
            return Ok(goal.clone());
        };
        for _ in 0..32 {
            self.tick()?;
            cur = strip_mdata(&cur).clone();
            if let ExprNode::LetE { value, body, .. } = cur.node() {
                cur = self.substitute(body, value)?;
                continue;
            }
            let (h, args) = spine(&cur);
            if matches!(h.node(), ExprNode::Const { name, .. } if name == expected_head) {
                return Ok(Expr::app(m_fn, cur));
            }
            if matches!(h.node(), ExprNode::Lam { .. }) && !args.is_empty() {
                let mut next = h.clone();
                for a in args {
                    next = self.beta_apply_one(next, a)?;
                }
                cur = next;
                continue;
            }
            if let ExprNode::Const { name, levels } = h.node() {
                if crate::source::matcher::journal::find(&self.txn.env, name)?.is_some()
                    && let Some(ConstantInfo::Defn(mdef)) = self.txn.env.find(name).cloned()
                    && mdef.base.level_params.len() == levels.len()
                {
                    let mut next =
                        self.instantiate_params(&mdef.value, &mdef.base.level_params, levels)?;
                    for a in args {
                        next = self.beta_apply_one(next, a)?;
                    }
                    cur = next;
                    continue;
                }
                // Try one iota step on `I.casesOn`/`I.recOn`/`I.rec` without unfolding `ite`/`dite`.
                if let Some((major_pos, _)) = self.rec_or_cases_on_positions(name, args.len()) {
                    let major = self.whnf_with_transparency(
                        &args[major_pos],
                        UnificationTransparency::Abbreviations,
                        false,
                    )?;
                    let (mh, margs) = spine(&major);
                    if let ExprNode::Const {
                        name: ctor_name, ..
                    } = mh.node()
                        && let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(ctor_name)
                        && let Some(ConstantInfo::Rec(rec)) =
                            self.txn.env.find(&Name::str(name.parent(), "rec"))
                    {
                        let np = rec.num_params as usize;
                        let ni = rec.num_indices as usize;
                        let nr = rec.num_minors as usize;
                        let base_arity = np + 1 + ni + 1 + nr;
                        let is_rec = matches!(name.leaf_view(), LeafView::Str("rec"));
                        let minor_idx = ctor.cidx as usize;
                        let minor = if is_rec {
                            &args[np + 1 + minor_idx]
                        } else {
                            &args[np + 1 + ni + 1 + minor_idx]
                        };
                        let fields = &margs[ctor.num_params as usize..];
                        if !is_rec && fields.len() == ctor.num_fields as usize {
                            let mut next = minor.clone();
                            for f in fields {
                                next = self.beta_apply_one(next, f.clone())?;
                            }
                            for ex in &args[base_arity..] {
                                next = self.beta_apply_one(next, ex.clone())?;
                            }
                            cur = next;
                            continue;
                        }
                    }
                }
            }
            break;
        }
        Ok(goal.clone())
    }

    #[allow(clippy::too_many_arguments)]
    fn ite_branch_eq_proof(
        &mut self,
        m_arg: &Expr,
        alpha: &Expr,
        _c: &Expr,
        _d: &Expr,
        h_fvar: &Expr,
        positive: bool,
        is_dite: bool,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let (head, args) = spine(m_arg);
        let expected_head = if is_dite {
            Name::from_components(["dite"])
        } else {
            Name::from_components(["ite"])
        };
        if !matches!(head.node(), ExprNode::Const { name, .. } if *name == expected_head)
            || args.len() != 5
        {
            return Ok(None);
        }
        let Some(u) = self.sort_level_of_type(alpha)? else {
            return Ok(None);
        };
        let lemma_name = match (is_dite, positive) {
            (false, true) => "if_pos",
            (false, false) => "if_neg",
            (true, true) => "dif_pos",
            (true, false) => "dif_neg",
        };
        let lemma = Name::from_components([lemma_name]);
        if !self.txn.env.contains(&lemma) {
            return Ok(None);
        }
        // `if_pos`/`dif_pos` take `{c} {h : Decidable c} (hc) {α} {t} {e}`.
        let eq_proof = apps(
            Expr::const_(lemma, vec![u]),
            [
                args[1].clone(),
                args[2].clone(),
                h_fvar.clone(),
                args[0].clone(),
                args[3].clone(),
                args[4].clone(),
            ],
        );
        let new_rhs = if is_dite {
            let branch_fn = if positive { &args[3] } else { &args[4] };
            self.beta_apply_one(branch_fn.clone(), h_fvar.clone())?
        } else if positive {
            args[3].clone()
        } else {
            args[4].clone()
        };
        Ok(Some((eq_proof, new_rhs)))
    }

    fn cond_branch_eq_proof(
        &mut self,
        m_arg: &Expr,
        h_fvar: &Expr,
        is_true: bool,
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let (head, args) = spine(m_arg);
        if !matches!(head.node(), ExprNode::Const { name, .. } if *name == Name::from_components(["cond"]))
            || args.len() != 4
        {
            return Ok(None);
        }
        let Some(u) = self.sort_level_of_type(&args[0])? else {
            return Ok(None);
        };
        let b_id = FVarId(self.fresh_name()?);
        let cond_fn = Expr::lam(
            Name::from_components(["b"]),
            constant("Bool", Vec::new()),
            apps(
                constant("cond", vec![u.clone()]),
                [
                    args[0].clone(),
                    Expr::bvar(0).map_err(|_| failure(SourceInferenceError::Scope))?,
                    args[2].clone(),
                    args[3].clone(),
                ],
            ),
            BinderInfo::Default,
        );
        let _ = b_id;
        let eq_proof = apps(
            constant("congrArg", vec![Level::one(), u]),
            [
                constant("Bool", Vec::new()),
                args[0].clone(),
                args[1].clone(),
                constant(if is_true { "Bool.true" } else { "Bool.false" }, Vec::new()),
                cond_fn,
                h_fvar.clone(),
            ],
        );
        let new_rhs = if is_true {
            args[2].clone()
        } else {
            args[3].clone()
        };
        Ok(Some((eq_proof, new_rhs)))
    }

    fn fun_ind_is_prop(&mut self, ty: &Expr) -> Result<bool, NatDefinitionElabError> {
        let Some(sort) = self.known_type(ty)? else {
            return Ok(false);
        };
        let sort = self.whnf(&sort)?;
        Ok(matches!(sort.node(), ExprNode::Sort { level } if level.normalize().is_zero()))
    }

    fn beta_apply_one(&mut self, f: Expr, a: Expr) -> Result<Expr, NatDefinitionElabError> {
        match strip_mdata(&f).node() {
            ExprNode::Lam { body, .. } => self.substitute(body, &a),
            _ => Ok(Expr::app(f, a)),
        }
    }

    fn close_lambda_decls(
        &self,
        decls: &[LocalDecl],
        mut body: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        for d in decls.iter().rev() {
            body = Expr::lam(
                d.user_name.clone(),
                d.type_.clone(),
                body.abstract_fvar(&d.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                d.binder_info,
            );
        }
        Ok(body)
    }

    fn close_masked_lambda_decls(
        &self,
        decls: &[LocalDecl],
        mut body: Expr,
    ) -> Result<(Vec<bool>, Expr), NatDefinitionElabError> {
        let mut mask = vec![false; decls.len()];
        for i in (0..decls.len()).rev() {
            let d = &decls[i];
            if d.value.is_none() && mentions_fvar(&body, &d.id) {
                body = Expr::lam(
                    d.user_name.clone(),
                    d.type_.clone(),
                    body.abstract_fvar(&d.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    d.binder_info,
                );
                mask[i] = true;
            }
        }
        Ok((mask, body))
    }
}
