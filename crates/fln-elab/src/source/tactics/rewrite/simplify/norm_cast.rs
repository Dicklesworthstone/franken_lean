//! `norm_cast` tactic (`Lean/Elab/Tactic/NormCast.lean` + `Init/Tactics.lean:1631`).
//!
//! Normalizes coercions (casts) in a goal target, selected hypotheses, or `at *`:
//! 1. Pre-processes non-`Nat` numerals `(n : α)` into `(Nat.cast n : α)` when provably
//!    equal using `_norm_cast_down`.
//! 2. Moves casts upward and eliminates them using `_norm_cast_up` (discharging side
//!    conditions from local assumptions, matching `Lean.Elab.Tactic.NormCast.prove`)
//!    interleaved with `splittingProcedure` for mixed-cast binary operators.
//! 3. Squashes nested/reducible casts using `_norm_cast_squash` + `reduceCtorEq`.
//! 4. Finishes with `try trivial` (`norm_cast0 $cfg $[$loc]? <;> try trivial`).
//!
//! Every step produces an ordinary kernel-checked equality proof (`Eq.rec` / `Eq.refl`).
use super::simproc::{NatSimproc, NatSimprocs};
use super::*;
use crate::delaborator_tags::coercions::{self, CoeFnInfo};
use fln_core::expr::{BinderInfo, Expr, ExprNode, FVarId, Literal, NatLit};
use fln_core::level::{Level, LevelView};
use fln_core::name::Name;
use std::collections::{BTreeMap, HashSet};

const MAX_NUMERAL_STEPS: usize = 128;
const MAX_SPLIT_ROUNDS: usize = 16;

fn peel_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

fn spine_owned(expr: &Expr) -> (Expr, Vec<Expr>) {
    let mut head = expr;
    let mut args = Vec::new();
    loop {
        head = peel_mdata(head);
        if let ExprNode::App { f, a } = head.node() {
            args.push(a.clone());
            head = f;
        } else {
            break;
        }
    }
    args.reverse();
    (head.clone(), args)
}

/// Mirrors `Lean.Elab.Tactic.NormCast.isNumeral?`.
fn is_numeral(expr: &Expr) -> Option<(Expr, NatLit)> {
    let inner = peel_mdata(expr);
    if let ExprNode::Const { name, .. } = inner.node()
        && *name == Name::from_components(["Nat", "zero"])
    {
        return Some((
            Expr::const_(Name::from_components(["Nat"]), Vec::new()),
            NatLit::from_u64(0),
        ));
    }
    let (head, args) = spine_owned(inner);
    if let ExprNode::Const { name, .. } = head.node()
        && *name == Name::from_components(["OfNat", "ofNat"])
        && args.len() == 3
        && let ExprNode::Lit {
            literal: Literal::Nat(n),
        } = peel_mdata(&args[1]).node()
    {
        return Some((args[0].clone(), n.clone()));
    }
    None
}

/// Mirrors `Lean.Elab.Tactic.NormCast.isCoeOf?`.
fn is_coe_of(coes: &BTreeMap<Name, CoeFnInfo>, expr: &Expr) -> Option<Expr> {
    let (head, args) = spine_owned(expr);
    if let ExprNode::Const { name, .. } = head.node()
        && let Some(info) = coes.get(name)
        && args.len() == info.num_args as usize
    {
        return Some(args[info.coercee as usize].clone());
    }
    None
}

fn nat_to_expr(n: &NatLit) -> Expr {
    let nat = Expr::const_(Name::from_components(["Nat"]), Vec::new());
    let lit = Expr::lit(Literal::Nat(n.clone()));
    let inst = Expr::app(
        Expr::const_(Name::from_components(["instOfNatNat"]), Vec::new()),
        lit.clone(),
    );
    Expr::app(
        Expr::app(
            Expr::app(
                Expr::const_(
                    Name::from_components(["OfNat", "ofNat"]),
                    vec![Level::zero()],
                ),
                nat,
            ),
            lit,
        ),
        inst,
    )
}

type NormCastRuleSets = (
    Vec<SimpRule<'static>>,
    Vec<SimpRule<'static>>,
    Vec<SimpRule<'static>>,
);

impl Context {
    fn load_norm_cast_rules(&self) -> Result<NormCastRuleSets, NatDefinitionElabError> {
        let up_set = Name::from_components([scope::simp::norm_cast::NORM_CAST_UP_SET]);
        let down_set = Name::from_components([scope::simp::norm_cast::NORM_CAST_DOWN_SET]);
        let squash_set = Name::from_components([scope::simp::norm_cast::NORM_CAST_SQUASH_SET]);
        let up_entries = scope::simp::named::read(&self.txn.env, &self.source_scope, &up_set)
            .map_err(|e| failure(SourceInferenceError::SimpSet(e)))?;
        let down_entries = scope::simp::named::read(&self.txn.env, &self.source_scope, &down_set)
            .map_err(|e| failure(SourceInferenceError::SimpSet(e)))?;
        let squash_entries =
            scope::simp::named::read(&self.txn.env, &self.source_scope, &squash_set)
                .map_err(|e| failure(SourceInferenceError::SimpSet(e)))?;

        let mut up_rules: Vec<SimpRule<'static>> = up_entries
            .into_iter()
            .map(|entry| SimpRule::Global(entry.rule))
            .collect();
        up_rules.push(SimpRule::LocalAssumption);

        let down_rules: Vec<SimpRule<'static>> = down_entries
            .into_iter()
            .map(|entry| SimpRule::Global(entry.rule))
            .collect();

        let mut squash_rules: Vec<SimpRule<'static>> = squash_entries
            .into_iter()
            .map(|entry| SimpRule::Global(entry.rule))
            .collect();
        let mut ctor_simproc = NatSimprocs::default();
        ctor_simproc.insert(NatSimproc::CtorEq);
        squash_rules.push(SimpRule::Simprocs(ctor_simproc));
        Ok((up_rules, down_rules, squash_rules))
    }

    fn norm_cast_derive_default(
        &mut self,
        expr: &Expr,
    ) -> Result<(Expr, Option<Expr>), NatDefinitionElabError> {
        let (up_rules, down_rules, squash_rules) = self.load_norm_cast_rules()?;
        let simp_cfg = SimpConfig {
            fail_if_unchanged: false,
            ..Default::default()
        };
        self.with_simp_config(simp_cfg, |ctx| {
            ctx.norm_cast_derive(expr, &up_rules, &down_rules, &squash_rules)
        })
    }

    /// Entrypoint for `Lean.modCast`: `mod_cast e` (`Init/Notation.lean:621`,
    /// `Lean/Elab/Tactic/NormCast.lean:218`).
    pub(in crate::source) fn mod_cast(
        &mut self,
        args: &[Syntax],
        expected: Option<&Expr>,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.mod_cast_now(args, expected.cloned(), true)
    }

    pub(in crate::source) fn mod_cast_now(
        &mut self,
        args: &[Syntax],
        expected: Option<Expr>,
        allow_postpone: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        let [keyword, body] = args else {
            return Err(failure(SourceInferenceError::Scope));
        };
        expect_atom(keyword, "mod_cast", "mod_cast keyword")?;
        self.require_declared_tactic(&["Lean", "modCast"])?;
        let expected = match expected {
            Some(expected) => self.instantiate(&expected)?,
            None => {
                let sort = self.type_expected()?;
                self.hole(sort)?
            }
        };
        if allow_postpone && expected.has_expr_mvar() {
            let hole = self.hole(expected.clone())?;
            self.postponed_substs.push(subst::PostponedSubst::mod_cast(
                hole.clone(),
                expected.clone(),
                args.to_vec(),
                self.txn.lctx.clone(),
                self.txn.options.clone(),
            ));
            return Ok(Typed {
                value: hole,
                type_: expected,
            });
        }
        let (expected_norm, expected_eq) = self.norm_cast_derive_default(&expected)?;
        let snapshot = Box::new(self.clone());
        let term = match self.term(body, Some(expected_norm.clone())) {
            Ok(term) => term,
            Err(problem) if super::super::backtrack::recoverable(&problem) => {
                let spent = self.txn.budget.heartbeats_consumed;
                *self = (*snapshot).clone();
                self.txn.budget.heartbeats_consumed = spent;
                self.term(body, None)?
            }
            Err(problem) => return Err(problem),
        };
        self.resolve_instances(false)?;
        self.flush(false)?;
        let e_ty = self.instantiate(&term.type_)?;
        if allow_postpone && e_ty.has_expr_mvar() {
            let spent = self.txn.budget.heartbeats_consumed;
            *self = *snapshot;
            self.txn.budget.heartbeats_consumed = spent;
            let hole = self.hole(expected.clone())?;
            self.postponed_substs.push(subst::PostponedSubst::mod_cast(
                hole.clone(),
                expected.clone(),
                args.to_vec(),
                self.txn.lctx.clone(),
                self.txn.options.clone(),
            ));
            return Ok(Typed {
                value: hole,
                type_: expected,
            });
        }
        let (e_ty_norm, e_ty_eq) = self.norm_cast_derive_default(&e_ty)?;
        self.constrain_type(&e_ty_norm, &expected_norm)?;
        self.flush(false)?;
        let mut val = self.instantiate(&term.value)?;
        let e_ty = self.instantiate(&e_ty)?;
        let e_ty_norm = self.instantiate(&e_ty_norm)?;
        let expected = self.instantiate(&expected)?;
        let expected_norm = self.instantiate(&expected_norm)?;
        if let Some(eq1) = e_ty_eq {
            let eq1 = self.instantiate(&eq1)?;
            val = self.prop_eq_mp(&e_ty, &e_ty_norm, eq1, val)?;
        }
        if let Some(eq2) = expected_eq {
            let eq2 = self.instantiate(&eq2)?;
            val = self.prop_eq_mpr(&expected, &expected_norm, eq2, val)?;
        }
        Ok(Typed {
            value: val,
            type_: expected,
        })
    }

    /// Entrypoint for `Tactic.tacticRw_mod_cast___`:
    /// `rw_mod_cast optConfig rwRuleSeq (location)?` (`Init/TacticsExtra.lean:81`).
    pub(in crate::source) fn rw_mod_cast_proof_goal<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        initial: ProofGoal,
        args: &'a [Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [keyword, config, sequence, location] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, "rw_mod_cast", "rw_mod_cast keyword")?;
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "tacticRw_mod_cast___"])?;
        let occs = self.rewrite_config(config)?;
        let rules = self.rewrite_rule_sequence_with_occs(sequence, occs)?;
        let (up_rules, down_rules, squash_rules) = self.load_norm_cast_rules()?;
        let simp_cfg = SimpConfig {
            fail_if_unchanged: false,
            ..Default::default()
        };

        let mut goal = initial;
        let mut iter = rules.into_iter().peekable();
        while let Some(rule) = iter.next() {
            self.tick()?;
            // Mirror `(norm_cast at *; rw $cfg [$rule] $[$loc]?)`.
            goal = self.with_simp_config(simp_cfg, |ctx| {
                let mut g =
                    ctx.norm_cast_target(proof, goal, &up_rules, &down_rules, &squash_rules)?;
                let hyp_ids = ctx.norm_cast_nondep_prop_hyps(&g)?;
                for hyp_id in hyp_ids {
                    ctx.tick()?;
                    g = ctx.norm_cast_hypothesis(
                        proof,
                        g,
                        &hyp_id,
                        &up_rules,
                        &down_rules,
                        &squash_rules,
                    )?;
                }
                Ok(g)
            })?;
            self.txn.lctx = goal.lctx.clone();
            let snapshot = Box::new(self.clone());
            match self.trivial_proof_goal(goal.clone()) {
                Ok(()) => return Err(no_goals(Some(rule.syntax))),
                Err(problem) if super::super::backtrack::recoverable(&problem) => {
                    let spent = self.txn.budget.heartbeats_consumed;
                    *self = *snapshot;
                    self.txn.budget.heartbeats_consumed = spent;
                }
                Err(problem) => return Err(problem),
            }
            goal = self.rewrite_single_rule_at_location(proof, goal, rule, location)?;
            self.txn.lctx = goal.lctx.clone();
            if self.rewrite_reflexivity(&goal)? {
                if let Some(next_rule) = iter.peek() {
                    if let Some(Work::Goal(next_goal)) = proof.work.last().cloned() {
                        proof.work.pop();
                        goal = next_goal;
                        continue;
                    }
                    return Err(no_goals(Some(next_rule.syntax)));
                }
                return Ok(());
            }
        }
        proof.work.push(Work::Goal(goal));
        Ok(())
    }

    /// Entrypoint for `Tactic.tacticNorm_cast__`: `norm_cast optConfig (location)?`.
    pub(in crate::source) fn norm_cast_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        initial: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        let [keyword, config, location] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, "norm_cast", "norm_cast keyword")?;
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "tacticNorm_cast__"])?;
        self.txn.lctx = initial.lctx.clone();
        let mut simp_cfg = self.simp_config(config, false)?;
        simp_cfg.fail_if_unchanged = false;
        let locations = self.rewrite_locations(location)?;
        let (up_rules, down_rules, squash_rules) = self.load_norm_cast_rules()?;

        let goal = self.with_simp_config(simp_cfg, |ctx| {
            let mut goal = initial;
            match locations {
                None => {
                    goal =
                        ctx.norm_cast_target(proof, goal, &up_rules, &down_rules, &squash_rules)?;
                }
                Some(locs) if locs.all => {
                    goal =
                        ctx.norm_cast_target(proof, goal, &up_rules, &down_rules, &squash_rules)?;
                    let hyp_ids = ctx.norm_cast_nondep_prop_hyps(&goal)?;
                    for hyp_id in hyp_ids {
                        ctx.tick()?;
                        goal = ctx.norm_cast_hypothesis(
                            proof,
                            goal,
                            &hyp_id,
                            &up_rules,
                            &down_rules,
                            &squash_rules,
                        )?;
                    }
                }
                Some(locs) => {
                    if locs.target {
                        goal = ctx.norm_cast_target(
                            proof,
                            goal,
                            &up_rules,
                            &down_rules,
                            &squash_rules,
                        )?;
                    }
                    for name in &locs.hypotheses {
                        ctx.tick()?;
                        let hyp_id = goal
                            .lctx
                            .find_by_user_name(name)
                            .ok_or_else(|| error(TacticError::RewriteLocation))?
                            .id
                            .clone();
                        goal = ctx.norm_cast_hypothesis(
                            proof,
                            goal,
                            &hyp_id,
                            &up_rules,
                            &down_rules,
                            &squash_rules,
                        )?;
                    }
                }
            }
            Ok(goal)
        })?;

        // `norm_cast` is `norm_cast0 $cfg $[$loc]? <;> try trivial`.
        self.txn.lctx = goal.lctx.clone();
        let snapshot = Box::new(self.clone());
        match self.trivial_proof_goal(goal.clone()) {
            Ok(()) => Ok(()),
            Err(problem) if super::super::backtrack::recoverable(&problem) => {
                let spent = self.txn.budget.heartbeats_consumed;
                *self = *snapshot;
                self.txn.budget.heartbeats_consumed = spent;
                proof.work.push(Work::Goal(goal));
                Ok(())
            }
            Err(problem) => Err(problem),
        }
    }

    fn norm_cast_nondep_prop_hyps(
        &mut self,
        goal: &ProofGoal,
    ) -> Result<Vec<FVarId>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let mut candidates: Vec<LocalDecl> = Vec::new();
        for local in goal.lctx.decls() {
            self.tick()?;
            if self.is_matrix_hypothesis(local) || local.user_name.is_anonymous() {
                continue;
            }
            let mut reads = self.elimination_reads(&local.type_)?;
            if let Some(value) = &local.value {
                reads.extend(self.elimination_reads(value)?);
            }
            candidates.retain(|candidate| !reads.contains(&candidate.id));
            if local.value.is_none() && self.is_proposition_type(&local.type_)? {
                candidates.push(local.clone());
            }
        }
        let reads = self.elimination_reads(&goal.target)?;
        candidates.retain(|candidate| !reads.contains(&candidate.id));
        Ok(candidates.into_iter().map(|local| local.id).collect())
    }

    fn is_proposition_type(&mut self, ty: &Expr) -> Result<bool, NatDefinitionElabError> {
        let Some(sort) = self.known_type(ty)? else {
            return Ok(false);
        };
        let sort = self.whnf(&sort)?;
        Ok(matches!(sort.node(), ExprNode::Sort { level } if level.is_zero()))
    }

    fn norm_cast_target(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        up_rules: &[SimpRule<'_>],
        down_rules: &[SimpRule<'_>],
        squash_rules: &[SimpRule<'_>],
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let original = self.instantiate(&goal.target)?;
        let (next_target, eq_proof) =
            self.norm_cast_derive(&original, up_rules, down_rules, squash_rules)?;
        if eq_proof.is_none() && self.rewrite_same(&original, &next_target)? {
            return Ok(goal);
        }
        let (next_hole, next_goal) = self.proof_goal(next_target.clone())?;
        let closed = match eq_proof {
            None => next_hole,
            Some(eq_proof) => self.prop_eq_mpr(&original, &next_target, eq_proof, next_hole)?,
        };
        proof.work.push(Work::Close(goal, closed));
        Ok(next_goal)
    }

    fn norm_cast_hypothesis(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        hyp_id: &FVarId,
        up_rules: &[SimpRule<'_>],
        down_rules: &[SimpRule<'_>],
        squash_rules: &[SimpRule<'_>],
    ) -> Result<ProofGoal, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let local = goal
            .lctx
            .find(hyp_id)
            .cloned()
            .ok_or_else(|| error(TacticError::RewriteLocation))?;
        let original = self.instantiate(&local.type_)?;
        let (next_type, eq_proof) =
            self.norm_cast_derive(&original, up_rules, down_rules, squash_rules)?;
        if eq_proof.is_none() && self.rewrite_same(&original, &next_type)? {
            return Ok(goal);
        }
        let fvar = Expr::fvar(local.id.clone());
        let (value, at_end) = match eq_proof {
            None => (fvar, false),
            Some(eq_proof) => (
                self.prop_eq_mp(&original, &next_type, eq_proof, fvar)?,
                true,
            ),
        };
        let replacement = Typed {
            value,
            type_: next_type,
        };
        let (next_goal, parent, closed) =
            self.replace_rewritten_hypothesis(goal, &local, replacement, at_end)?;
        proof.work.push(Work::Close(parent, closed));
        Ok(next_goal)
    }

    fn prop_eq_mp(
        &mut self,
        from: &Expr,
        to: &Expr,
        eq_proof: Expr,
        val: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let sort = self
            .known_type(from)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let sort = self.whnf(&sort)?;
        let u = match sort.node() {
            ExprNode::Sort { level } => level.clone(),
            _ => return Err(failure(SourceInferenceError::ExpectedType)),
        };
        let succ_u =
            Level::succ(u.clone()).map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        let body = Expr::bvar(0).map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        let motive = Expr::lam(
            Name::from_components(["_"]),
            Expr::sort(u.clone()),
            body,
            BinderInfo::Default,
        );
        self.equality_transport(
            &Typed {
                value: eq_proof,
                type_: equality::equation(succ_u, Expr::sort(u.clone()), from.clone(), to.clone()),
            },
            &motive,
            val,
            u,
        )
    }

    fn prop_eq_mpr(
        &mut self,
        from: &Expr,
        to: &Expr,
        eq_proof: Expr,
        val: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let sort = self
            .known_type(from)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let sort = self.whnf(&sort)?;
        let u = match sort.node() {
            ExprNode::Sort { level } => level.clone(),
            _ => return Err(failure(SourceInferenceError::ExpectedType)),
        };
        let succ_u =
            Level::succ(u.clone()).map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
        let sym = self.symmetric_equality(&succ_u, &Expr::sort(u.clone()), from, to, eq_proof)?;
        self.prop_eq_mp(to, from, sym, val)
    }

    fn chain_eq_proof(
        &mut self,
        original: &Expr,
        middle: &Expr,
        next: &Expr,
        first: Option<Expr>,
        second: Option<Expr>,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        match (first, second) {
            (None, None) => Ok(None),
            (Some(p), None) => Ok(Some(p)),
            (None, Some(q)) => Ok(Some(q)),
            (Some(p), Some(q)) => {
                let alpha = self
                    .known_type(original)?
                    .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                let alpha = self.instantiate(&alpha)?;
                let sort = self
                    .known_type(&alpha)?
                    .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                let level = self.sort_level(&Typed {
                    value: alpha.clone(),
                    type_: sort,
                })?;
                let combined =
                    self.conv_eq_trans(&level, &alpha, [original, middle, next], p, q)?;
                Ok(Some(combined))
            }
        }
    }

    /// Mirrors `Lean.Elab.Tactic.NormCast.derive`.
    fn norm_cast_derive(
        &mut self,
        expr: &Expr,
        up_rules: &[SimpRule<'_>],
        down_rules: &[SimpRule<'_>],
        squash_rules: &[SimpRule<'_>],
    ) -> Result<(Expr, Option<Expr>), NatDefinitionElabError> {
        let original = self.instantiate(expr)?;
        // Step 1: pre-processing of non-Nat numerals `(n : α) -> (Nat.cast n : α)`.
        let (mut current, mut proof) = self.norm_cast_preprocess_numerals(&original, down_rules)?;

        // Step 2: casts are moved upward, split, and eliminated.
        for _ in 0..MAX_SPLIT_ROUNDS {
            self.tick()?;
            let before_up = current.clone();
            let (after_up, step_up) = self.simp_expression_with_rules(up_rules, &current)?;
            proof = self.chain_eq_proof(&original, &before_up, &after_up, proof, step_up)?;
            current = after_up;

            let before_split = current.clone();
            let Some((after_split, step_split)) =
                self.norm_cast_splitting_pass(&current, down_rules)?
            else {
                break;
            };
            proof = self.chain_eq_proof(
                &original,
                &before_split,
                &after_split,
                proof,
                Some(step_split),
            )?;
            current = after_split;
        }

        // Step 3: casts are squashed (`normCastExt.squash` + `reduceCtorEq`).
        let before_squash = current.clone();
        let (after_squash, step_squash) =
            self.simp_expression_with_rules(squash_rules, &current)?;
        proof =
            self.chain_eq_proof(&original, &before_squash, &after_squash, proof, step_squash)?;
        Ok((after_squash, proof))
    }

    /// Mirrors `Lean.Elab.Tactic.NormCast.proveEqUsingDown`.
    fn prove_eq_using_down(
        &mut self,
        down_rules: &[SimpRule<'_>],
        a: &Expr,
        b: &Expr,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        let mut trial = self.rewrite_trial();
        let result = (|| -> Result<Option<Typed>, NatDefinitionElabError> {
            let (a_simp, a_proof) = trial.simp_expression_with_rules(down_rules, a)?;
            let (b_simp, b_proof) = trial.simp_expression_with_rules(down_rules, b)?;
            if !trial.proof_types_match_default(&a_simp, &b_simp)? {
                return Ok(None);
            }
            let alpha = trial
                .known_type(a)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            let alpha = trial.instantiate(&alpha)?;
            let sort = trial
                .known_type(&alpha)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            let level = trial.sort_level(&Typed {
                value: alpha.clone(),
                type_: sort,
            })?;
            let b_symm = match b_proof {
                Some(pb) => Some(trial.symmetric_equality(&level, &alpha, b, &b_simp, pb)?),
                None => None,
            };
            let eq_proof = match (a_proof, b_symm) {
                (Some(pa), Some(pbs)) => {
                    trial.conv_eq_trans(&level, &alpha, [a, &a_simp, b], pa, pbs)?
                }
                (Some(pa), None) => pa,
                (None, Some(pbs)) => pbs,
                (None, None) => Expr::app(
                    Expr::app(
                        Expr::const_(Name::from_components(["Eq", "refl"]), vec![level.clone()]),
                        alpha.clone(),
                    ),
                    a.clone(),
                ),
            };
            let eq_proof = trial.instantiate(&eq_proof)?;
            let eq_ty = equality::equation(level, alpha, a.clone(), b.clone());
            Ok(Some(Typed {
                value: eq_proof,
                type_: eq_ty,
            }))
        })();
        self.charge_rewrite_trial(&trial);
        match result {
            Ok(found) => Ok(found),
            Err(problem) if super::super::backtrack::recoverable(&problem) => Ok(None),
            Err(problem) => Err(problem),
        }
    }

    /// Synthesize `@Nat.cast alpha ?inst (OfNat.ofNat Nat n (instOfNatNat n))`.
    fn mk_nat_cast_numeral(
        &mut self,
        alpha: &Expr,
        n: &NatLit,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let nat_cast_name = Name::from_components(["Nat", "cast"]);
        let nat_cast_class = Name::from_components(["NatCast"]);
        let of_nat_name = Name::from_components(["OfNat", "ofNat"]);
        let inst_of_nat_nat = Name::from_components(["instOfNatNat"]);
        if !self.txn.env.contains(&nat_cast_name)
            || !self.txn.env.contains(&nat_cast_class)
            || !self.txn.env.contains(&of_nat_name)
            || !self.txn.env.contains(&inst_of_nat_nat)
        {
            return Ok(None);
        }
        let mut trial = self.rewrite_trial();
        let built = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
            let alpha_whnf = trial.whnf(alpha)?;
            if matches!(
                alpha_whnf.node(),
                ExprNode::Const { name, .. } if *name == Name::from_components(["Nat"])
            ) {
                return Ok(None);
            }
            let Some(sort) = trial.known_type(alpha)? else {
                return Ok(None);
            };
            let level = trial.sort_level(&Typed {
                value: alpha.clone(),
                type_: sort,
            })?;
            let LevelView::Succ(u) = level.view() else {
                return Ok(None);
            };
            let u = u.clone();
            let class_ty = Expr::app(Expr::const_(nat_cast_class, vec![u.clone()]), alpha.clone());
            let inst_mvar = trial.instance_hole(class_ty)?;
            trial.resolve_instances(false)?;
            trial.flush(false)?;
            let inst_val = trial.instantiate(&inst_mvar)?;
            if inst_val.has_expr_mvar() || inst_val.has_level_mvar() {
                return Ok(None);
            }
            let nat_num = nat_to_expr(n);
            let expr = Expr::app(
                Expr::app(
                    Expr::app(Expr::const_(nat_cast_name, vec![u]), alpha.clone()),
                    inst_val,
                ),
                nat_num,
            );
            Ok(Some(expr))
        })();
        self.charge_rewrite_trial(&trial);
        match built {
            Ok(found) => Ok(found),
            Err(problem) if super::super::backtrack::recoverable(&problem) => Ok(None),
            Err(problem) => Err(problem),
        }
    }

    /// Synthesize `@OfNat.ofNat alpha n ?inst` (or `nat_to_expr(n)` if `alpha == Nat`).
    fn mk_numeral_of_type(
        &mut self,
        alpha: &Expr,
        n: &NatLit,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let of_nat_name = Name::from_components(["OfNat", "ofNat"]);
        let of_nat_class = Name::from_components(["OfNat"]);
        if !self.txn.env.contains(&of_nat_name) || !self.txn.env.contains(&of_nat_class) {
            return Ok(None);
        }
        let mut trial = self.rewrite_trial();
        let built = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
            let alpha_whnf = trial.whnf(alpha)?;
            if matches!(
                alpha_whnf.node(),
                ExprNode::Const { name, .. } if *name == Name::from_components(["Nat"])
            ) && trial
                .txn
                .env
                .contains(&Name::from_components(["instOfNatNat"]))
            {
                return Ok(Some(nat_to_expr(n)));
            }
            let Some(sort) = trial.known_type(alpha)? else {
                return Ok(None);
            };
            let level = trial.sort_level(&Typed {
                value: alpha.clone(),
                type_: sort,
            })?;
            let LevelView::Succ(u) = level.view() else {
                return Ok(None);
            };
            let u = u.clone();
            let lit = Expr::lit(Literal::Nat(n.clone()));
            let class_ty = Expr::app(
                Expr::app(Expr::const_(of_nat_class, vec![u.clone()]), alpha.clone()),
                lit.clone(),
            );
            let inst_mvar = trial.instance_hole(class_ty)?;
            trial.resolve_instances(false)?;
            trial.flush(false)?;
            let inst_val = trial.instantiate(&inst_mvar)?;
            if inst_val.has_expr_mvar() || inst_val.has_level_mvar() {
                return Ok(None);
            }
            Ok(Some(Expr::app(
                Expr::app(
                    Expr::app(Expr::const_(of_nat_name, vec![u]), alpha.clone()),
                    lit,
                ),
                inst_val,
            )))
        })();
        self.charge_rewrite_trial(&trial);
        match built {
            Ok(found) => Ok(found),
            Err(problem) if super::super::backtrack::recoverable(&problem) => Ok(None),
            Err(problem) => Err(problem),
        }
    }

    /// Synthesize a coercion of `e` to `target_ty` (`Lean.Elab.Tactic.NormCast.mkCoe`).
    fn mk_coe_to(
        &mut self,
        e: &Expr,
        target_ty: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut trial = self.rewrite_trial();
        let built = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
            let Some(src_ty) = trial.known_type(e)? else {
                return Ok(None);
            };
            let coerced = trial.coerce_expected(
                Typed {
                    value: e.clone(),
                    type_: src_ty,
                },
                target_ty,
            )?;
            trial.resolve_instances(false)?;
            trial.flush(false)?;
            let val = trial.instantiate(&coerced.value)?;
            if val.has_expr_mvar() || val.has_level_mvar() || trial.rewrite_same(e, &val)? {
                return Ok(None);
            }
            Ok(Some(val))
        })();
        self.charge_rewrite_trial(&trial);
        match built {
            Ok(found) => Ok(found),
            Err(problem) if super::super::backtrack::recoverable(&problem) => Ok(None),
            Err(problem) => Err(problem),
        }
    }

    fn collect_non_nat_numerals(
        &mut self,
        root: &Expr,
    ) -> Result<Vec<(Expr, Expr, NatLit)>, NatDefinitionElabError> {
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        let mut pending = vec![root.clone()];
        while let Some(expr) = pending.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            if !expr.has_loose_bvars()
                && let Some((alpha, n)) = is_numeral(&expr)
                && !matches!(
                    peel_mdata(&alpha).node(),
                    ExprNode::Const { name, .. } if *name == Name::from_components(["Nat"])
                )
            {
                out.push((expr.clone(), alpha, n));
                continue;
            }
            match expr.node() {
                ExprNode::App { f, a } => {
                    pending.push(a.clone());
                    pending.push(f.clone());
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    pending.push(body.clone());
                    pending.push(binder_type.clone());
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    pending.push(body.clone());
                    pending.push(value.clone());
                    pending.push(type_.clone());
                }
                ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => {
                    pending.push(expr.clone());
                }
                _ => {}
            }
        }
        Ok(out)
    }

    /// Step 1 of `norm_cast`: rewrite non-`Nat` numerals `(n : α)` to `(Nat.cast n : α)`
    /// whenever `prove_eq_using_down` proves `(n : α) = (Nat.cast n : α)`.
    fn norm_cast_preprocess_numerals(
        &mut self,
        expr: &Expr,
        down_rules: &[SimpRule<'_>],
    ) -> Result<(Expr, Option<Expr>), NatDefinitionElabError> {
        let original = expr.clone();
        let mut current = original.clone();
        let mut proof: Option<Expr> = None;
        let mut tried: Vec<Expr> = Vec::new();
        for _ in 0..MAX_NUMERAL_STEPS {
            self.tick()?;
            let candidates = self.collect_non_nat_numerals(&current)?;
            let mut stepped = false;
            for (cand, alpha, n) in candidates {
                self.tick()?;
                let mut already = false;
                for prev in &tried {
                    if self.rewrite_same(prev, &cand)? {
                        already = true;
                        break;
                    }
                }
                if already {
                    continue;
                }
                tried.push(cand.clone());
                let Some(new_e) = self.mk_nat_cast_numeral(&alpha, &n)? else {
                    continue;
                };
                let Some(eq_typed) = self.prove_eq_using_down(down_rules, &cand, &new_e)? else {
                    continue;
                };
                let before = self.rewrite_trial();
                match self.conv_congr_arg_step(&current, eq_typed, &cand, false, false) {
                    Ok((next, step_proof)) => {
                        if self.rewrite_same(&current, &next)? {
                            self.restore_simp_trial(before);
                            continue;
                        }
                        proof = self.chain_eq_proof(
                            &original,
                            &current,
                            &next,
                            proof,
                            Some(step_proof),
                        )?;
                        current = next;
                        stepped = true;
                        break;
                    }
                    Err(problem) if super::super::backtrack::recoverable(&problem) => {
                        self.restore_simp_trial(before);
                    }
                    Err(problem) => return Err(problem),
                }
            }
            if !stepped {
                break;
            }
        }
        Ok((current, proof))
    }

    /// Mirrors `Lean.Elab.Tactic.NormCast.splittingProcedure` over subterms of `root`.
    fn norm_cast_splitting_pass(
        &mut self,
        root: &Expr,
        down_rules: &[SimpRule<'_>],
    ) -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
        let coes: BTreeMap<Name, CoeFnInfo> = coercions::read(&self.txn.env)
            .unwrap_or_default()
            .into_iter()
            .collect();
        if coes.is_empty() {
            return Ok(None);
        }
        let mut seen = HashSet::new();
        let mut pending = vec![root.clone()];
        let mut binary_apps = Vec::new();
        while let Some(expr) = pending.pop() {
            self.tick()?;
            if !seen.insert(expr.allocation_identity()) {
                continue;
            }
            if !expr.has_loose_bvars()
                && let ExprNode::App { f: op_x, a: y } = peel_mdata(&expr).node()
                && let ExprNode::App { f: op, a: x } = peel_mdata(op_x).node()
            {
                binary_apps.push((expr.clone(), op.clone(), x.clone(), y.clone()));
            }
            match expr.node() {
                ExprNode::App { f, a } => {
                    pending.push(a.clone());
                    pending.push(f.clone());
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    pending.push(body.clone());
                    pending.push(binder_type.clone());
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    pending.push(body.clone());
                    pending.push(value.clone());
                    pending.push(type_.clone());
                }
                ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => {
                    pending.push(expr.clone());
                }
                _ => {}
            }
        }
        for (app_expr, op, x, y) in binary_apps {
            self.tick()?;
            let Some(op_ty) = self.known_type(&op)? else {
                continue;
            };
            let op_ty = self.whnf(&op_ty)?;
            let ExprNode::ForallE {
                binder_type: gamma,
                body: rest,
                ..
            } = op_ty.node()
            else {
                continue;
            };
            let (gamma, rest) = (gamma.clone(), rest.clone());
            if rest.has_loose_bvar(0) {
                continue;
            }
            let rest_whnf = self.whnf(&rest)?;
            let ExprNode::ForallE {
                binder_type: gamma_prime,
                body: ret_ty,
                ..
            } = rest_whnf.node()
            else {
                continue;
            };
            if gamma_prime.has_loose_bvars() || ret_ty.has_loose_bvars() {
                continue;
            }
            let gamma_prime = gamma_prime.clone();
            let same_arg_ty = {
                let mut trial = self.rewrite_trial();
                let ok = trial.proof_types_match_default(&gamma, &gamma_prime);
                self.charge_rewrite_trial(&trial);
                match ok {
                    Ok(matched) => matched,
                    Err(problem) if super::super::backtrack::recoverable(&problem) => false,
                    Err(problem) => return Err(problem),
                }
            };
            if !same_arg_ty {
                continue;
            }
            let x_coe = is_coe_of(&coes, &x);
            let y_coe = is_coe_of(&coes, &y);
            let rewrite_arg: Option<(Expr, Typed)> = if let (Some(x_inner), Some(y_inner)) =
                (&x_coe, &y_coe)
                && let (Some(alpha), Some(beta)) =
                    (self.known_type(x_inner)?, self.known_type(y_inner)?)
            {
                let same_inner = {
                    let mut trial = self.rewrite_trial();
                    let ok = trial.proof_types_match_default(&alpha, &beta);
                    self.charge_rewrite_trial(&trial);
                    match ok {
                        Ok(matched) => matched,
                        Err(problem) if super::super::backtrack::recoverable(&problem) => false,
                        Err(problem) => return Err(problem),
                    }
                };
                if same_inner {
                    None
                } else {
                    let mut found = None;
                    if let Some(mid) = self.mk_coe_to(x_inner, &beta)?
                        && let Some(x2) = self.mk_coe_to(&mid, &gamma)?
                        && let Some(eq) = self.prove_eq_using_down(down_rules, &x, &x2)?
                    {
                        found = Some((x.clone(), eq));
                    }
                    if found.is_none()
                        && let Some(mid) = self.mk_coe_to(y_inner, &alpha)?
                        && let Some(y2) = self.mk_coe_to(&mid, &gamma)?
                        && let Some(eq) = self.prove_eq_using_down(down_rules, &y, &y2)?
                    {
                        found = Some((y.clone(), eq));
                    }
                    found
                }
            } else if let (Some(x_inner), Some((_, n))) = (&x_coe, is_numeral(&y))
                && let Some(alpha) = self.known_type(x_inner)?
            {
                if let Some(num) = self.mk_numeral_of_type(&alpha, &n)?
                    && let Some(y2) = self.mk_coe_to(&num, &gamma)?
                    && let Some(eq) = self.prove_eq_using_down(down_rules, &y, &y2)?
                {
                    Some((y.clone(), eq))
                } else {
                    None
                }
            } else if let (Some((_, n)), Some(y_inner)) = (is_numeral(&x), &y_coe)
                && let Some(beta) = self.known_type(y_inner)?
            {
                if let Some(num) = self.mk_numeral_of_type(&beta, &n)?
                    && let Some(x2) = self.mk_coe_to(&num, &gamma)?
                    && let Some(eq) = self.prove_eq_using_down(down_rules, &x, &x2)?
                {
                    Some((x.clone(), eq))
                } else {
                    None
                }
            } else {
                None
            };
            let Some((arg_occ, arg_eq)) = rewrite_arg else {
                continue;
            };
            let before = self.rewrite_trial();
            let lifted = (|| -> Result<Option<(Expr, Expr)>, NatDefinitionElabError> {
                let (next_app, app_eq_proof) =
                    self.conv_congr_arg_step(&app_expr, arg_eq, &arg_occ, false, false)?;
                if self.rewrite_same(&app_expr, &next_app)? {
                    return Ok(None);
                }
                let app_ty = self
                    .known_type(&app_expr)?
                    .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                let app_sort = self
                    .known_type(&app_ty)?
                    .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
                let app_level = self.sort_level(&Typed {
                    value: app_ty.clone(),
                    type_: app_sort,
                })?;
                let app_typed = Typed {
                    value: app_eq_proof,
                    type_: equality::equation(app_level, app_ty, app_expr.clone(), next_app),
                };
                let (next_root, root_proof) =
                    self.conv_congr_arg_step(root, app_typed, &app_expr, false, false)?;
                if self.rewrite_same(root, &next_root)? {
                    return Ok(None);
                }
                Ok(Some((next_root, root_proof)))
            })();
            match lifted {
                Ok(Some(res)) => return Ok(Some(res)),
                Ok(None) => self.restore_simp_trial(before),
                Err(problem) if super::super::backtrack::recoverable(&problem) => {
                    self.restore_simp_trial(before);
                }
                Err(problem) => return Err(problem),
            }
        }
        Ok(None)
    }

    /// Discharge a side condition from the local context (`Lean.Elab.Tactic.NormCast.prove`).
    pub(super) fn find_local_assumption_proof(
        &mut self,
        target: &Expr,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let target = self.instantiate(target)?;
        let decls: Vec<LocalDecl> = self.txn.lctx.decls().to_vec();
        for local in decls.iter().rev() {
            self.tick()?;
            if self.is_matrix_hypothesis(local)
                || self.simp_excluded_local.as_ref() == Some(&local.id)
            {
                continue;
            }
            let local_ty = self.instantiate(&local.type_)?;
            if matches!(local_ty.node(), ExprNode::Sort { .. }) {
                continue;
            }
            if self.rewrite_same(&local_ty, &target)? {
                return Ok(Some(Expr::fvar(local.id.clone())));
            }
            let mut trial = self.rewrite_trial();
            let matched = trial.proof_types_match_default(&local_ty, &target);
            self.charge_rewrite_trial(&trial);
            match matched {
                Ok(true) => return Ok(Some(Expr::fvar(local.id.clone()))),
                Ok(false) => {}
                Err(problem) if super::super::backtrack::recoverable(&problem) => {}
                Err(problem) => return Err(problem),
            }
        }
        Ok(None)
    }
}
