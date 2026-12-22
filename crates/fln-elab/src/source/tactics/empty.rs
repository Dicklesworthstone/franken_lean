//! Empty pattern matrices and `nofun` build ordinary checked eliminations.
//!
//! Columns are consumed on a heap worklist. A constructor branch survives only
//! as another obligation. Nonrecursive constructor fields become new columns.
//! All written discriminants are elaborated before this module is entered and
//! retained as checked lets, including those an earlier contradiction makes
//! computationally irrelevant. Leaves use only selected evidence, never an
//! unrelated ambient hypothesis, to construct a checked contradiction proof.
use super::*;
use fln_env::constants::{ConstantInfo, InductiveVal};
use std::collections::{HashMap, HashSet, VecDeque};

enum EmptyTask {
    Split(ProofGoal, VecDeque<Name>, Vec<Name>),
    Close(ProofGoal, Expr),
}

impl Context {
    pub(in crate::source) fn start_empty_match<'a>(
        &mut self,
        terms: Vec<Typed>,
        expected: Option<Expr>,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = self.empty_match_inner(terms, expected);
        self.txn.lctx = saved;
        result
    }

    fn empty_match_inner<'a>(
        &mut self,
        terms: Vec<Typed>,
        expected: Option<Expr>,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        if terms.is_empty() {
            return Err(error(TacticError::EliminationCoverage));
        }
        let target = match expected {
            Some(target) => self.instantiate(&target)?,
            None => {
                let sort = self.type_expected()?;
                self.hole(sort)?
            }
        };
        let (root, mut goal) = self.proof_goal(target.clone())?;
        let mut proof = self.empty_proof_state(target, root);
        let mut columns = Vec::new();
        for term in terms {
            self.tick()?;
            let name = self.fresh_name()?;
            let local = LocalDecl {
                id: FVarId(name.clone()),
                user_name: name.clone(),
                type_: term.type_,
                value: Some(term.value),
                binder_info: BinderInfo::Default,
                index: self.txn.lctx.len(),
            };
            eliminate::add_local(&mut self.txn.lctx, &local);
            goal.introduced.push(local);
            columns.push(name);
        }
        goal.lctx = self.txn.lctx.clone();
        self.solve_empty_matrix(&mut proof, goal, &columns)?;
        Ok(proof)
    }

    pub(in crate::source) fn start_empty_function<'a>(
        &mut self,
        syntax: &Syntax,
        expected: Option<Expr>,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        let parts = expect_node(
            syntax,
            &parser_kind(&["Term", "nofun"]),
            1,
            "empty function",
        )?;
        expect_atom(&parts[0], "nofun", "empty function keyword")?;
        let saved = self.txn.lctx.clone();
        let result = self.empty_function_inner(expected);
        self.txn.lctx = saved;
        result
    }

    fn empty_function_inner<'a>(
        &mut self,
        expected: Option<Expr>,
    ) -> Result<ProofState<'a>, NatDefinitionElabError> {
        let expected = expected.ok_or_else(|| error(TacticError::ExpectedGoal))?;
        let target = self.instantiate(&expected)?;
        let (root, mut goal) = self.proof_goal(target.clone())?;
        let mut proof = self.empty_proof_state(target, root);
        let mut columns = Vec::new();
        // The pin's forallTelescopeReducing opens the entire expected function
        // type. Fresh private locals preserve dependent and implicit binders.
        loop {
            self.tick()?;
            let reduced = self.whnf(&goal.target)?;
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = reduced.node()
            else {
                break;
            };
            let name = self.fresh_name()?;
            let local = LocalDecl {
                id: FVarId(name.clone()),
                user_name: name.clone(),
                type_: binder_type.clone(),
                value: None,
                binder_info: *binder_info,
                index: self.txn.lctx.len(),
            };
            goal.target = self.substitute(body, &Expr::fvar(local.id.clone()))?;
            eliminate::add_local(&mut self.txn.lctx, &local);
            goal.introduced.push(local);
            columns.push(name);
        }
        if columns.is_empty() {
            return Err(failure(SourceInferenceError::ExpectedFunction));
        }
        goal.lctx = self.txn.lctx.clone();
        self.solve_empty_matrix(&mut proof, goal, &columns)?;
        Ok(proof)
    }

    fn empty_proof_state<'a>(&self, target: Expr, root: Expr) -> ProofState<'a> {
        ProofState {
            extent: None,
            saved: self.txn.lctx.clone(),
            target,
            root,
            instructions: Vec::new(),
            cursor: 0,
            work: Vec::new(),
            controls: Vec::new(),
            owned_frame: None,
        }
    }

    /// Name actual constructor fields so dependent specialization preserves the
    /// remaining matrix columns. Names are private binders, never evidence.
    fn empty_field_names(
        &mut self,
        family: &InductiveVal,
    ) -> Result<HashMap<Name, Vec<Name>>, NatDefinitionElabError> {
        let mut fields = HashMap::new();
        for name in &family.ctors {
            self.tick()?;
            let Some(ConstantInfo::Ctor(constructor)) = self.txn.env.find(name) else {
                return Err(error(TacticError::UnsupportedEliminator));
            };
            let count = constructor.num_fields;
            let mut names = Vec::new();
            for _ in 0..count {
                self.tick()?;
                names.push(self.fresh_name()?);
            }
            fields.insert(name.clone(), names);
        }
        Ok(fields)
    }

    /// The pin's contradiction leaf searches empty indexed families with a
    /// shared fuel of sixteen case splits. Only constructor fields descended
    /// from the selected evidence participate; ambient hypotheses do not.
    fn search_empty_indexed_goal(
        &mut self,
        goal: ProofGoal,
        selected: FVarId,
        fuel: &mut u8,
    ) -> Result<bool, NatDefinitionElabError> {
        self.tick()?;
        if *fuel == 0 {
            return Ok(false);
        }
        self.txn.lctx = goal.lctx.clone();
        let local = goal
            .lctx
            .find(&selected)
            .ok_or_else(|| error(TacticError::EliminationLocal))?;
        let type_ = self.whnf(&local.type_)?;
        let (head, _) = operators::spine(&type_);
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(false);
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name) else {
            return Ok(false);
        };
        if !family.ctors.is_empty() && family.num_indices == 0 {
            return Ok(false);
        }
        let family = family.clone();
        *fuel -= 1;
        let saved = self.clone();
        let attempt = (|| {
            let fields = self.empty_field_names(&family)?;
            let mut proof =
                self.empty_proof_state(goal.target.clone(), Expr::mvar(goal.id.clone()));
            let mut branches = self.eliminate_proof_goal_with_substitutions(
                &mut proof,
                goal,
                &eliminate::EliminationSyntax::RCases(fields),
                false,
                Some(&selected),
                None,
            )?;
            while let Some(work) = proof.work.pop() {
                self.tick()?;
                match work {
                    Work::Close(goal, value) => self.close_proof_goal(goal, value)?,
                    Work::Goal(child) => {
                        let branch = branches
                            .remove(&child.id)
                            .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                        let mut closed = false;
                        for mut field in branch.fields {
                            self.tick()?;
                            for step in &branch.substitutions {
                                field = self.specialize_locals(&field, &step.replacements)?;
                            }
                            let ExprNode::FVar { id } = field.node() else {
                                continue;
                            };
                            if self.search_empty_indexed_goal(child.clone(), id.clone(), fuel)? {
                                closed = true;
                                break;
                            }
                        }
                        if !closed {
                            return Ok(false);
                        }
                    }
                    _ => return Err(failure(SourceInferenceError::Scope)),
                }
            }
            Ok(true)
        })();
        match attempt {
            Ok(true) => Ok(true),
            result => {
                let consumed = self.txn.budget.heartbeats_consumed;
                let aux_names = self.aux_names.take();
                *self = saved;
                self.txn.budget.heartbeats_consumed = consumed;
                self.aux_names = aux_names;
                match result {
                    Ok(false) => Ok(false),
                    Err(problem) if backtrack::recoverable(&problem) => Ok(false),
                    Err(problem) => Err(problem),
                    Ok(true) => unreachable!(),
                }
            }
        }
    }

    /// Fast, sound check for whether an indexed inductive hypothesis
    /// `selected : I p_1 ... p_k e_1 ... e_m` definitely has at least one
    /// constructor `C` that survives index refinement (`refine_index_branch`)
    /// with zero empty/indexed fields — guaranteeing `search_empty_indexed_goal`
    /// returns `Ok(false)` without constructing `I.casesOn` or generalizing
    /// compound indices (e.g. `Int.NonNeg (0 - (a + 1))` or `Nat.le (k + 1) (Int.lcm ...)`).
    fn indexed_family_has_uneliminable_constructor(
        &mut self,
        family: &InductiveVal,
        levels: &[Level],
        parameters: &[Expr],
        indices: &[Expr],
    ) -> Result<bool, NatDefinitionElabError> {
        if family.ctors.is_empty() || indices.is_empty() {
            return Ok(false);
        }
        // Fast path for `Nat.le a b`: `Nat.le.step` peels `Nat.succ` from `b`,
        // and `Nat.le.refl` checks `a = b'` with zero fields.
        // 1. If `b` reduces via `Nat.succ` peeling (within `searchFuel`) to a
        //    bare non-let `FVar(id)` that does not occur in `a`, then `a = id`
        //    survives with zero fields (or `searchFuel` runs out first).
        // 2. If `a` and `b` both reduce to concrete `Nat` numerals with `a <= b`,
        //    `Nat.le a b` is inhabited and can never be refuted.
        if family.base.name == Name::from_components(["Nat", "le"])
            && parameters.len() == 1
            && indices.len() == 1
        {
            let mut cur = self.whnf(&indices[0])?;
            let mut succ_count: u64 = 0;
            for _ in 0..=16 {
                self.tick()?;
                if let ExprNode::FVar { id } = cur.node()
                    && self
                        .txn
                        .lctx
                        .find(id)
                        .is_some_and(|local| local.value.is_none())
                {
                    if !self
                        .elimination_reads_transitive(&parameters[0])?
                        .contains(id)
                    {
                        return Ok(true);
                    }
                    break;
                }
                let (head, args) = operators::spine(&cur);
                if args.len() == 1
                    && matches!(head.node(), ExprNode::Const { name, .. }
                        if *name == Name::from_components(["Nat", "succ"]))
                {
                    let inner = args[0].clone();
                    succ_count += 1;
                    cur = self.whnf(&inner)?;
                } else {
                    break;
                }
            }
            if let Some(b_base) = Self::nat_whnf_small_literal(&cur)
                && let Some(b_val) = b_base.checked_add(succ_count)
                && let Some(a_val) = self.nat_whnf_small_value(&parameters[0])?
                && a_val <= b_val
            {
                return Ok(true);
            }
        }
        let mut whnf_indices = Vec::with_capacity(indices.len());
        for idx in indices {
            self.tick()?;
            let reduced = self.whnf(idx)?;
            let has_fvar = reduced.has_fvar();
            let (head, _) = operators::spine(&reduced);
            let is_ctor_or_lit = matches!(head.node(), ExprNode::Lit { .. })
                || matches!(
                    head.node(),
                    ExprNode::Const { name, .. }
                        if matches!(self.txn.env.find(name), Some(ConstantInfo::Ctor(_)))
                );
            whnf_indices.push((reduced, has_fvar, is_ctor_or_lit));
        }
        let num_params = family.num_params as usize;
        'ctors: for ctor_name in &family.ctors {
            self.tick()?;
            let Some(ConstantInfo::Ctor(ctor)) = self.txn.env.find(ctor_name).cloned() else {
                continue;
            };
            if ctor.induct != family.base.name
                || ctor.num_params as usize != num_params
                || ctor.base.level_params.len() != levels.len()
            {
                continue;
            }
            let mut ty =
                self.instantiate_params(&ctor.base.type_, &ctor.base.level_params, levels)?;
            for param in parameters {
                self.tick()?;
                let reduced = self.whnf(&ty)?;
                let ExprNode::ForallE { body, .. } = reduced.node() else {
                    continue 'ctors;
                };
                ty = self.substitute(body, param)?;
            }
            let num_fields = ctor.num_fields as usize;
            for _ in 0..num_fields {
                self.tick()?;
                let reduced = self.whnf(&ty)?;
                let ExprNode::ForallE {
                    binder_type, body, ..
                } = reduced.node()
                else {
                    continue 'ctors;
                };
                if binder_type.has_loose_bvars() {
                    continue 'ctors;
                }
                let field_ty = self.whnf(binder_type)?;
                let (fhead, _) = operators::spine(&field_ty);
                let ExprNode::Const { name: fname, .. } = fhead.node() else {
                    continue 'ctors;
                };
                let Some(ConstantInfo::Induct(f_ind)) = self.txn.env.find(fname) else {
                    continue 'ctors;
                };
                if f_ind.ctors.is_empty() || f_ind.num_indices > 0 {
                    continue 'ctors;
                }
                ty = body.clone();
            }
            let (rhead, rargs) = operators::spine(&ty);
            if !matches!(rhead.node(), ExprNode::Const { name, .. } if *name == family.base.name)
                || rargs.len() != num_params + whnf_indices.len()
            {
                continue;
            }
            let mut used_bvars: HashSet<u32> = HashSet::new();
            let mut used_fvars: HashSet<FVarId> = HashSet::new();
            let ctor_indices = &rargs[num_params..];
            for (pos, ((e_j, e_has_fvar, e_is_ctor_or_lit), c_j)) in
                whnf_indices.iter().zip(ctor_indices).enumerate()
            {
                if !c_j.has_loose_bvars() {
                    // Form 1a: `e_j` is a non-constructor, non-literal open term
                    // (guarding against occurs-check when `e_j` is an `FVar` in `c_j`).
                    if *e_has_fvar && !*e_is_ctor_or_lit {
                        if let ExprNode::FVar { id } = e_j.node()
                            && self.elimination_reads_transitive(c_j)?.contains(id)
                        {
                            continue 'ctors;
                        }
                        continue;
                    }
                    // Form 1b (symmetric): `c_j` reduces to a bare non-let `FVar(id)`
                    // not occurring in `e_j` or in any other index pair (e.g.
                    // `Nat.le.refl` on `k ≤ s + 1 + 1 + 1` or `k ≤ 3`).
                    let c_reduced = self.whnf(c_j)?;
                    if let ExprNode::FVar { id } = c_reduced.node()
                        && self
                            .txn
                            .lctx
                            .find(id)
                            .is_some_and(|local| local.value.is_none())
                        && used_fvars.insert(id.clone())
                        && !self.elimination_reads_transitive(e_j)?.contains(id)
                    {
                        let mut appears_elsewhere = false;
                        for (other_pos, ((other_e, _, _), other_c)) in
                            whnf_indices.iter().zip(ctor_indices).enumerate()
                        {
                            if other_pos != pos
                                && (self.elimination_reads_transitive(other_e)?.contains(id)
                                    || self.elimination_reads_transitive(other_c)?.contains(id))
                            {
                                appears_elsewhere = true;
                                break;
                            }
                        }
                        if !appears_elsewhere {
                            continue;
                        }
                    }
                    continue 'ctors;
                }
                if let ExprNode::BVar { idx } = c_j.node() {
                    // Form 2: distinct fresh constructor field variable.
                    if (*idx as usize) >= num_fields || !used_bvars.insert(*idx) {
                        continue 'ctors;
                    }
                    continue;
                }
                // Form 3: constructor applied to distinct fresh constructor field
                // variables (e.g. `Int.NonNeg.mk`'s `Int.ofNat #0`).
                if !*e_has_fvar || *e_is_ctor_or_lit {
                    continue 'ctors;
                }
                let (chead, cargs) = operators::spine(c_j);
                let is_ctor = matches!(
                    chead.node(),
                    ExprNode::Const { name, .. }
                        if matches!(self.txn.env.find(name), Some(ConstantInfo::Ctor(_)))
                );
                if !is_ctor || cargs.is_empty() {
                    continue 'ctors;
                }
                for carg in cargs {
                    let ExprNode::BVar { idx } = carg.node() else {
                        continue 'ctors;
                    };
                    if (*idx as usize) >= num_fields || !used_bvars.insert(*idx) {
                        continue 'ctors;
                    }
                }
            }
            return Ok(true);
        }
        Ok(false)
    }

    /// Transitive closure of `elimination_reads` through local `let`-values and
    /// dependent local types in `self.txn.lctx`, ensuring `let y := x + 2; y ≤ x + 1`
    /// and dependent index locals (`w : Fin k`) never bypass occurs-check pruning.
    fn elimination_reads_transitive(
        &mut self,
        expr: &Expr,
    ) -> Result<HashSet<FVarId>, NatDefinitionElabError> {
        let mut seen = self.elimination_reads(expr)?;
        let mut work: Vec<FVarId> = seen.iter().cloned().collect();
        while let Some(id) = work.pop() {
            self.tick()?;
            let Some(local) = self.txn.lctx.find(&id).cloned() else {
                continue;
            };
            if local.type_.has_fvar() {
                for dep in self.elimination_reads(&local.type_)? {
                    if seen.insert(dep.clone()) {
                        work.push(dep);
                    }
                }
            }
            if let Some(value) = &local.value
                && value.has_fvar()
            {
                for dep in self.elimination_reads(value)? {
                    if seen.insert(dep.clone()) {
                        work.push(dep);
                    }
                }
            }
        }
        Ok(seen)
    }

    fn nat_whnf_small_literal(expr: &Expr) -> Option<u64> {
        match expr.node() {
            ExprNode::Lit {
                literal: Literal::Nat(n),
            } => match n.limbs_le() {
                [] => Some(0),
                [single] => Some(*single),
                _ => None,
            },
            ExprNode::Const { name, .. } if *name == Name::from_components(["Nat", "zero"]) => {
                Some(0)
            }
            _ => None,
        }
    }

    fn nat_whnf_small_value(&mut self, expr: &Expr) -> Result<Option<u64>, NatDefinitionElabError> {
        let mut cur = self.whnf(expr)?;
        let mut succs: u64 = 0;
        for _ in 0..=16 {
            self.tick()?;
            if let Some(base) = Self::nat_whnf_small_literal(&cur) {
                return Ok(base.checked_add(succs));
            }
            let (head, args) = operators::spine(&cur);
            if args.len() == 1
                && matches!(head.node(), ExprNode::Const { name, .. }
                    if *name == Name::from_components(["Nat", "succ"]))
            {
                let inner = args[0].clone();
                succs += 1;
                cur = self.whnf(&inner)?;
            } else {
                break;
            }
        }
        Ok(None)
    }

    /// Prune `goal` down to the minimal sub-context needed by `selected` (its
    /// own assumption without any proof `let`-value, plus the transitive
    /// dependencies of its type) and eliminate into `False` (`Contradiction.lean:88`).
    /// This prevents unrelated ambient hypotheses and downstream `have` proof
    /// chains from being generalized into every trial `cases` split.
    fn try_close_indexed_empty_candidate(
        &mut self,
        goal: &ProofGoal,
        selected: FVarId,
    ) -> Result<bool, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let Some(selected_decl) = goal.lctx.find(&selected).cloned() else {
            return Ok(false);
        };
        let selected_type = self.instantiate(&selected_decl.type_)?;
        let reduced = self.whnf(&selected_type)?;
        let (head, args) = operators::spine(&reduced);
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(false);
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name).cloned() else {
            return Ok(false);
        };
        if !family.ctors.is_empty() && family.num_indices == 0 {
            return Ok(false);
        }
        let num_params = family.num_params as usize;
        let num_indices = family.num_indices as usize;
        if num_indices > 0 && args.len() == num_params + num_indices {
            let params: Vec<Expr> = args[..num_params].iter().map(|e| (*e).clone()).collect();
            let indices: Vec<Expr> = args[num_params..].iter().map(|e| (*e).clone()).collect();
            if self
                .indexed_family_has_uneliminable_constructor(&family, levels, &params, &indices)?
            {
                return Ok(false);
            }
        }
        let false_name = Name::from_components(["False"]);
        let false_elim_name = Name::from_components(["False", "elim"]);
        let use_exfalso =
            self.txn.env.contains(&false_name) && self.txn.env.contains(&false_elim_name);
        let mut needed = self.elimination_reads(&selected_type)?;
        if !use_exfalso {
            let target = self.instantiate(&goal.target)?;
            needed.extend(self.elimination_reads(&target)?);
        }
        needed.remove(&selected);
        let mut kept: Vec<LocalDecl> = Vec::new();
        for local in goal.lctx.decls().iter().rev() {
            self.tick()?;
            if local.id == selected || !needed.contains(&local.id) {
                continue;
            }
            let ty = self.instantiate(&local.type_)?;
            needed.extend(self.elimination_reads(&ty)?);
            let value = if let Some(val) = &local.value {
                let val = self.instantiate(val)?;
                needed.extend(self.elimination_reads(&val)?);
                Some(val)
            } else {
                None
            };
            kept.push(LocalDecl {
                id: local.id.clone(),
                user_name: local.user_name.clone(),
                type_: ty,
                value,
                binder_info: local.binder_info,
                index: 0,
            });
        }
        kept.reverse();
        let mut pruned_lctx = LocalContext::new();
        for mut local in kept {
            local.index = pruned_lctx.len();
            eliminate::add_local(&mut pruned_lctx, &local);
        }
        let selected_pruned = LocalDecl {
            id: selected_decl.id,
            user_name: selected_decl.user_name,
            type_: selected_type,
            value: None,
            binder_info: selected_decl.binder_info,
            index: pruned_lctx.len(),
        };
        eliminate::add_local(&mut pruned_lctx, &selected_pruned);

        // Empty matches already supply a False goal. Search that goal in
        // the reduced context instead of creating a second metavariable
        // for the same obligation. Even an unused fresh name shifts the
        // binder names of subsequent exported declarations.
        if goal.introduced.is_empty() && goal.target == Expr::const_(false_name.clone(), Vec::new())
        {
            let mut trial = goal.clone();
            trial.lctx = pruned_lctx;
            let result = self.search_empty_indexed_goal(trial, selected, &mut 16);
            self.txn.lctx = goal.lctx.clone();
            return result;
        }

        let saved = self.clone();
        let attempt = (|| -> Result<Option<Expr>, NatDefinitionElabError> {
            self.txn.lctx = pruned_lctx;
            let trial_target = if use_exfalso {
                Expr::const_(false_name.clone(), Vec::new())
            } else {
                self.instantiate(&goal.target)?
            };
            let (proof_mvar, trial_goal) = self.proof_goal(trial_target)?;
            if !self.search_empty_indexed_goal(trial_goal, selected, &mut 16)? {
                return Ok(None);
            }
            let proof_term = self.instantiate(&proof_mvar)?;
            Ok(Some(proof_term))
        })();
        match attempt {
            Ok(Some(proof_term)) => {
                self.txn.lctx = goal.lctx.clone();
                let final_proof = if use_exfalso {
                    let false_type = Expr::const_(false_name, Vec::new());
                    let Some(eliminated) = self.empty_evidence(
                        &Typed {
                            value: proof_term,
                            type_: false_type,
                        },
                        &goal.target,
                    )?
                    else {
                        let consumed = self.txn.budget.heartbeats_consumed;
                        let aux_names = self.aux_names.take();
                        *self = saved;
                        self.txn.budget.heartbeats_consumed = consumed;
                        self.aux_names = aux_names;
                        return Ok(false);
                    };
                    eliminated
                } else {
                    proof_term
                };
                self.close_proof_goal(goal.clone(), final_proof)?;
                Ok(true)
            }
            result => {
                let consumed = self.txn.budget.heartbeats_consumed;
                let aux_names = self.aux_names.take();
                *self = saved;
                self.txn.budget.heartbeats_consumed = consumed;
                self.aux_names = aux_names;
                match result {
                    Ok(None) => Ok(false),
                    Err(problem) if backtrack::recoverable(&problem) => Ok(false),
                    Err(problem) => Err(problem),
                    Ok(Some(_)) => unreachable!(),
                }
            }
        }
    }

    pub(super) fn close_indexed_empty_leaf(
        &mut self,
        goal: ProofGoal,
        evidence: &[Typed],
    ) -> Result<bool, NatDefinitionElabError> {
        for evidence in evidence {
            self.tick()?;
            self.txn.lctx = goal.lctx.clone();
            let type_ = self.whnf(&evidence.type_)?;
            let (head, _) = operators::spine(&type_);
            if matches!(head.node(), ExprNode::Const { name, .. }
                if name == &Name::from_components(["Eq"])
                    || name == &Name::from_components(["HEq"]))
            {
                continue;
            }
            let ExprNode::FVar { id } = evidence.value.node() else {
                continue;
            };
            if self.try_close_indexed_empty_candidate(&goal, id.clone())? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn solve_empty_matrix<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        columns: &[Name],
    ) -> Result<(), NatDefinitionElabError> {
        // The pin's ex-falso transition eliminates proof-valued families into
        // False first. Eliminating Or or Exists directly into data is illegal,
        // even if all of their branches are subsequently proved impossible.
        self.txn.lctx = goal.lctx.clone();
        let false_type = Expr::const_(Name::from_components(["False"]), Vec::new());
        let (absurd, child) = self.proof_goal(false_type.clone())?;
        let value = self
            .empty_evidence(
                &Typed {
                    value: absurd,
                    type_: false_type,
                },
                &goal.target,
            )?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        self.solve_empty_false_goal(proof, child, columns, None)?;
        self.close_proof_goal(goal, value)
    }

    fn solve_empty_false_goal<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        child: ProofGoal,
        columns: &[Name],
        mut remaining_splits: Option<u8>,
    ) -> Result<(), NatDefinitionElabError> {
        let mut pending = vec![EmptyTask::Split(
            child,
            columns.iter().cloned().collect(),
            columns.to_vec(),
        )];
        while let Some(task) = pending.pop() {
            self.tick()?;
            let (goal, mut remaining, evidence) = match task {
                EmptyTask::Close(goal, value) => {
                    self.close_proof_goal(goal, value)?;
                    continue;
                }
                EmptyTask::Split(goal, remaining, evidence) => (goal, remaining, evidence),
            };
            self.txn.lctx = goal.lctx.clone();
            let Some(column) = remaining.pop_front() else {
                let mut selected = Vec::new();
                for name in evidence {
                    self.tick()?;
                    if let Some(local) = goal.lctx.find_by_user_name(&name) {
                        selected.push(Typed {
                            value: Expr::fvar(local.id.clone()),
                            type_: local.type_.clone(),
                        });
                    }
                }
                match self.contradict_evidence_goal(goal.clone(), selected.clone()) {
                    Ok(()) => continue,
                    Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                        TacticError::NoContradiction,
                    ))) => {
                        if self.close_indexed_empty_leaf(goal, &selected)? {
                            continue;
                        }
                        return Err(error(TacticError::EliminationCoverage));
                    }
                    Err(error) => return Err(error),
                }
            };
            let mut local = goal
                .lctx
                .find_by_user_name(&column)
                .cloned()
                .ok_or_else(|| error(TacticError::EliminationLocal))?;
            // Follow exact aliases only. Every written value stays in the
            // outer checked let telescope, including unused trailing inputs.
            let mut seen = HashSet::new();
            while let Some(value) = &local.value {
                self.tick()?;
                let ExprNode::FVar { id } = value.node() else {
                    break;
                };
                if !seen.insert(local.id.clone()) {
                    return Err(error(TacticError::EliminationLocal));
                }
                let Some(original) = goal.lctx.find(id) else {
                    break;
                };
                local = original.clone();
            }
            let type_ = self.whnf(&local.type_)?;
            let mut head = &type_;
            while let ExprNode::App { f, .. } = head.node() {
                self.tick()?;
                head = f;
            }
            let family = match head.node() {
                ExprNode::Const { name, .. } => match self.txn.env.find(name) {
                    Some(ConstantInfo::Induct(family)) => Some(family.clone()),
                    _ => None,
                },
                _ => None,
            };
            let Some(family) = family else {
                pending.push(EmptyTask::Split(goal, remaining, evidence));
                continue;
            };
            if let Some(splits) = &mut remaining_splits {
                if *splits == 0 {
                    return Err(error(TacticError::EliminationCoverage));
                }
                *splits -= 1;
            }
            // A selected False column is itself the requested contradiction.
            // Splitting it again would turn an atomic proof into a nested
            // recursor and cause proof abstraction to emit a spurious theorem.
            if family.ctors.is_empty() && type_ == goal.target {
                self.close_proof_goal(goal, Expr::fvar(local.id))?;
                continue;
            }
            let fields = self.empty_field_names(&family)?;
            let mut ordered_fields = Vec::new();
            for constructor in &family.ctors {
                for field in &fields[constructor] {
                    self.tick()?;
                    ordered_fields.push(field.clone());
                }
            }
            // Match.processConstructor first tries cases, so impossible
            // indices can close even a recursive family. If live cases remain,
            // the pin rolls it back rather than descending forever into Nat,
            // lists, or an inductive with only recursive constructors.
            let saved = family.is_rec.then(|| self.clone());
            let original = family.is_rec.then(|| goal.clone());
            let work_start = proof.work.len();
            self.eliminate_proof_goal_with_indices(
                proof,
                goal,
                &eliminate::EliminationSyntax::EmptyMatrix(fields),
                false,
                Some(&local.id),
                None,
            )?;
            if let Some(saved) = saved
                && proof.work[work_start..]
                    .iter()
                    .any(|work| matches!(work, Work::Goal(_)))
            {
                let consumed = self.txn.budget.heartbeats_consumed;
                *self = saved;
                self.txn.budget.heartbeats_consumed = consumed;
                proof.work.truncate(work_start);
                pending.push(EmptyTask::Split(
                    original.expect("recursive case snapshot"),
                    remaining,
                    evidence,
                ));
                continue;
            }
            for work in proof.work.split_off(work_start) {
                self.tick()?;
                pending.push(match work {
                    Work::Goal(child) => {
                        let mut columns = remaining.clone();
                        let mut evidence = evidence.clone();
                        // Other constructors' names do not occur in this
                        // branch. Solved fields have become let aliases; the
                        // pin substitutes and drops those non-variable columns.
                        for name in ordered_fields.iter().rev() {
                            self.tick()?;
                            if child
                                .lctx
                                .find_by_user_name(name)
                                .is_some_and(|local| local.value.is_none())
                            {
                                columns.push_front(name.clone());
                                evidence.push(name.clone());
                            }
                        }
                        EmptyTask::Split(child, columns, evidence)
                    }
                    Work::Close(parent, value) => EmptyTask::Close(parent, value),
                    _ => return Err(failure(SourceInferenceError::Scope)),
                });
            }
        }
        Ok(())
    }

    /// Discharge an omitted constructor branch of a source `match` using only
    /// hypotheses introduced or specialized for this branch (never un-reverted
    /// outer ambient hypotheses and never recursor induction hypotheses),
    /// matching pinned `Match.processLeaf` (`Lean/Meta/Match/Match.lean:475-485`).
    pub(super) fn try_close_impossible_match_branch(
        &mut self,
        goal: ProofGoal,
        retained: &LocalContext,
        excluded_ids: &HashSet<FVarId>,
        excluded_names: &HashSet<Name>,
        matrix_owner: Option<u64>,
    ) -> Result<bool, NatDefinitionElabError> {
        let evidence: Vec<Typed> = goal
            .lctx
            .decls()
            .iter()
            .filter(|local| {
                local.value.is_none()
                    && !self.is_matrix_hypothesis(local)
                    && !excluded_ids.contains(&local.id)
                    && (local.user_name.is_anonymous()
                        || !excluded_names.contains(&local.user_name))
                    && (retained
                        .find(&local.id)
                        .is_none_or(|outer| outer.type_ != local.type_)
                        || matrix_owner.is_some_and(|owner| {
                            self.is_matrix_specialized_evidence(owner, &local.id)
                        }))
            })
            .map(|local| Typed {
                value: Expr::fvar(local.id.clone()),
                type_: local.type_.clone(),
            })
            .collect();
        if evidence.is_empty() {
            return Ok(false);
        }
        let saved = self.clone();
        let attempt = (|| -> Result<bool, NatDefinitionElabError> {
            self.txn.lctx = goal.lctx.clone();
            match self.contradict_evidence_goal(goal.clone(), evidence.clone()) {
                Ok(()) => return Ok(true),
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Tactic(
                    TacticError::NoContradiction,
                ))) => {}
                Err(problem) => return Err(problem),
            }
            self.txn.lctx = goal.lctx.clone();
            let false_name = Name::from_components(["False"]);
            if self.txn.env.contains(&false_name) {
                let false_type = Expr::const_(false_name, Vec::new());
                let (absurd, child) = self.proof_goal(false_type.clone())?;
                if let Some(value) = self.empty_evidence(
                    &Typed {
                        value: absurd,
                        type_: false_type,
                    },
                    &goal.target,
                )? {
                    if self.close_indexed_empty_leaf(child.clone(), &evidence)? {
                        self.close_proof_goal(goal, value)?;
                        return Ok(true);
                    }
                    // Destructure branch-specialized non-recursive inductives (e.g.
                    // `Fin List.nil.length` -> `val` + `isLt : val < 0` in `List.get`),
                    // mirroring `Match.lean`'s constructor transitions when `alts` is empty.
                    self.txn.lctx = child.lctx.clone();
                    let mut has_nonrec_inductive = false;
                    for item in &evidence {
                        self.tick()?;
                        let type_ = self.whnf(&item.type_)?;
                        let (head, _) = operators::spine(&type_);
                        if let ExprNode::Const { name, .. } = head.node()
                            && let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name)
                            && !family.is_rec
                            && !family.ctors.is_empty()
                        {
                            has_nonrec_inductive = true;
                            break;
                        }
                    }
                    if has_nonrec_inductive {
                        let mut matrix_child = child;
                        let mut columns = Vec::with_capacity(evidence.len());
                        self.txn.lctx = matrix_child.lctx.clone();
                        for item in &evidence {
                            self.tick()?;
                            let name = self.fresh_name()?;
                            let local = LocalDecl {
                                id: FVarId(name.clone()),
                                user_name: name.clone(),
                                type_: item.type_.clone(),
                                value: Some(item.value.clone()),
                                binder_info: BinderInfo::Default,
                                index: self.txn.lctx.len(),
                            };
                            eliminate::add_local(&mut self.txn.lctx, &local);
                            matrix_child.introduced.push(local);
                            columns.push(name);
                        }
                        matrix_child.lctx = self.txn.lctx.clone();
                        let mut proof = self.empty_proof_state(
                            matrix_child.target.clone(),
                            Expr::mvar(matrix_child.id.clone()),
                        );
                        self.solve_empty_false_goal(&mut proof, matrix_child, &columns, Some(16))?;
                        self.close_proof_goal(goal, value)?;
                        return Ok(true);
                    }
                    return Ok(false);
                }
            }
            self.txn.lctx = goal.lctx.clone();
            self.close_indexed_empty_leaf(goal, &evidence)
        })();
        match attempt {
            Ok(true) => Ok(true),
            result => {
                let consumed = self.txn.budget.heartbeats_consumed;
                let aux_names = self.aux_names.take();
                *self = saved;
                self.txn.budget.heartbeats_consumed = consumed;
                self.aux_names = aux_names;
                match result {
                    Ok(false) => Ok(false),
                    Err(problem) if backtrack::recoverable(&problem) => Ok(false),
                    Err(problem) => Err(problem),
                    Ok(true) => unreachable!(),
                }
            }
        }
    }
}
