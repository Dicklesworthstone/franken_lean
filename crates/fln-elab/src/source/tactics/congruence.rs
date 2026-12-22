//! Native congruence builds ordinary Eq.rec proofs, never equality verdicts.
//!
//! One depth step decomposes an entire application spine, not one curried App.
//! Independent arguments use a small homogeneous proof. Dependent telescopes
//! use a generated heterogeneous theorem with complete suffix motives; neither
//! lane changes the kernel's conversion rules or admits unchecked evidence.
use super::*;
use fln_env::constants::ConstantInfo;
mod dependent;
mod implies;
#[cfg(test)]
mod tests;

struct Equation {
    level: Level,
    domain: Expr,
    left: Expr,
    right: Expr,
}
enum AppCongr {
    Matched(Expr, Vec<ProofGoal>),
    NeedsDependent,
    Inapplicable,
}
impl Equation {
    fn target(&self) -> Expr {
        equality::equation(
            self.level.clone(),
            self.domain.clone(),
            self.left.clone(),
            self.right.clone(),
        )
    }
}

fn restore(context: &mut Context, before: &Context) {
    let spent = context.txn.budget.heartbeats_consumed;
    let synth_cache = context.synth_instance_cache.clone();
    let trial_txn = context.txn.clone();
    *context = before.clone();
    context.txn.budget.heartbeats_consumed = spent;
    context.txn.adopt_checked_locals(&trial_txn);
    context.synth_instance_cache = synth_cache;
}

impl Context {
    pub(super) fn congruence_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        args: &[Syntax],
    ) -> Result<(), NatDefinitionElabError> {
        self.require_declared_tactic(&["Lean", "Parser", "Tactic", "congr"])?;
        let [keyword, optional] = args else {
            return Err(error(TacticError::MalformedScript));
        };
        expect_atom(keyword, "congr", "congruence tactic")?;
        let depth = match expect_null_args(optional, "congruence depth")? {
            [] => 1_000_000,
            [numeral] => {
                let [Syntax::Atom { val, .. }] = expect_node(
                    numeral,
                    &Name::from_components(["num"]),
                    1,
                    "congruence depth numeral",
                )?
                else {
                    return Err(error(TacticError::MalformedScript));
                };
                for _ in val.bytes() {
                    self.tick()?;
                }
                let Literal::Nat(n) = decode_natural(val)? else {
                    return Err(error(TacticError::MalformedScript));
                };
                // An unrepresentably large depth is never a small wrapped bound.
                // The ordinary heartbeat limit still bounds the actual traversal.
                match n.limbs_le() {
                    [] => 0,
                    [n] => usize::try_from(*n).unwrap_or(usize::MAX),
                    _ => usize::MAX,
                }
            }
            _ => return Err(error(TacticError::MalformedScript)),
        };
        let before = Box::new(self.clone());
        match self.congruence_frontier(goal, depth) {
            Ok(work) => {
                proof.work.extend(work.into_iter().rev());
                Ok(())
            }
            Err(problem) => {
                restore(self, &before);
                Err(problem)
            }
        }
    }

    fn congruence_frontier(
        &mut self,
        goal: ProofGoal,
        depth: usize,
    ) -> Result<Vec<Work<'static>>, NatDefinitionElabError> {
        let mut pending = vec![(Work::Goal(goal), depth)];
        let mut remaining = Vec::new();
        while let Some((work, depth)) = pending.pop() {
            self.tick()?;
            let Work::Goal(mut goal) = work else {
                // Parent terms close only after every surviving descendant goal.
                // In particular no lambda is abstracted around an open child hole.
                remaining.push(work);
                continue;
            };
            if self.txn.mvars.is_assigned(&goal.id) {
                continue;
            }
            self.txn.lctx = goal.lctx.clone();
            goal.target = self.instantiate(&goal.target)?;
            if let Some(value) =
                self.congruence_close(&goal, UnificationTransparency::Abbreviations)?
            {
                self.close_proof_goal(goal, value)?;
                continue;
            }
            if depth != 0 {
                let before = Box::new(self.clone());
                match self.congruence_step(&goal) {
                    Ok(Some((value, children))) => {
                        pending.push((Work::Close(goal, value), depth));
                        pending.extend(
                            children
                                .into_iter()
                                .rev()
                                .map(|g| (Work::Goal(g), depth - 1)),
                        );
                        continue;
                    }
                    Ok(None) => restore(self, &before),
                    Err(problem) => {
                        restore(self, &before);
                        return Err(problem);
                    }
                }
            }
            if let Some(value) = self.congruence_close(&goal, UnificationTransparency::Default)? {
                self.close_proof_goal(goal, value)?;
            } else {
                remaining.push(Work::Goal(goal));
            }
        }
        Ok(remaining)
    }

    /// The two congrPre phases have deliberately different transparency
    /// (matching Lean 4's `withReducible mvarId.congrPre` before decomposing and
    /// default-transparency `post mvarId` at leaves).
    /// A failed comparison is transactional and a resource stop is not false.
    fn congruence_close(
        &mut self,
        goal: &ProofGoal,
        transparency: UnificationTransparency,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let target = self.whnf_with_transparency(&goal.target, transparency, true)?;
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = transparency;
        budget.zeta_delta = true;
        let target_eq = equality_target(&target);
        let target_eq_carrier = target_eq.as_ref().and_then(|(_, alpha, _, _)| {
            let (head, _) = operators::spine(alpha);
            match head.node() {
                ExprNode::Const { name, .. }
                    if matches!(self.txn.env.find(name), Some(ConstantInfo::Induct(_))) =>
                {
                    Some(name.clone())
                }
                _ => None,
            }
        });
        let target_is_nat_eq = target_eq_carrier
            .as_ref()
            .is_some_and(|name| *name == Name::from_components(["Nat"]));
        let target_nat_whnf = if transparency == UnificationTransparency::Default
            && target_is_nat_eq
            && let Some((_, _, left, right)) = &target_eq
        {
            let l_nf = self.whnf_with_transparency(left, transparency, true)?;
            let r_nf = self.whnf_with_transparency(right, transparency, true)?;
            Some((l_nf, r_nf))
        } else {
            None
        };
        if transparency == UnificationTransparency::Default {
            let skip_refl = target_nat_whnf
                .as_ref()
                .is_some_and(|(l, r)| Self::distinct_stuck_nat_binop_heads(l, r));
            if !skip_refl {
                let mut refl_budget = budget;
                refl_budget.offset_constraints = true;
                if let Some((u, alpha, left, right)) = target_eq.clone() {
                    if self.rewrite_same(&left, &right)?
                        || self.proof_types_match_with_budget(&left, &right, refl_budget)?
                    {
                        return Ok(Some(equality::reflexivity(u, alpha, left)));
                    }
                } else if let Some((u, alpha, left, beta, right)) =
                    equality::heterogeneous_target(&target)
                    && (self.rewrite_same(&alpha, &beta)?
                        || self.proof_types_match_with_budget(&alpha, &beta, refl_budget)?)
                    && (self.rewrite_same(&left, &right)?
                        || self.proof_types_match_with_budget(&left, &right, refl_budget)?)
                {
                    return Ok(Some([alpha, left].into_iter().fold(
                        Expr::const_(Name::from_components(["HEq", "refl"]), vec![u]),
                        Expr::app,
                    )));
                }
            }
        } else if let Some((u, alpha, left, right)) = target_eq.clone() {
            let (lhead, _) = operators::spine(&left);
            let (rhead, _) = operators::spine(&right);
            if self.rewrite_same(&left, &right)?
                || (!self.distinct_nonprop_projection_heads(&lhead, &rhead)
                    && self.proof_types_match_with_budget(&left, &right, budget)?)
            {
                return Ok(Some(equality::reflexivity(u, alpha, left)));
            }
        } else if let Some((u, alpha, left, beta, right)) = equality::heterogeneous_target(&target)
            && (self.rewrite_same(&alpha, &beta)?
                || self.proof_types_match_with_budget(&alpha, &beta, budget)?)
            && (self.rewrite_same(&left, &right)?
                || self.proof_types_match_with_budget(&left, &right, budget)?)
        {
            return Ok(Some([alpha, left].into_iter().fold(
                Expr::const_(Name::from_components(["HEq", "refl"]), vec![u]),
                Expr::app,
            )));
        }
        let target_is_eq = target_eq.is_some();
        let target_is_heq = equality::heterogeneous_target(&target).is_some();
        let target_eq_heads = target_eq.as_ref().map(|(_, _, left, right)| {
            (
                operators::spine(left).0.clone(),
                operators::spine(right).0.clone(),
            )
        });
        for local in goal.lctx.decls().iter().rev() {
            self.tick()?;
            if self.is_matrix_hypothesis(local) {
                continue;
            }
            if target_is_eq || target_is_heq {
                let mut ltype = &local.type_;
                while let ExprNode::MData { expr, .. } = ltype.node() {
                    ltype = expr;
                }
                if matches!(
                    ltype.node(),
                    ExprNode::ForallE { .. } | ExprNode::Sort { .. }
                ) {
                    continue;
                }
                let (lhead, largs) = operators::spine(ltype);
                if let ExprNode::Const { name, .. } = lhead.node()
                    && matches!(self.txn.env.find(name), Some(ConstantInfo::Induct(_)))
                {
                    if target_is_eq && *name != Name::from_components(["Eq"]) {
                        continue;
                    }
                    if target_is_heq && *name != Name::from_components(["HEq"]) {
                        continue;
                    }
                    if let Some(ref target_carrier) = target_eq_carrier
                        && let Some(local_alpha) = largs.first()
                    {
                        let (la_head, _) = operators::spine(local_alpha);
                        if let ExprNode::Const { name: la_name, .. } = la_head.node()
                            && matches!(self.txn.env.find(la_name), Some(ConstantInfo::Induct(_)))
                            && la_name != target_carrier
                        {
                            continue;
                        }
                    }
                    if target_is_eq && largs.len() == 3 {
                        if transparency == UnificationTransparency::Abbreviations
                            && let Some((ref tl_head, ref tr_head)) = target_eq_heads
                        {
                            let (ll_head, _) = operators::spine(&largs[1]);
                            let (lr_head, _) = operators::spine(&largs[2]);
                            if self.distinct_nonprop_projection_heads(&ll_head, tl_head)
                                || self.distinct_nonprop_projection_heads(&lr_head, tr_head)
                            {
                                continue;
                            }
                        } else if let Some((ref tl_nf, ref tr_nf)) = target_nat_whnf {
                            let lr_nf =
                                self.whnf_with_transparency(&largs[2], transparency, true)?;
                            if Self::distinct_stuck_nat_binop_heads(&lr_nf, tr_nf) {
                                continue;
                            }
                            let ll_nf =
                                self.whnf_with_transparency(&largs[1], transparency, true)?;
                            if Self::distinct_stuck_nat_binop_heads(&ll_nf, tl_nf) {
                                continue;
                            }
                        }
                    }
                }
            }
            if self.proof_types_match_with_budget(&local.type_, &target, budget)? {
                return Ok(Some(Expr::fvar(local.id.clone())));
            }
        }
        Ok(None)
    }

    fn congruence_spine(
        &mut self,
        expression: &Expr,
    ) -> Result<(Expr, Vec<Expr>), NatDefinitionElabError> {
        let mut head = expression.clone();
        let mut arguments = Vec::new();
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::MData { expr, .. } => head = expr.clone(),
                ExprNode::App { f, a } => {
                    arguments.push(a.clone());
                    head = f.clone();
                }
                _ => {
                    arguments.reverse();
                    return Ok((head, arguments));
                }
            }
        }
    }

    fn congruence_sort(&mut self, type_: &Expr) -> Result<Level, NatDefinitionElabError> {
        let sort = self
            .known_type(type_)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let sort = self.whnf(&sort)?;
        let ExprNode::Sort { level } = sort.node() else {
            return Err(failure(SourceInferenceError::ExpectedType));
        };
        Ok(level.clone())
    }

    /// J into Prop. The caller supplies a proposition with an open endpoint,
    /// and a proof at the left endpoint; the result retains the actual witness.
    fn congruence_transport(
        &mut self,
        equation: &Equation,
        witness: Expr,
        conclusion: impl FnOnce(Expr) -> Expr,
        minor: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        let endpoint = FVarId(self.fresh_name()?);
        let variable = Expr::fvar(endpoint.clone());
        let witness_type = equality::equation(
            equation.level.clone(),
            equation.domain.clone(),
            equation.left.clone(),
            variable.clone(),
        );
        let inner = Expr::lam(
            Name::anonymous(),
            witness_type,
            conclusion(variable),
            BinderInfo::Default,
        )
        .abstract_fvar(&endpoint, 0)
        .map_err(|_| failure(SourceInferenceError::Scope))?;
        let motive = Expr::lam(
            endpoint.0,
            equation.domain.clone(),
            inner,
            BinderInfo::Default,
        );
        Ok([
            equation.domain.clone(),
            equation.left.clone(),
            motive,
            minor,
            equation.right.clone(),
            witness,
        ]
        .into_iter()
        .fold(
            Expr::const_(
                Name::from_components(["Eq", "rec"]),
                vec![Level::zero(), equation.level.clone()],
            ),
            Expr::app,
        ))
    }

    fn congruence_step(
        &mut self,
        goal: &ProofGoal,
    ) -> Result<Option<(Expr, Vec<ProofGoal>)>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let target = self.whnf(&goal.target)?;
        let (u, alpha, left, right, heterogeneous) =
            if let Some((u, a, l, r)) = equality_target(&target) {
                (u, a, l, r, false)
            } else if let Some((u, a, l, _, r)) = equality::heterogeneous_target(&target) {
                (u, a, l, r, true)
            } else {
                return Ok(None);
            };
        let before = Box::new(self.clone());
        let (mut value, children) = match self.congruence_application(&left, &right)? {
            AppCongr::Matched(value, children) => (value, children),
            AppCongr::NeedsDependent => {
                restore(self, &before);
                let Some((value, children)) =
                    self.congruence_dependent_application(&left, &right)?
                else {
                    restore(self, &before);
                    return if heterogeneous {
                        Ok(None)
                    } else {
                        self.congruence_implication(&Equation {
                            level: u,
                            domain: alpha,
                            left,
                            right,
                        })
                    };
                };
                let value = if heterogeneous {
                    value
                } else {
                    [alpha, left, right, value].into_iter().fold(
                        Expr::const_(Name::from_components(["eq_of_heq"]), vec![u]),
                        Expr::app,
                    )
                };
                return Ok(Some((value, children)));
            }
            AppCongr::Inapplicable => {
                restore(self, &before);
                return if heterogeneous {
                    Ok(None)
                } else {
                    self.congruence_implication(&Equation {
                        level: u,
                        domain: alpha,
                        left,
                        right,
                    })
                };
            }
        };
        if heterogeneous {
            let equation = Equation {
                level: u.clone(),
                domain: alpha.clone(),
                left: left.clone(),
                right,
            };
            let minor = [alpha.clone(), left.clone()].into_iter().fold(
                Expr::const_(Name::from_components(["HEq", "refl"]), vec![u.clone()]),
                Expr::app,
            );
            value = self.congruence_transport(
                &equation,
                value,
                |right| {
                    [alpha.clone(), left.clone(), alpha.clone(), right]
                        .into_iter()
                        .fold(
                            Expr::const_(Name::from_components(["HEq"]), vec![u.clone()]),
                            Expr::app,
                        )
                },
                minor,
            )?;
        }
        Ok(Some((value, children)))
    }

    fn is_decidable_telescope(&mut self, type_: &Expr) -> Result<bool, NatDefinitionElabError> {
        let saved = self.txn.lctx.clone();
        let result = (|| {
            let mut current = type_.clone();
            loop {
                self.tick()?;
                current = self.whnf(&current)?;
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = current.node()
                else {
                    break;
                };
                let id = FVarId(self.fresh_name()?);
                self.txn.lctx.add_param(
                    id.clone(),
                    id.0.clone(),
                    binder_type.clone(),
                    *binder_info,
                );
                current = self.substitute(body, &Expr::fvar(id))?;
            }
            let mut head = &current;
            while let ExprNode::App { f, .. } = head.node() {
                self.tick()?;
                head = f;
            }
            Ok(matches!(
                head.node(),
                ExprNode::Const { name, .. } if name == &Name::from_components(["Decidable"])
            ))
        })();
        self.txn.lctx = saved;
        result
    }

    fn collect_fvar_indices(
        &mut self,
        expr: &Expr,
        index_by_id: &std::collections::HashMap<FVarId, usize>,
    ) -> Result<std::collections::HashSet<usize>, NatDefinitionElabError> {
        let mut found = std::collections::HashSet::new();
        let mut stack = vec![expr];
        while let Some(node) = stack.pop() {
            self.tick()?;
            match node.node() {
                ExprNode::FVar { id } => {
                    if let Some(&index) = index_by_id.get(id) {
                        found.insert(index);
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
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    stack.push(expr);
                }
                ExprNode::BVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Const { .. }
                | ExprNode::MVar { .. }
                | ExprNode::Lit { .. } => {}
            }
        }
        Ok(found)
    }

    /// Mirror `Lean/Meta/CongrTheorems.lean` (`getCongrSimpKinds`, `shouldUseSubsingletonInst`,
    /// and `fixKindsForDependencies`): mark non-explicit `Decidable` instance parameters that
    /// depend on an earlier non-result-dependency `.eq` parameter as subsingleton instances.
    pub(super) fn congruence_subsingleton_decidable_mask(
        &mut self,
        head_type: &Expr,
        arity: usize,
    ) -> Result<Vec<bool>, NatDefinitionElabError> {
        if arity == 0
            || self
                .txn
                .env
                .find(&Name::from_components(["Decidable"]))
                .is_none()
            || self
                .txn
                .env
                .find(&Name::from_components(["Subsingleton"]))
                .is_none()
            || self
                .txn
                .env
                .find(&Name::from_components(["Subsingleton", "elim"]))
                .is_none()
        {
            return Ok(vec![false; arity]);
        }
        // Fast pre-scan: `ParamKind::SubsingletonInst` is only ever assigned to
        // a non-`Default` binder whose telescope head reduces to `Decidable`.
        // When `head_type` already exposes `arity` explicit `ForallE` binders
        // and every non-`Default` binder's syntactic telescope head is a
        // non-`Decidable` rigid constant or sort, no parameter can be a
        // `Decidable` instance.
        {
            let decidable_name = Name::from_components(["Decidable"]);
            let mut cursor = head_type;
            let mut maybe_has_decidable = false;
            for _ in 0..arity {
                while let ExprNode::MData { expr, .. } = cursor.node() {
                    cursor = expr;
                }
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = cursor.node()
                else {
                    maybe_has_decidable = true;
                    break;
                };
                if !matches!(binder_info, BinderInfo::Default) {
                    let mut inner = binder_type;
                    loop {
                        while let ExprNode::MData { expr, .. } = inner.node() {
                            inner = expr;
                        }
                        match inner.node() {
                            ExprNode::ForallE { body, .. } => inner = body,
                            ExprNode::App { f, .. } => inner = f,
                            _ => break,
                        }
                    }
                    let cannot_be_decidable = match inner.node() {
                        ExprNode::Sort { .. } => true,
                        ExprNode::Const { name, .. } if *name != decidable_name => matches!(
                            self.txn.env.find(name),
                            Some(
                                ConstantInfo::Induct(_)
                                    | ConstantInfo::Ctor(_)
                                    | ConstantInfo::Axiom(_)
                                    | ConstantInfo::Quot(_)
                                    | ConstantInfo::Opaque(_)
                            )
                        ),
                        _ => false,
                    };
                    if !cannot_be_decidable {
                        maybe_has_decidable = true;
                        break;
                    }
                }
                cursor = body;
            }
            if !maybe_has_decidable {
                return Ok(vec![false; arity]);
            }
        }
        #[derive(Clone, Copy)]
        enum ParamKind {
            Fixed,
            Eq,
            Cast,
            SubsingletonInst,
        }
        let saved = self.txn.lctx.clone();
        let result = (|| {
            let mut current = head_type.clone();
            let mut index_by_id = std::collections::HashMap::with_capacity(arity);
            let mut is_prop = Vec::with_capacity(arity);
            let mut is_dec_inst = Vec::with_capacity(arity);
            let mut is_inst_implicit = Vec::with_capacity(arity);
            let mut back_deps = Vec::with_capacity(arity);
            for i in 0..arity {
                self.tick()?;
                current = self.whnf(&current)?;
                let ExprNode::ForallE {
                    binder_type,
                    body,
                    binder_info,
                    ..
                } = current.node()
                else {
                    return Ok(vec![false; arity]);
                };
                is_prop.push(self.congruence_sort(binder_type)?.is_zero());
                is_dec_inst.push(
                    !matches!(binder_info, BinderInfo::Default)
                        && self.is_decidable_telescope(binder_type)?,
                );
                is_inst_implicit.push(matches!(binder_info, BinderInfo::InstImplicit));
                back_deps.push(self.collect_fvar_indices(binder_type, &index_by_id)?);
                let id = FVarId(self.fresh_name()?);
                index_by_id.insert(id.clone(), i);
                self.txn.lctx.add_param(
                    id.clone(),
                    id.0.clone(),
                    binder_type.clone(),
                    *binder_info,
                );
                current = self.substitute(body, &Expr::fvar(id))?;
            }
            let result_deps = self.collect_fvar_indices(&current, &index_by_id)?;
            let mut kinds = Vec::with_capacity(arity);
            for i in 0..arity {
                let kind = if result_deps.contains(&i) {
                    ParamKind::Fixed
                } else if is_prop[i] {
                    ParamKind::Cast
                } else if is_dec_inst[i] {
                    if back_deps[i]
                        .iter()
                        .any(|&j| matches!(kinds[j], ParamKind::Eq))
                    {
                        ParamKind::SubsingletonInst
                    } else {
                        ParamKind::Fixed
                    }
                } else if is_inst_implicit[i] {
                    ParamKind::Fixed
                } else {
                    ParamKind::Eq
                };
                kinds.push(kind);
            }
            for i in 0..arity {
                for j in (i + 1)..arity {
                    if back_deps[j].contains(&i)
                        && matches!(kinds[j], ParamKind::Eq | ParamKind::Fixed)
                    {
                        kinds[i] = ParamKind::Fixed;
                        break;
                    }
                }
            }
            Ok(kinds
                .into_iter()
                .map(|kind| matches!(kind, ParamKind::SubsingletonInst))
                .collect())
        })();
        self.txn.lctx = saved;
        result
    }

    pub(super) fn congruence_subsingleton_instance(
        &mut self,
        domain: &Expr,
        level: &Level,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let subsingleton_name = Name::from_components(["Subsingleton"]);
        let elim_name = Name::from_components(["Subsingleton", "elim"]);
        if self.txn.env.find(&subsingleton_name).is_none()
            || self.txn.env.find(&elim_name).is_none()
        {
            return Ok(None);
        }
        let target = Expr::app(
            Expr::const_(subsingleton_name, vec![level.clone()]),
            domain.clone(),
        );
        let mut trial = self.clone();
        let result = (|| {
            let hole = trial.instance_hole(target)?;
            let ExprNode::MVar { id } = hole.node() else {
                return Ok(None);
            };
            let registry = trial
                .registry_cache
                .read_with_scopes(&trial.txn.env, &trial.source_scope.instance_scopes)
                .map_err(|problem| failure(SourceInferenceError::InstanceRegistry(problem)))?;
            match trial.search_instance(id.clone(), &registry)? {
                super::super::instances::SearchResult::Solved => {
                    let value = trial.instantiate(&hole)?;
                    if value.has_expr_mvar() || value.has_level_mvar() {
                        return Ok(None);
                    }
                    Ok(Some(value))
                }
                super::super::instances::SearchResult::Failed
                | super::super::instances::SearchResult::Stuck => Ok(None),
            }
        })();
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match result {
            Ok(inst) => Ok(inst),
            Err(err) if !backtrack::recoverable(&err) => Err(err),
            Err(_) => Ok(None),
        }
    }

    pub(super) fn congruence_subsingleton_elim(
        level: Level,
        domain: Expr,
        instance: Expr,
        left: Expr,
        right: Expr,
    ) -> Expr {
        [domain, instance, left, right].into_iter().fold(
            Expr::const_(Name::from_components(["Subsingleton", "elim"]), vec![level]),
            Expr::app,
        )
    }

    fn distinct_nonprop_projection_heads(&self, left: &Expr, right: &Expr) -> bool {
        let (ExprNode::Const { name: n1, .. }, ExprNode::Const { name: n2, .. }) =
            (left.node(), right.node())
        else {
            return false;
        };
        if n1 == n2 {
            return false;
        }
        let proj_sig = |name: &Name| -> Option<(usize, Name, u64)> {
            let ConstantInfo::Defn(defn) = self.txn.env.find(name)? else {
                return None;
            };
            let mut val = &defn.value;
            let mut lam_depth = 0usize;
            while let ExprNode::Lam { body, .. } = val.node() {
                lam_depth += 1;
                val = body;
            }
            let ExprNode::Proj {
                struct_name,
                idx,
                expr,
            } = val.node()
            else {
                return None;
            };
            if !matches!(expr.node(), ExprNode::BVar { idx: 0 }) {
                return None;
            }
            if !matches!(
                self.txn.env.find(struct_name),
                Some(ConstantInfo::Induct(_))
            ) {
                return None;
            }
            // Ensure the projected field is not a proof (which could be
            // equated by proof irrelevance): check that after `lam_depth`
            // binders the result type is a function type whose codomain is
            // a non-Prop type parameter or sort (e.g. `HAdd.hAdd`/`HSub.hSub`).
            let mut ty = &defn.base.type_;
            let mut non_prop_type_param_depths = Vec::new();
            for depth in 0..lam_depth {
                let ExprNode::ForallE {
                    binder_type, body, ..
                } = ty.node()
                else {
                    return None;
                };
                // Unwrap `outParam` / `semiOutParam` / `optParam` wrappers
                // around type parameters (e.g. `HAdd.{u,v,w} {α : Type u} {β : Type v} {γ : outParam (Type w)}`).
                let mut bt = binder_type.clone();
                loop {
                    while let ExprNode::MData { expr, .. } = bt.node() {
                        bt = expr.clone();
                    }
                    let (bhead, bargs) = operators::spine(&bt);
                    if let ExprNode::Const { name: bname, .. } = bhead.node()
                        && (*bname == Name::from_components(["outParam"])
                            || *bname == Name::from_components(["semiOutParam"]))
                        && bargs.len() == 1
                    {
                        bt = bargs[0].clone();
                    } else if let ExprNode::Const { name: bname, .. } = bhead.node()
                        && *bname == Name::from_components(["optParam"])
                        && bargs.len() == 2
                    {
                        bt = bargs[0].clone();
                    } else {
                        break;
                    }
                }
                if matches!(
                    bt.node(),
                    ExprNode::Sort { level } if level.is_never_zero()
                ) {
                    non_prop_type_param_depths.push(depth);
                }
                ty = body;
            }
            let mut result_depth = lam_depth;
            while let ExprNode::ForallE { body, .. } = ty.node() {
                result_depth += 1;
                ty = body;
            }
            let guaranteed_non_prop = match ty.node() {
                ExprNode::Sort { .. } => true,
                ExprNode::BVar { idx } => {
                    let binder_pos = result_depth.checked_sub(1 + *idx as usize);
                    binder_pos.is_some_and(|pos| non_prop_type_param_depths.contains(&pos))
                }
                _ => false,
            };
            guaranteed_non_prop.then(|| (lam_depth, struct_name.clone(), *idx))
        };
        let (Some((d1, s1, i1)), Some((d2, s2, i2))) = (proj_sig(n1), proj_sig(n2)) else {
            return false;
        };
        d1 == d2 && (s1 != s2 || i1 != i2)
    }

    /// Sound fast-reject for two `Default`-WHNF'd `Nat` terms whose stuck heads
    /// cannot be K1-definitionally equal: `Nat.sub` (`Nat.rec` with `Nat.pred`
    /// minor), `Nat.div`/`Nat.mod` (`WellFounded.fix`), `Nat.add`/`Nat.mul`
    /// (`Nat.rec` with `Nat.succ`/`Nat.add` minors), and `0` vs `Nat.succ`.
    /// Note that `Nat.add` and `Nat.mul` are intentionally NOT separated here
    /// because `Nat.add 0 n` and `Nat.mul 1 n` reduce to `Nat.rec 0 (λ _ ih => Nat.succ ih) n`.
    fn distinct_stuck_nat_binop_heads(left: &Expr, right: &Expr) -> bool {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum NatWhnfHead {
            Zero,
            Succ,
            AddOrMul,
            Sub,
            Div,
            Mod,
        }
        let classify = |mut expr: &Expr| -> Option<NatWhnfHead> {
            while let ExprNode::MData { expr: inner, .. } = expr.node() {
                expr = inner;
            }
            match expr.node() {
                ExprNode::Lit {
                    literal: Literal::Nat(n),
                } => Some(if n.limbs_le().is_empty() {
                    NatWhnfHead::Zero
                } else {
                    NatWhnfHead::Succ
                }),
                _ => {
                    let (head, args) = operators::spine(expr);
                    let ExprNode::Const { name, .. } = head.node() else {
                        return None;
                    };
                    if *name == Name::from_components(["Nat", "zero"]) && args.is_empty() {
                        Some(NatWhnfHead::Zero)
                    } else if *name == Name::from_components(["Nat", "succ"]) && args.len() == 1 {
                        Some(NatWhnfHead::Succ)
                    } else if (*name == Name::from_components(["Nat", "add"])
                        || *name == Name::from_components(["Nat", "mul"]))
                        && args.len() == 2
                    {
                        Some(NatWhnfHead::AddOrMul)
                    } else if *name == Name::from_components(["Nat", "sub"]) && args.len() == 2 {
                        Some(NatWhnfHead::Sub)
                    } else if *name == Name::from_components(["Nat", "div"]) && args.len() == 2 {
                        Some(NatWhnfHead::Div)
                    } else if *name == Name::from_components(["Nat", "mod"]) && args.len() == 2 {
                        Some(NatWhnfHead::Mod)
                    } else {
                        None
                    }
                }
            }
        };
        let (Some(h1), Some(h2)) = (classify(left), classify(right)) else {
            return false;
        };
        if h1 == h2 {
            return false;
        }
        use NatWhnfHead::{Div, Mod, Sub, Succ, Zero};
        matches!(
            (h1, h2),
            (Zero, Succ) | (Succ, Zero) | (Sub | Div | Mod, _) | (_, Sub | Div | Mod)
        )
    }

    fn congruence_application(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<AppCongr, NatDefinitionElabError> {
        let (mut left, left_args) = self.congruence_spine(left)?;
        let (mut right, right_args) = self.congruence_spine(right)?;
        if left_args.is_empty() || left_args.len() != right_args.len() {
            return Ok(AppCongr::Inapplicable);
        }
        if self.distinct_nonprop_projection_heads(&left, &right) {
            return Ok(AppCongr::Inapplicable);
        }
        let mut abbrev_budget = UnificationBudget::new(self.kernel);
        abbrev_budget.transparency = UnificationTransparency::Abbreviations;
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::Default;
        if left != right && !self.proof_types_match_with_budget(&left, &right, budget)? {
            return Ok(AppCongr::Inapplicable);
        }
        let mut type_ = self
            .known_type(&left)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let subsingleton_mask =
            self.congruence_subsingleton_decidable_mask(&type_, left_args.len())?;
        let mut value: Option<(Level, Expr)> = None;
        let mut children = Vec::new();
        for ((a, b), is_subsingleton_inst) in
            left_args.into_iter().zip(right_args).zip(subsingleton_mask)
        {
            self.tick()?;
            let function_type = self.whnf(&type_)?;
            let ExprNode::ForallE {
                binder_type: domain,
                body,
                ..
            } = function_type.node()
            else {
                return Ok(AppCongr::Inapplicable);
            };
            // Mirror Lean 4's `MVarId.congrN`: only run `Default` transparency
            // defeq here when the parameter is dependent (so we know whether to
            // stay homogeneous vs switch to dependent congruence). Non-dependent
            // arguments check syntactic equality / `Abbreviations` here and let
            // `congruence_frontier` run `Default` closure only at leaves.
            let same = if a == b {
                true
            } else if body.has_loose_bvars() {
                self.proof_types_match_with_budget(&a, &b, budget)?
            } else {
                let (a_head, _) = operators::spine(&a);
                let (b_head, _) = operators::spine(&b);
                !self.distinct_nonprop_projection_heads(&a_head, &b_head)
                    && self.proof_types_match_with_budget(&a, &b, abbrev_budget)?
            };
            // Varying a dependent argument requires heterogeneous transport of
            // later arguments/results. Never manufacture an Eq at unequal types.
            if !same && body.has_loose_bvars() {
                return Ok(AppCongr::NeedsDependent);
            }
            let range = self.substitute(body, &a)?;
            let next_left = Expr::app(left.clone(), a.clone());
            if same && value.is_none() {
                left = next_left;
                right = Expr::app(right, b);
                type_ = range;
                continue;
            }
            let range_level = self.congruence_sort(&range)?;
            let mut next_value = match value {
                Some((level, prev_value)) => {
                    let function_equation = Equation {
                        level,
                        domain: type_.clone(),
                        left,
                        right: right.clone(),
                    };
                    let minor = equality::reflexivity(
                        range_level.clone(),
                        range.clone(),
                        next_left.clone(),
                    );
                    self.congruence_transport(
                        &function_equation,
                        prev_value,
                        |f| {
                            equality::equation(
                                range_level.clone(),
                                range.clone(),
                                next_left.clone(),
                                Expr::app(f, a.clone()),
                            )
                        },
                        minor,
                    )?
                }
                None => {
                    // All preceding arguments (and the head) are definitionally
                    // equal, so `left a ≡ right a` and `Eq.refl (left a)` is
                    // already a proof of `next_left = right a`.
                    equality::reflexivity(range_level.clone(), range.clone(), next_left.clone())
                }
            };
            if !same {
                let domain_level = self.congruence_sort(domain)?;
                let equation = Equation {
                    level: domain_level.clone(),
                    domain: domain.clone(),
                    left: a.clone(),
                    right: b.clone(),
                };
                let witness = if is_subsingleton_inst
                    && let Some(instance) =
                        self.congruence_subsingleton_instance(domain, &domain_level)?
                {
                    Self::congruence_subsingleton_elim(
                        domain_level,
                        domain.clone(),
                        instance,
                        a,
                        b.clone(),
                    )
                } else {
                    let (witness, child) = self.proof_goal(equation.target())?;
                    children.push(child);
                    witness
                };
                next_value = self.congruence_transport(
                    &equation,
                    witness,
                    |argument| {
                        equality::equation(
                            range_level.clone(),
                            range.clone(),
                            next_left.clone(),
                            Expr::app(right.clone(), argument),
                        )
                    },
                    next_value,
                )?;
            }
            left = next_left;
            right = Expr::app(right, b);
            type_ = range;
            value = Some((range_level, next_value));
        }
        let value = match value {
            Some((_, value)) => value,
            None => {
                let level = self.congruence_sort(&type_)?;
                equality::reflexivity(level, type_, left)
            }
        };
        Ok(AppCongr::Matched(value, children))
    }
}
