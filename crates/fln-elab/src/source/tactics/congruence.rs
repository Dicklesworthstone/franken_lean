//! Native congruence builds ordinary Eq.rec proofs, never equality verdicts.
//!
//! One depth step decomposes an entire application spine, not one curried App.
//! Independent arguments use a small homogeneous proof. Dependent telescopes
//! use a generated heterogeneous theorem with complete suffix motives; neither
//! lane changes the kernel's conversion rules or admits unchecked evidence.
use super::*;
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
    *context = before.clone();
    context.txn.budget.heartbeats_consumed = spent;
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

    /// The two congrPre phases have deliberately different transparency.
    /// A failed comparison is transactional and a resource stop is not false.
    fn congruence_close(
        &mut self,
        goal: &ProofGoal,
        transparency: UnificationTransparency,
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        if transparency == UnificationTransparency::Abbreviations
            && let Some(value) = self.automatic_reflexivity_candidate(goal, true)?
        {
            return Ok(Some(value));
        }
        let target = self.whnf_with_transparency(&goal.target, transparency, true)?;
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = transparency;
        if let Some((u, alpha, left, right)) = equality_target(&target) {
            if self.proof_types_match_with_budget(&left, &right, budget)? {
                return Ok(Some(equality::reflexivity(u, alpha, left)));
            }
        } else if let Some((u, alpha, left, beta, right)) = equality::heterogeneous_target(&target)
            && self.proof_types_match_with_budget(&alpha, &beta, budget)?
            && self.proof_types_match_with_budget(&left, &right, budget)?
        {
            return Ok(Some([alpha, left].into_iter().fold(
                Expr::const_(Name::from_components(["HEq", "refl"]), vec![u]),
                Expr::app,
            )));
        }
        for local in goal.lctx.decls().iter().rev() {
            self.tick()?;
            if !self.is_matrix_hypothesis(local)
                && self.proof_types_match_with_budget(&local.type_, &target, budget)?
            {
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
            Some(result) => result,
            None => {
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

    fn congruence_application(
        &mut self,
        left: &Expr,
        right: &Expr,
    ) -> Result<Option<(Expr, Vec<ProofGoal>)>, NatDefinitionElabError> {
        let (mut left, left_args) = self.congruence_spine(left)?;
        let (mut right, right_args) = self.congruence_spine(right)?;
        if left_args.is_empty() || left_args.len() != right_args.len() {
            return Ok(None);
        }
        let mut budget = UnificationBudget::new(self.kernel);
        budget.transparency = UnificationTransparency::Default;
        if !self.proof_types_match_with_budget(&left, &right, budget)? {
            return Ok(None);
        }
        let mut type_ = self
            .known_type(&left)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let subsingleton_mask =
            self.congruence_subsingleton_decidable_mask(&type_, left_args.len())?;
        let mut level = self.congruence_sort(&type_)?;
        let mut value = equality::reflexivity(level.clone(), type_.clone(), left.clone());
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
                return Ok(None);
            };
            let same = self.proof_types_match_with_budget(&a, &b, budget)?;
            // Varying a dependent argument requires heterogeneous transport of
            // later arguments/results. Never manufacture an Eq at unequal types.
            if !same && body.has_loose_bvars() {
                return Ok(None);
            }
            let range = self.substitute(body, &a)?;
            let range_level = self.congruence_sort(&range)?;
            let next_left = Expr::app(left.clone(), a.clone());
            let function_equation = Equation {
                level,
                domain: type_.clone(),
                left,
                right: right.clone(),
            };
            let minor =
                equality::reflexivity(range_level.clone(), range.clone(), next_left.clone());
            value = self.congruence_transport(
                &function_equation,
                value,
                |f| {
                    equality::equation(
                        range_level.clone(),
                        range.clone(),
                        next_left.clone(),
                        Expr::app(f, a.clone()),
                    )
                },
                minor,
            )?;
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
                value = self.congruence_transport(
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
                    value,
                )?;
            }
            left = next_left;
            right = Expr::app(right, b);
            type_ = range;
            level = range_level;
        }
        Ok(Some((value, children)))
    }
}
