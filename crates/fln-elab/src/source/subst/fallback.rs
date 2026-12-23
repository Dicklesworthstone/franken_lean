//! Motive well-typedness check and `by subst; exact` fallback for `h ▸ e`
//! (`elabSubst`, vendored `Lean/Elab/BuiltinNotation.lean:438-538`).
//!
//! When abstracting an equality endpoint out of the expected type leaves an
//! ill-typed `Eq.rec` motive (for example because the expected type mentions the
//! equality proof `h` itself, as in `List.hasDecEq.go`), Lean falls back to
//! `subst` on a free-variable endpoint so dependent locals and the equality
//! hypothesis are reverted into the motive together.
use super::*;
use std::collections::{BTreeSet, HashSet};

impl Context {
    /// Check `Meta.isTypeCorrect motive` by closing `motive` and its expected
    /// type over only the transitively referenced locals and asking K1 under the
    /// ambient reducibility table. Any unresolved metavariable defers to final
    /// admission; any kernel non-answer (`Inconclusive`/`InternalFault`)
    /// propagates untouched (FL-INV-07).
    pub(in crate::source) fn substitution_motive_is_type_correct(
        &mut self,
        motive: &Expr,
        motive_type: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let mut value = self.instantiate(motive)?;
        let mut expected = self.instantiate(motive_type)?;
        if value.has_expr_mvar() || expected.has_expr_mvar() {
            return Ok(true);
        }
        let mut needed = self.elimination_reads(&value)?;
        needed.extend(self.elimination_reads(&expected)?);
        for local in self.txn.lctx.decls().to_vec().into_iter().rev() {
            self.tick()?;
            if !needed.remove(&local.id) {
                continue;
            }
            let domain = self.instantiate(&local.type_)?;
            let def_value = local
                .value
                .as_ref()
                .map(|v| self.instantiate(v))
                .transpose()?;
            if domain.has_expr_mvar() || def_value.as_ref().is_some_and(|v| v.has_expr_mvar()) {
                return Ok(true);
            }
            needed.extend(self.elimination_reads(&domain)?);
            if let Some(def_value) = &def_value {
                needed.extend(self.elimination_reads(def_value)?);
            }
            let value_body = value
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let expected_body = expected
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            match def_value {
                Some(def_value) => {
                    value = Expr::let_e(
                        local.user_name.clone(),
                        domain.clone(),
                        def_value.clone(),
                        value_body,
                        false,
                    );
                    expected = Expr::let_e(
                        local.user_name.clone(),
                        domain,
                        def_value,
                        expected_body,
                        false,
                    );
                }
                None => {
                    value = Expr::lam(
                        local.user_name.clone(),
                        domain.clone(),
                        value_body,
                        local.binder_info,
                    );
                    expected = Expr::forall_e(
                        local.user_name.clone(),
                        domain,
                        expected_body,
                        local.binder_info,
                    );
                }
            }
        }
        if !needed.is_empty() || value.has_fvar() || expected.has_fvar() {
            return Ok(false);
        }
        let level_params = if value.has_level_mvar() || expected.has_level_mvar() {
            // Generalize open universe metavariables (such as auto-bound `{α : Type ?u}`)
            // into rigid parameters for K1 so `substitution_motive_is_type_correct`
            // rejects ill-typed motives just as Lean 4's `Meta.isTypeCorrect` does.
            let mut sources = Vec::new();
            for root in [&value, &expected] {
                for source in tactics::decision::level_sources_in_order(root, || self.tick())? {
                    if !sources.contains(&source) {
                        sources.push(source);
                    }
                }
            }
            let levels: Vec<_> = sources
                .iter()
                .enumerate()
                .map(|(index, _)| Name::str(Name::anonymous(), format!("u_{}", index + 1)))
                .collect();
            let mut old_params = Vec::new();
            let mut new_param_levels = Vec::new();
            let mut uctx = crate::universe::UniverseStore::new();
            for (source, level_name) in sources.iter().zip(levels.iter()) {
                match source {
                    tactics::decision::LevelSource::Param(name) => {
                        old_params.push(name.clone());
                        new_param_levels.push(Level::param(level_name.clone()));
                    }
                    tactics::decision::LevelSource::MVar(id) => {
                        uctx.assign(id.clone(), Level::param(level_name.clone()));
                    }
                }
            }
            if !old_params.is_empty() {
                value = self.instantiate_params(&value, &old_params, &new_param_levels)?;
                expected = self.instantiate_params(&expected, &old_params, &new_param_levels)?;
            }
            if value.has_level_mvar() {
                value = uctx
                    .instantiate_expr(&value)
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
            }
            if expected.has_level_mvar() {
                expected = uctx
                    .instantiate_expr(&expected)
                    .map_err(|_| failure(SourceInferenceError::ResourceLimit))?;
            }
            levels
        } else {
            self.collect_level_params(&[&value, &expected])?
        };
        let remaining = if self.txn.budget.max_heartbeats == 0 {
            u64::MAX
        } else {
            self.txn
                .budget
                .max_heartbeats
                .saturating_sub(self.txn.budget.heartbeats_consumed)
        };
        let kernel = self
            .kernel
            .narrowed(self.kernel.steps.min(remaining), self.kernel.depth);
        let reducibility = crate::reducibility::table(&self.txn.env).map_err(|error| {
            failure(SourceInferenceError::Unification(Box::new(
                UnificationError::Reducibility(error),
            )))
        })?;
        let outcome = fln_kernel::check_type_with_unfolding(
            &self.txn.env,
            &level_params,
            &value,
            &expected,
            kernel,
            fln_kernel::DefEqUnfolding {
                opaque_definitions: reducibility.opaque_definitions(),
                unfold_theorems: false,
                allow_unsafe: self.txn.allow_unsafe,
            },
        );
        let consumed = match &outcome {
            Outcome::Complete(Verdict::Accepted { consumption })
            | Outcome::Complete(Verdict::Rejected { consumption, .. }) => consumption.steps_used,
            Outcome::Inconclusive(problem) => match &problem.cause {
                fln_core::outcome::InconclusiveCause::ResourceExhausted { usage }
                    if matches!(usage.reason, fln_core::diag::ResourceReason::ExecutionSteps) =>
                {
                    usage.observed
                }
                _ => 0,
            },
            _ => 0,
        };
        self.txn.budget.heartbeats_consumed =
            self.txn.budget.heartbeats_consumed.saturating_add(consumed);
        match outcome {
            Outcome::Complete(Verdict::Accepted { .. }) => Ok(true),
            Outcome::Complete(Verdict::Rejected { .. }) => Ok(false),
            outcome => Err(failure(SourceInferenceError::TypeObligation(Box::new(
                outcome,
            )))),
        }
    }

    fn collect_level_params(
        &mut self,
        roots: &[&Expr],
    ) -> Result<Vec<Name>, NatDefinitionElabError> {
        let mut params = BTreeSet::new();
        let mut expressions: Vec<&Expr> = roots.to_vec();
        let mut seen_exprs = HashSet::new();
        let mut levels = Vec::new();
        while let Some(expr) = expressions.pop() {
            self.tick()?;
            if !seen_exprs.insert(expr.allocation_identity()) {
                continue;
            }
            match expr.node() {
                ExprNode::Sort { level } => levels.push(level),
                ExprNode::Const { levels: ls, .. } => levels.extend(ls),
                ExprNode::App { f, a } => expressions.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => expressions.extend([binder_type, body]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => expressions.extend([type_, value, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    expressions.push(expr)
                }
                _ => {}
            }
        }
        let mut seen_levels = HashSet::new();
        while let Some(level) = levels.pop() {
            self.tick()?;
            if !seen_levels.insert(std::ptr::from_ref(level)) {
                continue;
            }
            match level.view() {
                fln_core::level::LevelView::Param(name) => {
                    params.insert(name.clone());
                }
                fln_core::level::LevelView::Succ(inner) => levels.push(inner),
                fln_core::level::LevelView::Max(a, b) | fln_core::level::LevelView::IMax(a, b) => {
                    levels.extend([a, b])
                }
                _ => {}
            }
        }
        Ok(params.into_iter().collect())
    }

    /// `isSubstCandidate` (`Lean/Elab/BuiltinNotation.lean:439-443`): `lhs` is a
    /// non-`let` free variable in scope and `rhs` does not depend on it.
    pub(super) fn is_subst_candidate(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<bool, NatDefinitionElabError> {
        let lhs = self.substitution_endpoint(lhs)?;
        let ExprNode::FVar { id } = lhs.node() else {
            return Ok(false);
        };
        let Some(local) = self.txn.lctx.find(id) else {
            return Ok(false);
        };
        if local.value.is_some() {
            return Ok(false);
        }
        Ok(!self.elimination_reads(rhs)?.contains(id))
    }

    /// Execute `withLocalIdentFor heq; withLocalIdentFor h; by subst heq; exact h`
    /// directly in the native elaborator (`BuiltinNotation.lean:508-519`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn substitution_via_subst(
        &mut self,
        orig_proof: Expr,
        orig_heq_type: Expr,
        expected: &Expr,
        resolved_operand: Option<Typed>,
        operand_syntax: &Syntax,
        prefer_right: bool,
    ) -> Result<Typed, NatDefinitionElabError> {
        let saved_lctx = self.txn.lctx.clone();
        let mut trial = self.clone();
        let outcome = trial.substitution_via_subst_inner(
            orig_proof,
            orig_heq_type,
            expected,
            resolved_operand,
            operand_syntax,
            prefer_right,
            saved_lctx,
        );
        self.txn.budget.heartbeats_consumed = trial.txn.budget.heartbeats_consumed;
        match outcome {
            Ok(term) => {
                *self = trial;
                Ok(term)
            }
            Err(error) => Err(error),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn substitution_via_subst_inner(
        &mut self,
        orig_proof: Expr,
        orig_heq_type: Expr,
        expected: &Expr,
        resolved_operand: Option<Typed>,
        operand_syntax: &Syntax,
        prefer_right: bool,
        saved_lctx: LocalContext,
    ) -> Result<Typed, NatDefinitionElabError> {
        let orig_proof = self.instantiate(&orig_proof)?;
        let orig_heq_type = self.instantiate(&orig_heq_type)?;

        // `withLocalIdentFor heqStx heq`
        let (witness_id, wrap_heq) = match orig_proof.node() {
            ExprNode::FVar { id } if self.txn.lctx.find(id).is_some() => (id.clone(), None),
            _ => {
                let mut aux = self.equality_local(orig_heq_type.clone())?;
                aux.index = self.txn.lctx.len();
                let id = aux.id.clone();
                tactics::eliminate::add_local(&mut self.txn.lctx, &aux);
                (id, Some((aux, orig_proof)))
            }
        };

        // `withLocalIdentFor hStx h` when the operand already elaborated with no holes.
        let (prebound_op, wrap_op) = match resolved_operand {
            Some(op) => {
                let val = self.instantiate(&op.value)?;
                if !val.has_expr_mvar() && !val.has_level_mvar() {
                    match val.node() {
                        ExprNode::FVar { id } if self.txn.lctx.find(id).is_some() => {
                            (Some(id.clone()), None)
                        }
                        _ => match self.known_type(&val)? {
                            Some(op_type) => {
                                let op_type = self.instantiate(&op_type)?;
                                if !op_type.has_expr_mvar() && !op_type.has_level_mvar() {
                                    let mut aux = self.equality_local(op_type)?;
                                    aux.index = self.txn.lctx.len();
                                    let id = aux.id.clone();
                                    tactics::eliminate::add_local(&mut self.txn.lctx, &aux);
                                    (Some(id), Some((aux, val)))
                                } else {
                                    (None, None)
                                }
                            }
                            None => (None, None),
                        },
                    }
                } else {
                    (None, None)
                }
            }
            None => (None, None),
        };

        let pre_subst_lctx = self.txn.lctx.clone();
        let witness = pre_subst_lctx
            .find(&witness_id)
            .cloned()
            .ok_or_else(|| refuse(SubstError::BadMotive))?;
        let witness_type = self.whnf(&witness.type_)?;
        let Some(Equality {
            level,
            alpha,
            lhs: left,
            rhs: right,
        }) = equality(&witness_type)
        else {
            return Err(refuse(SubstError::BadMotive));
        };
        let left_var = self.substitution_endpoint(&left)?;
        let right_var = self.substitution_endpoint(&right)?;
        let orientations = if prefer_right {
            [(&right_var, &left, false), (&left_var, &right, true)]
        } else {
            [(&left_var, &right, true), (&right_var, &left, false)]
        };
        let mut selected = None;
        for (candidate, replacement, reverse) in orientations {
            let ExprNode::FVar { id } = candidate.node() else {
                continue;
            };
            if let Some(removed) =
                self.substitution_orientation(id, &witness_id, replacement, &pre_subst_lctx)?
            {
                selected = Some((id.clone(), replacement.clone(), reverse, removed));
                break;
            }
        }
        let Some((variable, replacement, reverse, removed)) = selected else {
            return Err(refuse(SubstError::BadMotive));
        };

        let reverted: Vec<_> = pre_subst_lctx
            .decls()
            .iter()
            .filter(|local| {
                removed.contains(&local.id)
                    && local.id != variable
                    && !self.is_private_self(&local.id)
            })
            .cloned()
            .collect();
        let mut retained = LocalContext::new();
        for local in pre_subst_lctx.decls() {
            if !removed.contains(&local.id) {
                tactics::eliminate::add_local(&mut retained, local);
            }
        }

        let expected_inst = self.instantiate(expected)?;
        let mut generalized = expected_inst.clone();
        for local in reverted.iter().rev() {
            generalized = self.close_equality_binder(local, generalized, false)?;
        }
        let gen_sort = self
            .known_type(&generalized)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let universe = self.sort_level(&Typed {
            value: generalized.clone(),
            type_: gen_sort,
        })?;
        let endpoint = self.equality_local(alpha.clone())?;
        let ev_local = self.equality_local(eq(
            &level,
            &alpha,
            replacement.clone(),
            Expr::fvar(endpoint.id.clone()),
        ))?;
        let motive_body = self.specialize_locals(
            &generalized,
            &[(variable.clone(), Expr::fvar(endpoint.id.clone()))],
        )?;
        let motive_body = self.close_equality_binder(&ev_local, motive_body, true)?;
        let motive = self.close_equality_binder(&endpoint, motive_body, true)?;

        let mut replacements = vec![(variable.clone(), replacement.clone())];
        self.txn.lctx = retained;
        let mut introduced = Vec::with_capacity(reverted.len());
        for local in &reverted {
            let name = if local.id == witness_id {
                Name::anonymous()
            } else {
                local.user_name.clone()
            };
            let type_ = self.specialize_locals(&local.type_, &replacements)?;
            let value = local
                .value
                .as_ref()
                .map(|v| self.specialize_locals(v, &replacements))
                .transpose()?;
            let id = FVarId(self.fresh_name()?);
            let fresh = LocalDecl {
                id: id.clone(),
                user_name: name,
                type_,
                value,
                binder_info: local.binder_info,
                index: self.txn.lctx.len(),
            };
            tactics::eliminate::add_local(&mut self.txn.lctx, &fresh);
            introduced.push(fresh);
            replacements.push((local.id.clone(), Expr::fvar(id)));
        }
        let child_target = self.specialize_locals(&expected_inst, &replacements)?;

        let child_term = match prebound_op {
            Some(old_op_id) => {
                let mapped = replacements
                    .iter()
                    .find_map(|(old, new_expr)| (*old == old_op_id).then(|| new_expr.clone()))
                    .unwrap_or_else(|| Expr::fvar(old_op_id));
                let ExprNode::FVar { id } = mapped.node() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                let op_type = self
                    .txn
                    .lctx
                    .find(id)
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?
                    .type_
                    .clone();
                let op_typed = self.finish_term(
                    Typed {
                        value: mapped,
                        type_: op_type,
                    },
                    Some(&child_target),
                )?;
                self.constrain_type(&op_typed.type_, &child_target)?;
                self.flush(false)?;
                self.instantiate(&op_typed.value)?
            }
            None => {
                let op_typed = self.term(operand_syntax, Some(child_target.clone()))?;
                let op_typed = self.finish_term(op_typed, Some(&child_target))?;
                self.constrain_type(&op_typed.type_, &child_target)?;
                self.flush(false)?;
                self.instantiate(&op_typed.value)?
            }
        };

        let mut minor_branch = child_term;
        for local in introduced.iter().rev() {
            minor_branch = self.close_equality_binder(local, minor_branch, true)?;
        }

        self.txn.lctx = pre_subst_lctx;
        let var_expr = Expr::fvar(variable);
        let evidence = if reverse {
            self.symm(
                &level,
                &alpha,
                &var_expr,
                &replacement,
                Expr::fvar(witness_id),
            )?
        } else {
            Expr::fvar(witness_id)
        };
        let mut result = [alpha, replacement, motive, minor_branch, var_expr, evidence]
            .into_iter()
            .fold(
                Expr::const_(Name::from_components(["Eq", "rec"]), vec![universe, level]),
                Expr::app,
            );
        for local in &reverted {
            if local.value.is_none() {
                result = Expr::app(result, Expr::fvar(local.id.clone()));
            }
        }
        if let Some((aux_op, op_val)) = wrap_op {
            let body = result
                .abstract_fvar(&aux_op.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            result = Expr::app(
                Expr::lam(aux_op.user_name, aux_op.type_, body, BinderInfo::Default),
                op_val,
            );
        }
        if let Some((aux_heq, heq_val)) = wrap_heq {
            let body = result
                .abstract_fvar(&aux_heq.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            result = Expr::app(
                Expr::lam(aux_heq.user_name, aux_heq.type_, body, BinderInfo::Default),
                heq_val,
            );
        }
        self.txn.lctx = saved_lctx;
        Ok(Typed {
            value: result,
            type_: expected_inst,
        })
    }
}
