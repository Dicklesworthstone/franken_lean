//! Custom `cases_eliminator` and `induction_eliminator` tactic execution.
//!
//! Selected declarations are ordinary admitted constants; every branch and
//! application term passes through the normal proof-state and kernel checkers.
use super::eliminate::{CaseBranches, PreTactic, PreTacticBody, add_local};
use super::*;
use std::collections::{HashMap, HashSet};

struct CustomAlternative<'a> {
    names: Vec<Name>,
    body: PreTacticBody<'a>,
}

impl Context {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn eliminate_with_custom_eliminator<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        elim_name: &Name,
        majors: &[LocalDecl],
        explicit: &'a [Syntax],
        scoped: bool,
        pre_tactic: Option<&'a Syntax>,
        rows: &'a [Syntax],
        induction: bool,
    ) -> Result<CaseBranches, NatDefinitionElabError> {
        let elim_info = crate::custom_eliminators::extract_elim_info(&self.txn.env, elim_name)
            .map_err(super::scope::eliminators::custom_error)?;
        if elim_info.num_complex_motive_args != 0 {
            return Err(error(TacticError::UnsupportedEliminator));
        }
        self.txn.lctx = goal.lctx.clone();
        let elim_const = self.constant(elim_name)?;
        self.eliminate_with_eliminator_expr(
            proof, goal, elim_const, &elim_info, majors, false, explicit, scoped, pre_tactic, rows,
            induction,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn eliminate_with_eliminator_expr<'a>(
        &mut self,
        proof: &mut ProofState<'a>,
        goal: ProofGoal,
        elim_const: Typed,
        elim_info: &crate::custom_eliminators::ElimInfo,
        majors: &[LocalDecl],
        all_targets: bool,
        explicit: &'a [Syntax],
        scoped: bool,
        pre_tactic: Option<&'a Syntax>,
        rows: &'a [Syntax],
        induction: bool,
    ) -> Result<CaseBranches, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        let alt_positions: HashSet<usize> = elim_info
            .alts_info
            .iter()
            .map(|alt| alt.binder_pos)
            .collect();
        let target_positions: HashSet<usize> = elim_info.targets_pos.iter().copied().collect();

        // Walk the eliminator telescope, supplying `majors` at target binders and creating
        // fresh holes for parameters, implicit targets, motive and alts.
        let mut cursor = elim_const.type_;
        let mut slot_types = Vec::with_capacity(elim_info.num_binders);
        let mut slot_exprs = Vec::with_capacity(elim_info.num_binders);
        let mut supplied_targets = 0usize;
        for pos in 0..elim_info.num_binders {
            self.tick()?;
            let step = if matches!(cursor.node(), ExprNode::ForallE { .. }) {
                cursor
            } else {
                self.whnf(&cursor)?
            };
            let ExprNode::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = step.node()
            else {
                return Err(error(TacticError::UnsupportedEliminator));
            };
            slot_types.push(binder_type.clone());
            let arg = if target_positions.contains(&pos)
                && (all_targets || *binder_info == BinderInfo::Default)
            {
                let Some(major) = majors.get(supplied_targets) else {
                    return Err(error(TacticError::UnsupportedEliminator));
                };
                supplied_targets += 1;
                let major_type = self.instantiate(&major.type_)?;
                if !self.proof_types_match(binder_type, &major_type)? {
                    return Err(error(TacticError::UnsupportedEliminator));
                }
                Expr::fvar(major.id.clone())
            } else if target_positions.contains(&pos)
                || pos == elim_info.motive_pos
                || alt_positions.contains(&pos)
            {
                self.hole(binder_type.clone())?
            } else if *binder_info == BinderInfo::InstImplicit {
                self.instance_hole(binder_type.clone())?
            } else {
                self.hole(binder_type.clone())?
            };
            slot_exprs.push(arg.clone());
            cursor = self.substitute(body, &arg)?;
        }
        if supplied_targets != majors.len() {
            return Err(error(TacticError::UnsupportedEliminator));
        }

        self.resolve_instances(false)?;
        self.flush(false)?;

        let mut complex_args = Vec::new();
        if elim_info.num_complex_motive_args > 0 {
            let conclusion = self.instantiate(&cursor)?;
            let mut concl_args = Vec::new();
            let mut head = &conclusion;
            while let ExprNode::App { f, a } = head.node() {
                concl_args.push(a.clone());
                head = f;
            }
            concl_args.reverse();
            if concl_args.len() < elim_info.num_complex_motive_args {
                return Err(error(TacticError::UnsupportedEliminator));
            }
            let start = concl_args.len() - elim_info.num_complex_motive_args;
            complex_args = concl_args.split_off(start);
        }

        // Resolve all target positions (implicit index targets + explicit major) in motive order.
        let mut target_locals = Vec::with_capacity(elim_info.targets_pos.len());
        let mut target_ids = HashSet::new();
        for &target_pos in &elim_info.targets_pos {
            self.tick()?;
            let value = self.instantiate(&slot_exprs[target_pos])?;
            let ExprNode::FVar { id } = value.node() else {
                return Err(error(if induction {
                    TacticError::InductionIndexNotVariable
                } else {
                    TacticError::UnsupportedEliminator
                }));
            };
            if !target_ids.insert(id.clone()) {
                return Err(error(if induction {
                    TacticError::InductionIndexRepeated
                } else {
                    TacticError::UnsupportedEliminator
                }));
            }
            let local = goal
                .lctx
                .find(id)
                .cloned()
                .ok_or_else(|| error(TacticError::EliminationLocal))?;
            target_locals.push(local);
        }

        // Compute the dependency cone to revert into the motive.
        let mut removed = target_ids.clone();
        if !explicit.is_empty() {
            if !induction {
                return Err(error(TacticError::InvalidGeneralization));
            }
            for name in explicit {
                self.tick()?;
                let Syntax::Ident { val, .. } = name else {
                    return Err(error(TacticError::InvalidGeneralization));
                };
                let local = goal
                    .lctx
                    .find_by_user_name(val)
                    .ok_or_else(|| error(TacticError::InvalidGeneralization))?;
                if !removed.insert(local.id.clone()) {
                    return Err(error(TacticError::InvalidGeneralization));
                }
            }
        }
        for local in goal.lctx.decls() {
            let mut reads = self.elimination_reads(&local.type_)?;
            if let Some(value) = &local.value {
                reads.extend(self.elimination_reads(value)?);
            }
            if reads.iter().any(|id| removed.contains(id)) {
                removed.insert(local.id.clone());
            }
        }

        // Each target's type may depend only on earlier targets, never on later or reverted locals.
        let mut preceding_targets = HashSet::new();
        for target_local in &target_locals {
            if self
                .elimination_reads(&target_local.type_)?
                .iter()
                .any(|id| removed.contains(id) && !preceding_targets.contains(id))
            {
                return Err(error(TacticError::InvalidGeneralization));
            }
            preceding_targets.insert(target_local.id.clone());
        }
        // Non-target, non-motive, non-alt arguments (parameters) must not depend on removed locals.
        for (pos, expr) in slot_exprs.iter().enumerate() {
            if target_positions.contains(&pos)
                || pos == elim_info.motive_pos
                || alt_positions.contains(&pos)
            {
                continue;
            }
            if self
                .elimination_reads(expr)?
                .iter()
                .any(|id| removed.contains(id))
            {
                return Err(error(TacticError::InvalidGeneralization));
            }
        }

        let reverted: Vec<_> = goal
            .lctx
            .decls()
            .iter()
            .filter(|local| !target_ids.contains(&local.id) && removed.contains(&local.id))
            .cloned()
            .collect();
        let mut retained = LocalContext::new();
        for local in goal.lctx.decls() {
            if !removed.contains(&local.id) {
                add_local(&mut retained, local);
            }
        }

        // Build `generalized := ∀ reverted..., goal.target`, abstract any complex
        // motive arguments (e.g. unfolding `f args`, matching `ElimApp.setMotiveArg`),
        // then abstract all targets into `motive`.
        let mut generalized = self.instantiate(&goal.target)?;
        for local in reverted.iter().rev() {
            self.tick()?;
            generalized = generalized
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            let domain = self.instantiate(&local.type_)?;
            generalized = if let Some(value) = &local.value {
                Expr::let_e(
                    local.user_name.clone(),
                    domain,
                    self.instantiate(value)?,
                    generalized,
                    false,
                )
            } else {
                Expr::forall_e(
                    local.user_name.clone(),
                    domain,
                    generalized,
                    local.binder_info,
                )
            };
        }
        let mut motive = generalized;
        if !complex_args.is_empty() {
            self.txn.lctx = goal.lctx.clone();
            let mut mt_cursor = self.instantiate(&slot_types[elim_info.motive_pos])?;
            for local in &target_locals {
                let step = if matches!(mt_cursor.node(), ExprNode::ForallE { .. }) {
                    mt_cursor
                } else {
                    self.whnf(&mt_cursor)?
                };
                let ExprNode::ForallE { body, .. } = step.node() else {
                    return Err(error(TacticError::InductionMotiveMismatch));
                };
                mt_cursor = self.substitute(body, &Expr::fvar(local.id.clone()))?;
            }
            let mut complex_binders = Vec::with_capacity(complex_args.len());
            for arg in &complex_args {
                let step = if matches!(mt_cursor.node(), ExprNode::ForallE { .. }) {
                    mt_cursor
                } else {
                    self.whnf(&mt_cursor)?
                };
                let ExprNode::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } = step.node()
                else {
                    return Err(error(TacticError::InductionMotiveMismatch));
                };
                complex_binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
                mt_cursor = self.substitute(body, arg)?;
            }
            for (complex_arg, (b_name, b_ty, b_info)) in
                complex_args.iter().zip(complex_binders.iter()).rev()
            {
                self.tick()?;
                let pattern = self.instantiate(complex_arg)?;
                let body = self.kabstract_defeq(&motive, &pattern)?;
                let domain = self.instantiate(b_ty)?;
                motive = Expr::lam(b_name.clone(), domain, body, *b_info);
            }
            self.resolve_instances(false)?;
            self.flush(false)?;
            motive = self.instantiate(&motive)?;
            // Re-verify pre-applied eliminator params do not mention removed locals
            // after `kabstract_defeq` solved any `_` parameter holes.
            let instantiated_elim = self.instantiate(&elim_const.value)?;
            if self
                .elimination_reads(&instantiated_elim)?
                .iter()
                .any(|id| removed.contains(id))
            {
                return Err(error(TacticError::InvalidGeneralization));
            }
        }
        for local in target_locals.iter().rev() {
            self.tick()?;
            let body = motive
                .abstract_fvar(&local.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
            motive = Expr::lam(
                local.user_name.clone(),
                self.instantiate(&local.type_)?,
                body,
                BinderInfo::Default,
            );
        }

        // Verify motive compatibility (including Prop-only eliminators) and assign `?motive`.
        self.txn.lctx = retained.clone();
        let motive_type = self
            .known_type(&motive)?
            .ok_or_else(|| error(TacticError::UnsupportedEliminator))?;
        let expected_motive_type = self.instantiate(&slot_types[elim_info.motive_pos])?;
        if !self.proof_types_match(&motive_type, &expected_motive_type)? {
            return Err(error(TacticError::InductionMotiveMismatch));
        }
        self.txn.lctx = goal.lctx.clone();
        if !self.proof_types_match(&slot_exprs[elim_info.motive_pos], &motive)? {
            return Err(error(TacticError::InductionMotiveMismatch));
        }
        self.resolve_instances(false)?;
        self.flush(false)?;

        // Parse alternative rows against the custom eliminator's exact alternative names.
        let valid_alt_names: HashSet<Name> = elim_info
            .alts_info
            .iter()
            .map(|alt| alt.name.clone())
            .collect();
        let mut scripts = HashMap::new();
        let mut fallback: Option<CustomAlternative<'a>> = None;
        for row in rows {
            self.tick()?;
            let alternative = expect_node(
                row,
                &parser_kind(&["Tactic", "inductionAlt"]),
                2,
                "elimination alternative",
            )?;
            let sides = expect_null_args(&alternative[0], "alternative left-hand side")?;
            if sides.is_empty() {
                return Err(error(TacticError::MalformedScript));
            }
            let body = match expect_null_args(&alternative[1], "alternative body")? {
                [] => PreTacticBody::Open,
                [arrow, body] => {
                    if !matches!(arrow, Syntax::Atom { val, .. } if val == "=>" || val == "↦") {
                        return Err(error(TacticError::MalformedScript));
                    }
                    if body.kind() == Some(&parser_kind(&["Term", "hole"])) {
                        PreTacticBody::Open
                    } else {
                        PreTacticBody::Script(body)
                    }
                }
                _ => return Err(error(TacticError::MalformedScript)),
            };
            for lhs in sides {
                self.tick()?;
                if fallback.is_some() {
                    return Err(error(TacticError::EliminationCoverage));
                }
                let lhs = expect_node(
                    lhs,
                    &parser_kind(&["Tactic", "inductionAltLHS"]),
                    3,
                    "alternative left-hand side",
                )?;
                expect_atom(&lhs[0], "|", "elimination alternative")?;
                if lhs[1].kind() == Some(&parser_kind(&["Term", "hole"])) {
                    let mut names = Vec::new();
                    let mut unique = HashSet::new();
                    for field in expect_null_args(&lhs[2], "elimination binders")? {
                        self.tick()?;
                        let name = match field {
                            Syntax::Ident { val, .. } => val.clone(),
                            Syntax::Node { kind, .. }
                                if kind == &parser_kind(&["Term", "hole"]) =>
                            {
                                Name::anonymous()
                            }
                            _ => return Err(error(TacticError::MalformedScript)),
                        };
                        if !name.is_anonymous() && !unique.insert(name.clone()) {
                            return Err(error(TacticError::EliminationArity));
                        }
                        names.push(name);
                    }
                    fallback = Some(CustomAlternative { names, body });
                    continue;
                }
                let constructor = expect_node(
                    &lhs[1],
                    &Name::from_components(["group"]),
                    2,
                    "alternative constructor",
                )?;
                expect_empty_null(&constructor[0], "constructor without `@`")?;
                let Syntax::Ident { val, .. } = &constructor[1] else {
                    return Err(error(TacticError::MalformedScript));
                };
                if !valid_alt_names.contains(val) {
                    return Err(error(TacticError::EliminationCoverage));
                }
                let mut names = Vec::new();
                let mut unique = HashSet::new();
                for field in expect_null_args(&lhs[2], "elimination binders")? {
                    self.tick()?;
                    let name = match field {
                        Syntax::Ident { val, .. } => val.clone(),
                        Syntax::Node { kind, .. } if kind == &parser_kind(&["Term", "hole"]) => {
                            Name::anonymous()
                        }
                        _ => return Err(error(TacticError::MalformedScript)),
                    };
                    if !name.is_anonymous() && !unique.insert(name.clone()) {
                        return Err(error(TacticError::EliminationArity));
                    }
                    names.push(name);
                }
                if scripts
                    .insert(val.clone(), CustomAlternative { names, body })
                    .is_some()
                {
                    return Err(error(TacticError::EliminationCoverage));
                }
            }
        }
        if scoped
            && pre_tactic.is_none()
            && fallback.is_none()
            && scripts.len() != elim_info.alts_info.len()
        {
            return Err(error(TacticError::EliminationCoverage));
        }

        let parent_tag = self
            .goal_tags
            .get(&goal.id)
            .cloned()
            .unwrap_or_else(Name::anonymous);
        let mut branches = Vec::with_capacity(elim_info.alts_info.len());
        let mut fallback_used = false;

        // Open one proof goal per explicit alternative in the eliminator's parameter order.
        for alt in &elim_info.alts_info {
            self.tick()?;
            let minor_raw = self.instantiate(&slot_types[alt.binder_pos])?;
            let minor = self.beta_telescope_result(&minor_raw)?;
            self.txn.lctx = retained.clone();
            let (hole, mut branch) = self.proof_goal(minor)?;
            let original_slot = std::mem::replace(&mut slot_exprs[alt.binder_pos], hole.clone());
            if let ExprNode::MVar { id: orig_id } = original_slot.node() {
                self.txn
                    .assign_mvar(
                        orig_id.clone(),
                        hole.clone(),
                        AssignmentJustification::SyntheticHole,
                    )
                    .map_err(|_| error(TacticError::UnsupportedEliminator))?;
            }

            let script = scripts.remove(&alt.name);
            let alternative = script.as_ref().or(fallback.as_ref());
            if script.is_none() && fallback.is_some() {
                fallback_used = true;
            }
            let user_names = alternative.map_or(&[][..], |a| a.names.as_slice());
            if user_names.len() > alt.num_fields {
                return Err(error(TacticError::EliminationArity));
            }

            // Introduce the alternative's own binders (`alt.num_fields`).
            for idx in 0..alt.num_fields {
                self.tick()?;
                let name = user_names.get(idx).cloned().unwrap_or_else(Name::anonymous);
                let current = self.instantiate(&branch.target)?;
                if let ExprNode::LetE {
                    decl_name,
                    type_,
                    value,
                    body,
                    ..
                } = current.node()
                {
                    let id = FVarId(self.fresh_name()?);
                    if name.is_anonymous() {
                        self.unnamed_fields.insert(id.clone());
                        self.trace_hygienic_name(&id, decl_name);
                    }
                    let type_ = self.beta_telescope_result(type_)?;
                    let local = LocalDecl {
                        id: id.clone(),
                        user_name: name,
                        type_,
                        value: Some(value.clone()),
                        binder_info: BinderInfo::Default,
                        index: self.txn.lctx.len(),
                    };
                    branch.target = self.substitute(body, &Expr::fvar(id))?;
                    add_local(&mut self.txn.lctx, &local);
                    branch.introduced.push(local);
                } else {
                    self.elimination_binder(&mut branch, name, true)?;
                }
            }

            branch.target = self.beta_telescope_result(&branch.target)?;

            // Only alternatives concluding in `motive ...` reintroduce reverted locals.
            if alt.proves_motive {
                let first_introduced_field =
                    branch.introduced.first().map(|local| local.id.clone());
                for old in &reverted {
                    self.tick()?;
                    let current = self.instantiate(&branch.target)?;
                    let eliminated_matrix_alias = self.matrix_aliases.get(&old.id).is_some_and(
                        |target| matches!(target.node(), ExprNode::FVar { id } if target_ids.contains(id)),
                    ) && matches!(
                        old.value.as_ref().map(Expr::node),
                        Some(ExprNode::FVar { id }) if target_ids.contains(id)
                    );
                    let user_name =
                        if user_names.contains(&old.user_name) || eliminated_matrix_alias {
                            Name::anonymous()
                        } else {
                            old.user_name.clone()
                        };
                    if old.value.is_some() {
                        let ExprNode::LetE {
                            type_, value, body, ..
                        } = current.node()
                        else {
                            return Err(error(TacticError::UnsupportedEliminator));
                        };
                        let id = FVarId(self.fresh_name()?);
                        let type_ = self.beta_telescope_result(type_)?;
                        if self.excluded_local_instances.contains(&old.id) {
                            self.excluded_local_instances.insert(id.clone());
                        }
                        if self.match_reintroduced_discriminants.contains(&old.id) {
                            self.match_reintroduced_discriminants.insert(id.clone());
                            if let Some(existing) =
                                self.reverted_match_discriminants.get(&old.id).cloned()
                                && self.txn.lctx.find(&existing).is_some()
                            {
                                self.reverted_match_discriminants
                                    .insert(id.clone(), existing);
                            } else if let Some(anchor) = &first_introduced_field {
                                self.reverted_match_discriminants
                                    .insert(id.clone(), anchor.clone());
                            }
                        }
                        if self.matrix_aliases.contains_key(&old.id)
                            && matches!(value.node(), ExprNode::FVar { .. })
                        {
                            self.matrix_aliases.insert(id.clone(), value.clone());
                        }
                        let local = LocalDecl {
                            id: id.clone(),
                            user_name,
                            type_,
                            value: Some(value.clone()),
                            binder_info: old.binder_info,
                            index: self.txn.lctx.len(),
                        };
                        branch.target = self.substitute(body, &Expr::fvar(id))?;
                        add_local(&mut self.txn.lctx, &local);
                        branch.introduced.push(local);
                    } else {
                        let step = if matches!(current.node(), ExprNode::ForallE { .. }) {
                            current
                        } else {
                            self.whnf(&current)?
                        };
                        let ExprNode::ForallE {
                            binder_type,
                            body,
                            binder_info,
                            ..
                        } = step.node()
                        else {
                            return Err(error(TacticError::UnsupportedEliminator));
                        };
                        let id = FVarId(self.fresh_name()?);
                        let type_ = self.beta_telescope_result(binder_type)?;
                        if self.excluded_local_instances.contains(&old.id) {
                            self.excluded_local_instances.insert(id.clone());
                        }
                        let local = LocalDecl {
                            id: id.clone(),
                            user_name,
                            type_,
                            value: None,
                            binder_info: *binder_info,
                            index: self.txn.lctx.len(),
                        };
                        branch.target = self.substitute(body, &Expr::fvar(id))?;
                        add_local(&mut self.txn.lctx, &local);
                        branch.introduced.push(local);
                    }
                }
            }
            branch.lctx = self.txn.lctx.clone();

            if scoped && pre_tactic.is_none() && alternative.is_none() {
                return Err(error(TacticError::EliminationCoverage));
            }
            self.goal_tags.insert(
                branch.id.clone(),
                super::super::trace::append_tag(&parent_tag, &alt.name),
            );
            let work_item = if let Some(syntax) = pre_tactic {
                Work::EliminationPreTactic(
                    branch,
                    PreTactic {
                        syntax,
                        body: alternative.map(|alt| alt.body),
                        named: script.is_some(),
                        scoped,
                    },
                )
            } else {
                match alternative {
                    Some(alt) => match alt.body {
                        PreTacticBody::Script(body) => {
                            Work::Script(branch, self.proof_instructions(body)?)
                        }
                        PreTacticBody::Open => Work::Goal(branch),
                    },
                    None => Work::Goal(branch),
                }
            };
            branches.push(vec![work_item]);
        }

        if fallback.is_some() && !fallback_used {
            return Err(error(TacticError::EliminationCoverage));
        }

        // Apply the custom eliminator to every slot and all non-let reverted locals.
        self.txn.lctx = goal.lctx.clone();
        let mut term = self.instantiate(&elim_const.value)?;
        for expr in &slot_exprs {
            self.tick()?;
            let arg = self.instantiate(expr)?;
            term = Expr::app(term, arg);
        }
        for local in &reverted {
            if local.value.is_none() {
                self.tick()?;
                term = Expr::app(term, Expr::fvar(local.id.clone()));
            }
        }
        proof.work.push(Work::Close(goal, term));
        for branch in branches.into_iter().rev() {
            proof.work.extend(branch);
        }
        Ok(CaseBranches::new())
    }
}
