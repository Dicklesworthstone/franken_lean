//! Proof-producing equality substitution. Context changes are justified by an
//! ordinary Eq.rec term, never by assigning a free variable in the live context.
//! The entire dependency cone is abstracted before substitution and reintroduced
//! under fresh identities, including proof-dependent hypotheses and let values.
use super::*;
use std::collections::HashSet;

fn app<const N: usize>(head: Expr, args: [Expr; N]) -> Expr {
    args.into_iter().fold(head, Expr::app)
}

pub(super) fn equation(level: Level, alpha: Expr, left: Expr, right: Expr) -> Expr {
    app(
        Expr::const_(Name::from_components(["Eq"]), vec![level]),
        [alpha, left, right],
    )
}
pub(super) fn reflexivity(level: Level, alpha: Expr, value: Expr) -> Expr {
    app(
        Expr::const_(Name::from_components(["Eq", "refl"]), vec![level]),
        [alpha, value],
    )
}

/// An equation between proofs (`Eq.{0}` or `HEq.{0}`), as injection makes for a proof field.
/// The pin's `noConfusion` makes none, since proofs are irrelevant, so `injection` gives
/// such an equation no user name and `tryAssumption` never sees one.
pub(super) fn proof_equation(type_: &Expr) -> bool {
    equality_target(type_)
        .map(|(level, ..)| level)
        .or_else(|| heterogeneous_target(type_).map(|(universe, ..)| universe))
        .is_some_and(|universe| universe.normalize_fixpoint().is_zero())
}

/// A bounded shape inspection, not a typing judgment. The supplied proof and
/// every derived bridge application remain in the final kernel input.
pub(super) fn heterogeneous_target(expr: &Expr) -> Option<(Level, Expr, Expr, Expr, Expr)> {
    let mut head = expr;
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        if args.len() == 4 {
            return None;
        }
        args.push(a.clone());
        head = f;
    }
    let ExprNode::Const { name, levels } = head.node() else {
        return None;
    };
    if name != &Name::from_components(["HEq"]) || levels.len() != 1 || args.len() != 4 {
        return None;
    }
    Some((
        levels[0].clone(),
        args[3].clone(),
        args[2].clone(),
        args[1].clone(),
        args[0].clone(),
    ))
}

impl Context {
    /// Turn same-type HEq evidence into an ordinary Eq proof using the checked
    /// seed theorem. Distinct domains are not identified by this operation.
    pub(super) fn homogeneous_equality_evidence(
        &mut self,
        evidence: &Typed,
    ) -> Result<Option<Typed>, NatDefinitionElabError> {
        self.tick()?;
        let type_ = self.whnf(&evidence.type_)?;
        if equality_target(&type_).is_some() {
            return Ok(Some(Typed {
                value: evidence.value.clone(),
                type_,
            }));
        }
        let Some((universe, alpha, left, beta, right)) = heterogeneous_target(&type_) else {
            return Ok(None);
        };
        let alpha_whnf = self.whnf(&alpha)?;
        let beta_whnf = self.whnf(&beta)?;
        if !self.proof_types_match_default(&alpha_whnf, &beta_whnf)? {
            return Ok(None);
        }
        Ok(Some(Typed {
            value: app(
                Expr::const_(Name::from_components(["eq_of_heq"]), vec![universe.clone()]),
                [
                    alpha.clone(),
                    left.clone(),
                    right.clone(),
                    evidence.value.clone(),
                ],
            ),
            type_: equation(universe, alpha, left, right),
        }))
    }

    pub(in crate::source) fn close_equality_binder(
        &mut self,
        local: &LocalDecl,
        body: Expr,
        lambda: bool,
    ) -> Result<Expr, NatDefinitionElabError> {
        self.tick()?;
        let body = body
            .abstract_fvar(&local.id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        let domain = self.instantiate(&local.type_)?;
        Ok(if let Some(value) = &local.value {
            Expr::let_e(
                local.user_name.clone(),
                domain,
                self.instantiate(value)?,
                body,
                false,
            )
        } else if lambda {
            Expr::lam(local.user_name.clone(), domain, body, local.binder_info)
        } else {
            Expr::forall_e(local.user_name.clone(), domain, body, local.binder_info)
        })
    }

    pub(in crate::source) fn equality_local(
        &mut self,
        type_: Expr,
    ) -> Result<LocalDecl, NatDefinitionElabError> {
        let name = self.fresh_name()?;
        Ok(LocalDecl {
            id: FVarId(name.clone()),
            user_name: name,
            type_,
            value: None,
            binder_info: BinderInfo::Default,
            index: 0,
        })
    }

    pub(super) fn symmetric_equality(
        &mut self,
        level: &Level,
        alpha: &Expr,
        left: &Expr,
        right: &Expr,
        proof: Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let endpoint = self.equality_local(alpha.clone())?;
        let witness = self.equality_local(equation(
            level.clone(),
            alpha.clone(),
            left.clone(),
            Expr::fvar(endpoint.id.clone()),
        ))?;
        let result = equation(
            level.clone(),
            alpha.clone(),
            Expr::fvar(endpoint.id.clone()),
            left.clone(),
        );
        let result = self.close_equality_binder(&witness, result, true)?;
        let motive = self.close_equality_binder(&endpoint, result, true)?;
        Ok(app(
            Expr::const_(
                Name::from_components(["Eq", "rec"]),
                vec![Level::zero(), level.clone()],
            ),
            [
                alpha.clone(),
                left.clone(),
                motive,
                reflexivity(level.clone(), alpha.clone(), left.clone()),
                right.clone(),
                proof,
            ],
        ))
    }

    /// Expose the endpoint of a generated equality cast once its two types
    /// coincide. This is only a tactic orientation aid: the original equality
    /// witness and its type remain in the parent transport/checking obligation.
    /// In particular this does not authorize deleting an ill-typed cast from
    /// source. K1 and the independent checker still validate the complete term.
    /// Use this view only to recognize the variable being eliminated; retain
    /// the opposite endpoint for dependency checks and the generated term.
    pub(in crate::source) fn substitution_endpoint(
        &mut self,
        expr: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let rec_name = Name::from_components(["Eq", "rec"]);
        let Some(fln_env::constants::ConstantInfo::Rec(rec)) = self.txn.env.find(&rec_name) else {
            return self.whnf(expr);
        };
        if !rec.k
            || rec.is_unsafe
            || rec.num_params != 2
            || rec.num_indices != 1
            || rec.num_motives != 1
            || rec.num_minors != 1
            || rec.rules.len() != 1
            || rec.rules[0].nfields != 0
        {
            return self.whnf(expr);
        }
        let mut value = self.whnf(expr)?;
        loop {
            self.tick()?;
            let mut head = &value;
            let mut args = Vec::new();
            while let ExprNode::App { f, a } = head.node() {
                self.tick()?;
                args.push(a.clone());
                head = f;
            }
            if !matches!(head.node(), ExprNode::Const { name, levels } if name == &rec_name && levels.len() == 2)
                || args.len() < 6
            {
                return Ok(value);
            }
            args.reverse();
            let left = self.whnf(&args[1])?;
            let right = self.whnf(&args[4])?;
            if !self.proof_types_match(&left, &right)? {
                return Ok(value);
            }
            value = self.whnf(&args[6..].iter().cloned().fold(args[3].clone(), Expr::app))?;
        }
    }

    /// Validate an orientation before changing any context. Dependencies hidden
    /// by local let aliases count as occurrences, just like visible occurrences.
    pub(in crate::source) fn substitution_orientation(
        &mut self,
        variable: &FVarId,
        witness: &FVarId,
        replacement: &Expr,
        locals: &LocalContext,
    ) -> Result<Option<HashSet<FVarId>>, NatDefinitionElabError> {
        let Some(local) = locals.find(variable) else {
            return Ok(None);
        };
        if local.value.is_some() || variable == witness {
            return Ok(None);
        }
        let mut removed = HashSet::from([variable.clone(), witness.clone()]);
        for local in locals.decls() {
            self.tick()?;
            let mut reads = self.elimination_reads(&local.type_)?;
            if let Some(value) = &local.value {
                reads.extend(self.elimination_reads(value)?);
            }
            if reads.iter().any(|id| removed.contains(id)) {
                removed.insert(local.id.clone());
            }
        }
        if self
            .elimination_reads(replacement)?
            .iter()
            .any(|id| removed.contains(id))
            || self
                .elimination_reads(&local.type_)?
                .iter()
                .any(|id| removed.contains(id))
        {
            return Ok(None);
        }
        Ok(Some(removed))
    }

    /// Substitute a named equality, or locate an equality solving a named local.
    /// The returned child has no original variable/witness in scope. The parent
    /// closes only after the child proof is available, preserving introduced scopes.
    pub(super) fn substitute_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: &Name,
    ) -> Result<(), NatDefinitionElabError> {
        // The `subst` tactic, as the pin's: an `HEq` is substituted only when its two types
        // are definitionally equal (`heqToEq`). Index unification in `cases` still transports
        // heterogeneous equations through `substitute_proof_goal_preserving_names`.
        self.txn.lctx = goal.lctx.clone();
        if let Some(selected) = goal.lctx.find_by_user_name(name).cloned() {
            if selected.value.is_some() {
                // evalSubst reverts the let and its dependents, zeta-reduces
                // the leading binder, then introduces the dependent suffix.
                let (mut child, reverted) =
                    self.reverted_proof_goal(proof, goal, HashSet::from([selected.id]))?;
                let ExprNode::LetE { body, value, .. } = child.target.node() else {
                    return Err(failure(SourceInferenceError::Scope));
                };
                child.target = self.substitute(body, value)?;
                for local in reverted.into_iter().skip(1) {
                    self.introduce_proof_binder(&mut child, local.user_name)?;
                }
                child.lctx = self.txn.lctx.clone();
                proof.work.push(Work::Goal(child));
                return Ok(());
            }
            let type_ = self.whnf(&selected.type_)?;
            if equality_target(&type_).is_some() || heterogeneous_target(&type_).is_some() {
                return self
                    .substitute_rcases_equality(proof, goal, &selected.id)
                    .map(|_| ());
            }
        }
        self.substitute_proof_goal_preserving_names(proof, goal, name, false)
    }

    /// Named equality witnesses and the `rfl` case pattern use the pin's
    /// `substEq`: prefer the right endpoint when it reduces to a variable.
    /// Return the actual transports so subsequent patterns follow dependents.
    pub(super) fn substitute_rcases_equality(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        id: &FVarId,
    ) -> Result<Vec<(FVarId, Expr)>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        let selected = goal
            .lctx
            .find(id)
            .cloned()
            .ok_or_else(|| error(TacticError::SubstitutionLocal))?;
        // The shared transport currently selects by user name. Never let a
        // shadowed name redirect this ID-selected pattern to another equation.
        if goal
            .lctx
            .find_by_user_name(&selected.user_name)
            .is_none_or(|visible| visible.id != selected.id)
        {
            return Err(error(TacticError::SubstitutionLocal));
        }
        let type_ = self.whnf(&selected.type_)?;
        let evidence = self
            .homogeneous_equality_evidence(&Typed {
                value: Expr::fvar(id.clone()),
                type_: type_.clone(),
            })?
            .ok_or_else(|| {
                error(TacticError::SubstitutionNoEquation {
                    local: selected.user_name.clone(),
                })
            })?;
        let name = if equality_target(&type_).is_some() {
            selected.user_name.clone()
        } else {
            let derived = FVarId(self.fresh_name()?);
            let name = derived.0.clone();
            self.txn.lctx.add_let(
                derived.clone(),
                name.clone(),
                evidence.type_,
                evidence.value,
            );
            goal.introduced.push(
                self.txn
                    .lctx
                    .find(&derived)
                    .expect("inserted equality bridge")
                    .clone(),
            );
            goal.lctx = self.txn.lctx.clone();
            name
        };
        self.substitute_homogeneous_proof_goal(proof, goal, &name, Some(&selected.id), false, true)
    }

    pub(super) fn substitute_proof_goal_preserving_names(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: &Name,
        aliases: bool,
    ) -> Result<(), NatDefinitionElabError> {
        self.substitute_proof_goal_with_substitutions(proof, goal, name, aliases)
            .map(|_| ())
    }

    /// Preserve the exact context maps of both heterogeneous transport stages.
    /// A dependent local recreated by the first stage can be substituted by the
    /// second; callers must apply the steps in order, without name lookup.
    pub(super) fn substitute_proof_goal_with_substitutions(
        &mut self,
        proof: &mut ProofState<'_>,
        mut goal: ProofGoal,
        name: &Name,
        aliases: bool,
    ) -> Result<Vec<eliminate::CaseSubstitution>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        let selected = goal
            .lctx
            .find_by_user_name(name)
            .cloned()
            .ok_or_else(|| error(TacticError::SubstitutionLocal))?;
        let type_ = self.whnf(&selected.type_)?;
        if heterogeneous_target(&type_).is_none() {
            return self
                .substitute_homogeneous_proof_goal(proof, goal, name, None, aliases, false)
                .map(|replacements| {
                    vec![eliminate::CaseSubstitution {
                        eliminated: 1,
                        replacements,
                    }]
                });
        }
        let mut substitutions = Vec::new();
        // At most two dependent transports: first identify local endpoint
        // types, then identify their values. Arbitrary equations between type
        // applications are not assumed injective and remain unsupported.
        for stage in 0..2 {
            self.tick()?;
            self.txn.lctx = goal.lctx.clone();
            let selected = goal
                .lctx
                .find_by_user_name(name)
                .cloned()
                .ok_or_else(|| error(TacticError::SubstitutionLocal))?;
            let type_ = self.whnf(&selected.type_)?;
            let (universe, alpha, left, beta, right) = heterogeneous_target(&type_)
                .ok_or_else(|| error(TacticError::SubstitutionLocal))?;
            let alpha_whnf = self.whnf(&alpha)?;
            let beta_whnf = self.whnf(&beta)?;
            let same_type = self.proof_types_match_default(&alpha_whnf, &beta_whnf)?;
            if !same_type && stage != 0 {
                return Err(error(TacticError::SubstitutionLocal));
            }
            let derived = if same_type {
                Typed {
                    value: app(
                        Expr::const_(Name::from_components(["eq_of_heq"]), vec![universe.clone()]),
                        [
                            alpha.clone(),
                            left.clone(),
                            right.clone(),
                            Expr::fvar(selected.id.clone()),
                        ],
                    ),
                    type_: equation(universe, alpha, left, right),
                }
            } else {
                let type_universe = universe
                    .clone()
                    .succ()
                    .map_err(|_| failure(SourceInferenceError::Scope))?;
                Typed {
                    value: app(
                        Expr::const_(
                            Name::from_components(["type_eq_of_heq"]),
                            vec![universe.clone()],
                        ),
                        [
                            alpha.clone(),
                            left,
                            beta.clone(),
                            right,
                            Expr::fvar(selected.id.clone()),
                        ],
                    ),
                    type_: equation(type_universe, Expr::sort(universe), alpha, beta),
                }
            };
            let id = FVarId(self.fresh_name()?);
            let derived_name = id.0.clone();
            self.txn.lctx.add_let(
                id.clone(),
                derived_name.clone(),
                derived.type_,
                derived.value,
            );
            goal.introduced.push(
                self.txn
                    .lctx
                    .find(&id)
                    .expect("inserted bridge proof")
                    .clone(),
            );
            goal.lctx = self.txn.lctx.clone();
            let replacements = self.substitute_homogeneous_proof_goal(
                proof,
                goal,
                &derived_name,
                same_type.then_some(&selected.id),
                aliases,
                false,
            )?;
            substitutions.push(eliminate::CaseSubstitution {
                eliminated: 1,
                replacements,
            });
            if same_type {
                return Ok(substitutions);
            }
            let Some(Work::Goal(child)) = proof.work.pop() else {
                return Err(error(TacticError::MalformedScript));
            };
            goal = child;
        }
        Err(error(TacticError::SubstitutionLocal))
    }

    fn substitute_homogeneous_proof_goal(
        &mut self,
        proof: &mut ProofState<'_>,
        goal: ProofGoal,
        name: &Name,
        hide: Option<&FVarId>,
        aliases: bool,
        right_first: bool,
    ) -> Result<Vec<(FVarId, Expr)>, NatDefinitionElabError> {
        self.txn.lctx = goal.lctx.clone();
        self.resolve_instances(false)?;
        self.flush(false)?;
        let selected = goal
            .lctx
            .find_by_user_name(name)
            .cloned()
            .ok_or_else(|| error(TacticError::SubstitutionLocal))?;
        let selected_type = self.whnf(&selected.type_)?;
        let selected_is_eq = equality_target(&selected_type).is_some();
        let selected_id = selected.id.clone();
        let candidates: Vec<_> = if selected_is_eq {
            vec![selected]
        } else {
            // substVar uses findDeclM? in declaration order.
            goal.lctx
                .decls()
                .iter()
                .filter(|local| !self.is_matrix_hypothesis(local))
                .cloned()
                .collect()
        };
        let mut solution = None;
        for witness in candidates {
            self.tick()?;
            let type_ = self.whnf(&witness.type_)?;
            let Some((level, alpha, left, right)) = equality_target(&type_) else {
                continue;
            };
            // substEq normalizes endpoints of the named equality. substVar only
            // instantiates metavariables when searching for an equation about x.
            let (left_variable, right_variable) = if selected_is_eq {
                (
                    self.substitution_endpoint(&left)?,
                    self.substitution_endpoint(&right)?,
                )
            } else {
                (self.instantiate(&left)?, self.instantiate(&right)?)
            };
            let orientations = [
                (&left_variable, &right, true),
                (&right_variable, &left, false),
            ];
            let orientations = if right_first {
                // `substEq` commits to the RHS when it is a variable. A cyclic
                // RHS does not authorize trying the opposite orientation.
                if matches!(right_variable.node(), ExprNode::FVar { .. }) {
                    &orientations[1..]
                } else {
                    &orientations[..1]
                }
            } else {
                &orientations[..]
            };
            for &(candidate, replacement, reverse) in orientations {
                let ExprNode::FVar { id } = candidate.node() else {
                    continue;
                };
                if !selected_is_eq && *id != selected_id {
                    continue;
                }
                if let Some(removed) =
                    self.substitution_orientation(id, &witness.id, replacement, &goal.lctx)?
                {
                    solution = Some((
                        witness.clone(),
                        level.clone(),
                        alpha.clone(),
                        id.clone(),
                        replacement.clone(),
                        reverse,
                        removed,
                    ));
                    break;
                }
            }
            if solution.is_some() {
                break;
            }
        }
        let (witness, level, alpha, variable, replacement, reverse, removed) = solution
            .ok_or_else(|| {
                if selected_is_eq {
                    error(TacticError::SubstitutionLocal)
                } else {
                    error(TacticError::SubstitutionNoEquation {
                        local: name.clone(),
                    })
                }
            })?;
        let reverted: Vec<_> = goal
            .lctx
            .decls()
            .iter()
            .filter(|local| removed.contains(&local.id) && local.id != variable)
            .cloned()
            .collect();
        let mut retained = LocalContext::new();
        for local in goal.lctx.decls() {
            if !removed.contains(&local.id) {
                eliminate::add_local(&mut retained, local);
            }
        }
        let mut generalized = self.instantiate(&goal.target)?;
        for local in reverted.iter().rev() {
            generalized = self.close_equality_binder(local, generalized, false)?;
        }
        let type_ = self
            .known_type(&generalized)?
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let universe = self.sort_level(&Typed {
            value: generalized.clone(),
            type_,
        })?;
        let endpoint = self.equality_local(alpha.clone())?;
        let evidence = self.equality_local(equation(
            level.clone(),
            alpha.clone(),
            replacement.clone(),
            Expr::fvar(endpoint.id.clone()),
        ))?;
        // Generalize the original equality as well as its dependent locals.
        // Passing it back explicitly avoids requiring proof irrelevance to
        // identify h with symm (symm h) in proof-dependent hypotheses.
        let body = self.specialize_locals(
            &generalized,
            &[(variable.clone(), Expr::fvar(endpoint.id.clone()))],
        )?;
        let body = self.close_equality_binder(&evidence, body, true)?;
        let motive = self.close_equality_binder(&endpoint, body, true)?;
        let mut replacements = vec![(variable.clone(), replacement.clone())];
        let target = self.specialize_locals(&generalized, &replacements)?;
        self.txn.lctx = retained;
        let (hole, mut child) = self.proof_goal(target)?;
        for local in &reverted {
            let name = if local.id == witness.id
                || hide == Some(&local.id)
                || (aliases
                    && goal
                        .lctx
                        .find_by_user_name(&local.user_name)
                        .is_some_and(|active| active.id != local.id))
            {
                Name::anonymous()
            } else {
                local.user_name.clone()
            };
            let type_ = self.specialize_locals(&local.type_, &replacements)?;
            let value = local
                .value
                .as_ref()
                .map(|value| self.specialize_locals(value, &replacements))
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
            eliminate::add_local(&mut self.txn.lctx, &fresh);
            child.introduced.push(fresh);
            replacements.push((local.id.clone(), Expr::fvar(id)));
        }
        child.target = self.specialize_locals(&goal.target, &replacements)?;
        if aliases {
            let old = goal
                .lctx
                .find(&variable)
                .expect("selected substitution local");
            if !old.user_name.is_anonymous()
                && goal
                    .lctx
                    .find_by_user_name(&old.user_name)
                    .is_some_and(|local| local.id == variable)
            {
                // Automatic index refinement must not make a user-named
                // constructor field disappear. Its new name denotes the
                // transported value through a checked let, never a retyped fvar.
                let id = FVarId(self.fresh_name()?);
                let alias = LocalDecl {
                    id,
                    user_name: old.user_name.clone(),
                    type_: self.instantiate(&old.type_)?,
                    value: Some(replacement.clone()),
                    binder_info: old.binder_info,
                    index: self.txn.lctx.len(),
                };
                eliminate::add_local(&mut self.txn.lctx, &alias);
                child.introduced.push(alias);
            }
        }
        child.lctx = self.txn.lctx.clone();
        if let Some(tag) = self.goal_tags.get(&goal.id).cloned() {
            self.goal_tags.insert(child.id.clone(), tag);
        }
        self.txn.lctx = goal.lctx.clone();
        let value = Expr::fvar(variable);
        let evidence = if reverse {
            self.symmetric_equality(&level, &alpha, &value, &replacement, Expr::fvar(witness.id))?
        } else {
            Expr::fvar(witness.id)
        };
        let mut result = app(
            Expr::const_(Name::from_components(["Eq", "rec"]), vec![universe, level]),
            [alpha, replacement, motive, hole, value, evidence],
        );
        for local in &reverted {
            if local.value.is_none() {
                result = Expr::app(result, Expr::fvar(local.id.clone()));
            }
        }
        proof.work.push(Work::Close(goal, result));
        proof.work.push(Work::Goal(child));
        Ok(replacements)
    }
}
