//! Course-of-values fallback for a single, possibly nested family with local indices.
//!
//! Use the admitted family's below/brecOn definitions, not an unchecked self
//! declaration. A private below parameter is generalized by ordinary dependent
//! matching. As in the pin's Structural/BRecOn.toBelow, a fresh opaque motive
//! distinguishes dictionary entries even when every actual result type is Nat.
use super::*;
use fln_env::constants::{ConstantInfo, DefinitionSafety};

/// The checked recursor application and its open functional. The source driver
/// owns the body continuation, so nested local functions stay on its heap stack.
pub(in crate::source) struct Build {
    recursion: Recursion,
    expected: Expr,
    major: LocalDecl,
    family_type: Expr,
    indices: Vec<LocalDecl>,
    below_id: FVarId,
    below_type: Expr,
    saved: LocalContext,
    tactic_start: usize,
    recursor: Typed,
    functional_type: Expr,
    neutral: Typed,
    num_nested: u32,
}

enum CourseObligation<'a> {
    Ready(Typed),
    Deferred {
        syntax: &'a Syntax,
        original_recursion: Box<Recursion>,
    },
}

/// The equation expander uses a bare numeric name as the discriminant key.
/// Its corresponding value binder is the inaccessible `x` of `@fun x =>`.
/// Reuse the column's serial, so the motive and functional agree without
/// consuming another fresh name or making `(x := ...)` a valid argument.
pub(in crate::source) fn course_binder_name(name: &Name) -> Result<Name, NatDefinitionElabError> {
    if name.parent().is_anonymous()
        && let fln_core::name::LeafView::Num(serial) = name.leaf_view()
    {
        return fln_core::name::hygiene::add_macro_scope(
            &Name::from_components(["_internal"]),
            &Name::from_components(["x"]),
            serial,
        )
        .map_err(|_| failure(SourceInferenceError::Scope));
    }
    Ok(name.clone())
}

impl Context {
    /// The pin builds the motive and the functional from the value's
    /// lambdas. Each equation column is an explicit `@fun`, even when its
    /// declared Pi is implicit. Only equation_function creates a bare
    /// numeric local with a recorded Pi name. Written parameters and
    /// hygienically opened lambdas keep their own binder information.
    fn course_binder_info(&self, local: &LocalDecl) -> BinderInfo {
        if self.declared_binder_names.contains_key(&local.id)
            && local.user_name.parent().is_anonymous()
            && matches!(
                local.user_name.leaf_view(),
                fln_core::name::LeafView::Num(_)
            )
        {
            BinderInfo::Default
        } else {
            local.binder_info
        }
    }

    pub(in crate::source) fn course_spine(
        &mut self,
        value: &Expr,
    ) -> Result<(Expr, Vec<Expr>), NatDefinitionElabError> {
        let mut head = value.clone();
        let mut args = Vec::new();
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, a } => {
                    args.push(a.clone());
                    head = f.clone();
                }
                ExprNode::MData { expr, .. } => head = expr.clone(),
                _ => break,
            }
        }
        args.reverse();
        Ok((head, args))
    }

    /// Assign every universe hole still open in `terms` or in the local context a fresh rigid
    /// parameter, returning those parameters. An auto-bound `α : Sort ?u` keeps its hole until
    /// the declaration generalizes it, and a kernel query refuses any hole. A conversion found
    /// with rigid parameters holds under every later assignment, so the caller may decide with
    /// it — and must restore the universe store afterwards: these assignments are not answers.
    /// The names have a numeric component, which source cannot spell.
    pub(super) fn rigid_open_universes(
        &mut self,
        terms: &[&Expr],
    ) -> Result<Vec<Name>, NatDefinitionElabError> {
        let mut pending = Vec::new();
        for term in terms {
            pending.push(self.instantiate(term)?);
        }
        for local in self.txn.lctx.decls().to_vec() {
            self.tick()?;
            pending.push(self.instantiate(&local.type_)?);
            if let Some(value) = &local.value {
                pending.push(self.instantiate(value)?);
            }
        }
        let mut seen = HashSet::new();
        let mut levels = Vec::new();
        while let Some(expr) = pending.pop() {
            self.tick()?;
            if !expr.has_level_mvar() || !seen.insert(expr.allocation_identity()) {
                continue;
            }
            match expr.node() {
                ExprNode::Sort { level } => levels.push(level.clone()),
                ExprNode::Const { levels: args, .. } => levels.extend(args.iter().cloned()),
                ExprNode::App { f, a } => pending.extend([f.clone(), a.clone()]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => pending.extend([binder_type.clone(), body.clone()]),
                ExprNode::LetE {
                    type_, value, body, ..
                } => pending.extend([type_.clone(), value.clone(), body.clone()]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => {
                    pending.push(expr.clone())
                }
                _ => {}
            }
        }
        let mut holes = Vec::new();
        while let Some(level) = levels.pop() {
            self.tick()?;
            match level.view() {
                fln_core::level::LevelView::MVar(id) => {
                    if !holes.contains(id) && !self.txn.universes.is_assigned(id) {
                        holes.push(id.clone());
                    }
                }
                fln_core::level::LevelView::Succ(inner) => levels.push(inner.clone()),
                fln_core::level::LevelView::Max(a, b) | fln_core::level::LevelView::IMax(a, b) => {
                    levels.extend([a.clone(), b.clone()])
                }
                _ => {}
            }
        }
        let mut parameters = Vec::with_capacity(holes.len());
        for (index, hole) in holes.into_iter().enumerate() {
            self.tick()?;
            let parameter = Name::num(Name::from_components(["_fln_open_universe"]), index as u64);
            self.assign_level(hole, Level::param(parameter.clone()))?;
            parameters.push(parameter);
        }
        Ok(parameters)
    }

    pub(super) fn course_apply(
        &mut self,
        function: Typed,
        value: Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        let type_ = self
            .known_type(&value)?
            .ok_or_else(|| error(RecursionError::NotDecreasing))?;
        self.match_apply(function, Typed { value, type_ })
    }

    pub(super) fn course_of_values_body(
        &mut self,
        syntax: &Syntax,
        expected: Option<Expr>,
        precomputed_obligation: Option<&Typed>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let expected = expected.ok_or_else(|| error(RecursionError::ResultTypeRequired))?;
        if let Some(obligation) = precomputed_obligation {
            self.discover_course_generalized_parameters(&obligation.value)?;
            let build = self.start_course_of_values(expected.clone())?;
            let term = self.term(syntax, Some(expected))?;
            return self.finish_course_of_values(build, obligation.clone(), term);
        }
        let expected_inst = self.instantiate(&expected)?;
        if !expected_inst.has_expr_mvar() && !expected_inst.has_level_mvar() {
            let original_recursion = self
                .recursion
                .clone()
                .expect("prepared structural candidate");
            let build = self.start_course_of_values(expected.clone())?;
            let term = self.term(syntax, Some(expected))?;
            return self.finish_course_of_values_inner(
                build,
                CourseObligation::Deferred {
                    syntax,
                    original_recursion: Box::new(original_recursion),
                },
                term,
            );
        }
        let obligation = self.original_recursive_body_obligation(syntax, Some(expected.clone()))?;
        self.discover_course_generalized_parameters(&obligation.value)?;
        let build = self.start_course_of_values(expected.clone())?;
        let term = self.term(syntax, Some(expected))?;
        self.finish_course_of_values(build, obligation, term)
    }

    /// Inspect an already-elaborated original body obligation
    /// (`fun self => let _ := body; proof`, where `#0` is `self`) and pre-populate
    /// `recursion.generalized_parameters` with every non-decreasing, non-uniform
    /// parameter position that varies at any recursive call site.
    ///
    /// Eliminates redundant `GeneralizeParameter` retries of the entire course
    /// body whenever the original body was already elaborated.
    pub(in crate::source) fn discover_course_generalized_parameters(
        &mut self,
        obligation_value: &Expr,
    ) -> Result<(), NatDefinitionElabError> {
        let ExprNode::Lam { body: outer, .. } = obligation_value.node() else {
            return Ok(());
        };
        let ExprNode::LetE { value: body, .. } = outer.node() else {
            return Ok(());
        };
        let Some(recursion) = self.recursion.clone() else {
            return Ok(());
        };
        let major = &recursion.parameters[recursion.decreasing];
        // Never pre-generalize uniform parameters or indices of the decreasing
        // inductive family; `recursive_indices` keeps uniform parameters fixed
        // and rejects any genuine change in `lower_course_call`.
        let mut uniform = self.elimination_reads(&major.type_)?;
        for local in recursion.parameters.iter().rev() {
            self.tick()?;
            if uniform.contains(&local.id) {
                uniform.extend(self.elimination_reads(&local.type_)?);
            }
        }
        let mut discovered = recursion.generalized_parameters.clone();
        let mut pending: Vec<(&Expr, u32)> = vec![(body, 0)];
        let mut visited: HashSet<(usize, u32)> = HashSet::new();
        while let Some((expr, depth)) = pending.pop() {
            self.tick()?;
            if !visited.insert((expr.allocation_identity(), depth)) {
                continue;
            }
            match expr.node() {
                ExprNode::App { .. } => {
                    let mut head = expr;
                    let mut args = Vec::new();
                    while let ExprNode::App { f, a } = head.node() {
                        args.push(a);
                        head = f;
                    }
                    args.reverse();
                    for arg in &args {
                        pending.push((arg, depth));
                    }
                    if matches!(head.node(), ExprNode::BVar { idx } if *idx == depth) {
                        for (position, parameter) in recursion.parameters.iter().enumerate() {
                            self.tick()?;
                            if position == recursion.decreasing
                                || discovered.contains(&position)
                                || uniform.contains(&parameter.id)
                            {
                                continue;
                            }
                            let fixed = match args.get(position) {
                                Some(arg) => self.fixed_recursive_argument(arg, parameter)?,
                                None => false,
                            };
                            if !fixed {
                                discovered.insert(position);
                            }
                        }
                    } else {
                        pending.push((head, depth));
                    }
                }
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => {
                    pending.push((binder_type, depth));
                    if let Some(next) = depth.checked_add(1) {
                        pending.push((body, next));
                    }
                }
                ExprNode::LetE {
                    type_, value, body, ..
                } => {
                    pending.push((type_, depth));
                    pending.push((value, depth));
                    if let Some(next) = depth.checked_add(1) {
                        pending.push((body, next));
                    }
                }
                ExprNode::Proj { expr, .. } | ExprNode::MData { expr, .. } => {
                    pending.push((expr, depth));
                }
                ExprNode::BVar { .. }
                | ExprNode::FVar { .. }
                | ExprNode::MVar { .. }
                | ExprNode::Sort { .. }
                | ExprNode::Const { .. }
                | ExprNode::Lit { .. } => {}
            }
        }
        if let Some(recursion) = self.recursion.as_mut() {
            recursion.generalized_parameters = discovered;
        }
        Ok(())
    }

    pub(in crate::source) fn start_course_of_values(
        &mut self,
        expected: Expr,
    ) -> Result<Build, NatDefinitionElabError> {
        let recursion = self
            .recursion
            .clone()
            .expect("prepared structural candidate");
        let major = recursion.parameters[recursion.decreasing].clone();
        let family_type = self.whnf(&major.type_)?;
        let (head, parameters) = self.course_spine(&family_type)?;
        let ExprNode::Const { name, levels } = head.node() else {
            return Err(error(RecursionError::NotDecreasing));
        };
        let Some(ConstantInfo::Induct(family)) = self.txn.env.find(name).cloned() else {
            return Err(error(RecursionError::NotDecreasing));
        };
        if family.all.len() != 1
            || parameters.len() != family.num_params as usize + family.num_indices as usize
        {
            return Err(error(RecursionError::NotDecreasing));
        }
        // Only independent source index binders can be generalized here.
        // Fixed/repeated indices keep the ordinary refinement boundary.
        let (parameters, index_values) = parameters.split_at(family.num_params as usize);
        let indices = match self.elimination_index_locals(index_values) {
            Err(NatDefinitionElabError::Inference(SourceInferenceError::Match(
                matching::MatchError::UnrefinedIndices,
            ))) => {
                // This fallback has not changed the fixed-index boundary.
                // Keep other structural candidates and automatic well-founded
                // fallback eligible; resource and typing errors still escape.
                return Err(error(RecursionError::NotDecreasing));
            }
            result => result?,
        };
        let brec = Name::str(name.clone(), "brecOn");
        if !self.is_auxiliary_recursor(&brec)? {
            return Err(error(RecursionError::NotDecreasing));
        }
        let Some(ConstantInfo::Defn(definition)) = self.txn.env.find(&brec).cloned() else {
            return Err(error(RecursionError::NotDecreasing));
        };
        if definition.safety != DefinitionSafety::Safe {
            return Err(error(RecursionError::NotDecreasing));
        }
        self.recursive_indices(name, parameters, &indices, true)?;
        let mut recursion = self
            .recursion
            .clone()
            .expect("classified structural candidate");
        // Keep the declared telescope for recursive calls in the source body.
        for parameter in &mut recursion.parameters {
            self.tick()?;
            parameter.binder_info = self.course_binder_info(parameter);
            parameter.user_name = course_binder_name(&parameter.user_name)?;
        }
        let target = self.recursive_target_for(&expected, &recursion)?;
        let type_ = self
            .known_type(&target)?
            .ok_or_else(|| error(RecursionError::NotDecreasing))?;
        let universe = self.sort_level(&Typed {
            value: target.clone(),
            type_,
        })?;
        // A nested block's auxiliary families have no source function in this
        // candidate. Give them the pin's empty motive, PUnit at the very same
        // universe. Their below dictionaries still retain every main-family
        // descendant; only their own unused results are units. A carrier built
        // from `target` could capture the outer major or indices and cease to
        // be constant when the main functional abstracts those binders.
        let neutral = Typed {
            value: Expr::const_(
                Name::from_components(["PUnit", "unit"]),
                vec![universe.clone()],
            ),
            type_: Expr::const_(Name::from_components(["PUnit"]), vec![universe.clone()]),
        };
        let mut motive = Expr::lam(
            course_binder_name(&major.user_name)?,
            family_type.clone(),
            target
                .abstract_fvar(&major.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            self.course_binder_info(&major),
        );
        // Family order is not necessarily the source telescope order. Keep
        // each index's real dependent domain, followed by the major premise.
        for index in indices.iter().rev() {
            self.tick()?;
            motive = Expr::lam(
                course_binder_name(&index.user_name)?,
                self.instantiate(&index.type_)?,
                motive
                    .abstract_fvar(&index.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                self.course_binder_info(index),
            );
        }
        let mut universes = if definition.base.level_params.len() == levels.len() {
            Vec::new()
        } else {
            vec![universe.clone()]
        };
        universes.extend(levels.iter().cloned());
        if universes.len() != definition.base.level_params.len() {
            return Err(error(RecursionError::NotDecreasing));
        }
        let mut recursor = Typed {
            value: Expr::const_(brec, universes.clone()),
            type_: self.instantiate_params(
                &definition.base.type_,
                &definition.base.level_params,
                &universes,
            )?,
        };
        for parameter in parameters {
            recursor = self.course_apply(recursor, parameter.clone())?;
        }
        recursor = self.course_apply(recursor, motive)?;
        for _ in 0..family.num_nested {
            self.tick()?;
            let type_ = self.whnf(&recursor.type_)?;
            let ExprNode::ForallE { binder_type, .. } = type_.node() else {
                return Err(error(RecursionError::NotDecreasing));
            };
            let motive = self.mutual_constant_function(
                binder_type.clone(),
                &Typed {
                    value: neutral.type_.clone(),
                    type_: Expr::sort(universe.clone()),
                },
            )?;
            recursor = self.match_apply(recursor, motive)?;
        }
        for index in &indices {
            recursor = self.course_apply(recursor, Expr::fvar(index.id.clone()))?;
        }
        recursor = self.course_apply(recursor, Expr::fvar(major.id.clone()))?;
        let remaining = self.whnf(&recursor.type_)?;
        let ExprNode::ForallE {
            binder_type: functional_type,
            ..
        } = remaining.node()
        else {
            return Err(error(RecursionError::NotDecreasing));
        };
        let mut function = functional_type.clone();
        for index in &indices {
            self.tick()?;
            function = self.whnf(&function)?;
            let ExprNode::ForallE { body, .. } = function.node() else {
                return Err(error(RecursionError::NotDecreasing));
            };
            function = self.substitute(body, &Expr::fvar(index.id.clone()))?;
        }
        let function = self.whnf(&function)?;
        let ExprNode::ForallE { body, .. } = function.node() else {
            return Err(error(RecursionError::NotDecreasing));
        };
        let body = self.substitute(body, &Expr::fvar(major.id.clone()))?;
        let body = self.whnf(&body)?;
        let ExprNode::ForallE {
            binder_type: below_type,
            ..
        } = body.node()
        else {
            return Err(error(RecursionError::NotDecreasing));
        };
        let saved = self.txn.lctx.clone();
        let below_name = self.fresh_name()?;
        let below_id = FVarId(below_name.clone());
        self.txn.lctx.add_param(
            below_id.clone(),
            below_name.clone(),
            below_type.clone(),
            BinderInfo::Default,
        );
        let state = self.recursion.as_mut().expect("course candidate");
        state.pending = false;
        state.course_name = Some(below_name.clone());
        state.matrix_hidden.insert(below_name);
        Ok(Build {
            recursion,
            expected,
            major,
            family_type,
            indices,
            below_id,
            below_type: below_type.clone(),
            saved,
            tactic_start: self.postponed_tactics.len(),
            recursor,
            functional_type: functional_type.clone(),
            neutral,
            num_nested: family.num_nested,
        })
    }

    pub(in crate::source) fn finish_course_of_values(
        &mut self,
        build: Build,
        obligation: Typed,
        term: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        self.finish_course_of_values_inner(build, CourseObligation::Ready(obligation), term)
    }

    fn finish_course_of_values_inner(
        &mut self,
        build: Build,
        obligation: CourseObligation<'_>,
        term: Typed,
    ) -> Result<Typed, NatDefinitionElabError> {
        let Build {
            recursion,
            expected,
            major,
            family_type,
            indices,
            below_id,
            below_type,
            saved,
            tactic_start,
            recursor,
            functional_type,
            neutral,
            num_nested,
        } = build;
        self.finish_recursive_body_constraints(tactic_start)?;
        let mut value = self.instantiate(&term.value)?;
        value = self.lower_deferred_matrix_calls(&value)?;
        if self.elimination_reads(&value)?.contains(&recursion.marker) {
            return Err(error(RecursionError::PartialApplication));
        }
        // The dictionary's motive already abstracts changing parameters. Keep
        // that order in the functional, including dependency-bearing domains.
        for position in recursion.varying.iter().rev() {
            let local = &recursion.parameters[*position];
            self.tick()?;
            value = Expr::lam(
                local.user_name.clone(),
                self.instantiate(&local.type_)?,
                value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                local.binder_info,
            );
        }
        value = Expr::lam(
            Name::from_components(["f"]),
            below_type.clone(),
            value
                .abstract_fvar(&below_id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            BinderInfo::Default,
        );
        value = Expr::lam(
            course_binder_name(&major.user_name)?,
            family_type,
            value
                .abstract_fvar(&major.id, 0)
                .map_err(|_| failure(SourceInferenceError::Scope))?,
            self.course_binder_info(&major),
        );
        for index in indices.iter().rev() {
            self.tick()?;
            value = Expr::lam(
                course_binder_name(&index.user_name)?,
                self.instantiate(&index.type_)?,
                value
                    .abstract_fvar(&index.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                self.course_binder_info(index),
            );
        }
        self.txn.lctx = saved;
        let obligation = match obligation {
            CourseObligation::Ready(obligation) => obligation,
            CourseObligation::Deferred {
                syntax,
                original_recursion,
            } => {
                self.recursion = Some(*original_recursion);
                self.original_recursive_body_obligation(syntax, Some(expected.clone()))?
            }
        };
        self.recursion = Some(recursion.clone());
        let functional =
            self.extract_course_functional(&recursion, indices.len() + 2, value, functional_type)?;
        let mut result = self.match_apply(recursor, functional)?;
        for _ in 0..num_nested {
            self.tick()?;
            let type_ = self.whnf(&result.type_)?;
            let ExprNode::ForallE { binder_type, .. } = type_.node() else {
                return Err(error(RecursionError::NotDecreasing));
            };
            let functional = self.mutual_constant_function(binder_type.clone(), &neutral)?;
            result = self.match_apply(result, functional)?;
        }
        for position in &recursion.varying {
            result = self.course_apply(
                result,
                Expr::fvar(recursion.parameters[*position].id.clone()),
            )?;
        }
        result.value = Expr::let_e(
            structural_obligation_name(recursion.parameters.len()),
            obligation.type_,
            obligation.value,
            result.value,
            false,
        );
        let result = self.finish_term(result, Some(&expected))?;
        // A failed candidate restores the whole context, so only the selected lowering's
        // definition is recorded here.
        let owner = self
            .local_function_lifting
            .parent
            .clone()
            .unwrap_or_else(|| recursion.name.clone());
        if !self.course_definitions.contains(&owner) {
            self.course_definitions.push(owner);
        }
        Ok(result)
    }

    /// Beta-reduce the codomain `(motive indices major)` under the `prefix_binders`
    /// (`indices`, `major`, `below`) of a `brecOn` functional type so `<fn>._f`'s
    /// declared type matches Lean's `inferType fValue` (`Structural/Main.lean:97`)
    /// rather than retaining an unreduced `(fun _ => R) major` application.
    fn beta_reduce_functional_codomain(
        &mut self,
        type_: &Expr,
        value: &Expr,
        prefix_binders: usize,
    ) -> Result<Expr, NatDefinitionElabError> {
        let mut binders = Vec::with_capacity(prefix_binders);
        let mut cursor = type_.clone();
        let mut lambda = value;
        for _ in 0..prefix_binders {
            self.tick()?;
            let ExprNode::ForallE {
                binder_type, body, ..
            } = cursor.node()
            else {
                return Ok(type_.clone());
            };
            // inferType fValue uses the actual lambda's name and style.
            // Inheriting brecOn's generic `t` changes named applications.
            let ExprNode::Lam {
                binder_name,
                binder_info,
                body: rest,
                ..
            } = lambda.node()
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            binders.push((binder_name.clone(), binder_type.clone(), *binder_info));
            cursor = body.clone();
            lambda = rest;
        }
        let mut head = cursor;
        let mut args = Vec::new();
        loop {
            self.tick()?;
            match head.node() {
                ExprNode::App { f, a } => {
                    args.push(a.clone());
                    head = f.clone();
                }
                ExprNode::MData { expr, .. } => head = expr.clone(),
                _ => break,
            }
        }
        args.reverse();
        let mut idx = 0;
        while idx < args.len() {
            self.tick()?;
            match head.node() {
                ExprNode::Lam { body, .. } => {
                    head = body
                        .subst_loose(0, std::slice::from_ref(&args[idx]))
                        .map_err(|_| failure(SourceInferenceError::Scope))?;
                    idx += 1;
                }
                ExprNode::MData { expr, .. } => head = expr.clone(),
                _ => break,
            }
        }
        let mut reduced = args[idx..].iter().cloned().fold(head, Expr::app);
        for (binder_name, binder_type, binder_info) in binders.into_iter().rev() {
            reduced = Expr::forall_e(binder_name, binder_type, reduced, binder_info);
        }
        Ok(reduced)
    }

    /// Extract the non-IndPred `brecOn` functional into an `@[reducible]` `Abbrev`
    /// auxiliary definition `<fn>._f`, matching `Lean/Elab/PreDefinition/Structural/Main.lean:84-108`.
    fn extract_course_functional(
        &mut self,
        recursion: &Recursion,
        prefix_binders: usize,
        value: Expr,
        functional_type: Expr,
    ) -> Result<Typed, NatDefinitionElabError> {
        let fallback = || Typed {
            value: value.clone(),
            type_: functional_type.clone(),
        };
        if !self.allow_auxiliary_declarations {
            return Ok(fallback());
        }
        let Some(owner_name) = self.local_function_lifting.parent.clone() else {
            return Ok(fallback());
        };
        if owner_name.is_anonymous() || owner_name.to_display_string().starts_with("_fln") {
            return Ok(fallback());
        }
        let f_name = Name::str(owner_name, "_f");
        if self.txn.env.contains(&f_name)
            || self
                .generated_name_environment
                .as_ref()
                .is_some_and(|env| env.contains(&f_name))
        {
            return Ok(fallback());
        }
        let value_inst = self.instantiate(&value)?;
        let type_inst = self.instantiate(&functional_type)?;
        let type_inst =
            self.beta_reduce_functional_codomain(&type_inst, &value_inst, prefix_binders)?;
        if value_inst.has_expr_mvar() || type_inst.has_expr_mvar() {
            return Ok(fallback());
        }
        let mut required: HashSet<FVarId> = HashSet::new();
        for (position, local) in recursion.parameters.iter().enumerate() {
            if position != recursion.decreasing
                && !recursion.varying.contains(&position)
                && !recursion.indices.contains(&position)
            {
                required.insert(local.id.clone());
            }
        }
        required.extend(self.elimination_reads(&value_inst)?);
        required.extend(self.elimination_reads(&type_inst)?);
        let locals = self.txn.lctx.decls().to_vec();
        let mut xs: Vec<(LocalDecl, Expr)> = Vec::new();
        for local in locals.into_iter().rev() {
            self.tick()?;
            if !required.contains(&local.id) {
                continue;
            }
            if local.value.is_some() {
                return Ok(fallback());
            }
            let domain = self.instantiate(&local.type_)?;
            if domain.has_expr_mvar() {
                return Ok(fallback());
            }
            required.extend(self.elimination_reads(&domain)?);
            xs.push((local, domain));
        }
        xs.reverse();

        let mut f_value = value_inst;
        let mut f_type = type_inst;
        for (local, domain) in xs.iter().rev() {
            self.tick()?;
            let binder_name = course_binder_name(&local.user_name)?;
            f_value = Expr::lam(
                binder_name.clone(),
                domain.clone(),
                f_value
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                self.course_binder_info(local),
            );
            f_type = Expr::forall_e(
                binder_name,
                domain.clone(),
                f_type
                    .abstract_fvar(&local.id, 0)
                    .map_err(|_| failure(SourceInferenceError::Scope))?,
                self.course_binder_info(local),
            );
        }
        if f_value.has_fvar()
            || f_type.has_fvar()
            || f_value.has_loose_bvars()
            || f_type.has_loose_bvars()
        {
            return Ok(fallback());
        }

        let mut used_atoms = Vec::new();
        matcher::expr_level_atoms(&f_type, &mut used_atoms);
        matcher::expr_level_atoms(&f_value, &mut used_atoms);

        let mut ordered_atoms = Vec::with_capacity(used_atoms.len());
        for param in &self.level_params {
            let atom = matcher::LevelAtom::Param(param.clone());
            if used_atoms.contains(&atom) && !ordered_atoms.contains(&atom) {
                ordered_atoms.push(atom);
            }
        }
        for atom in &used_atoms {
            if matches!(atom, matcher::LevelAtom::Param(_)) && !ordered_atoms.contains(atom) {
                ordered_atoms.push(atom.clone());
            }
        }
        for atom in &used_atoms {
            if matches!(atom, matcher::LevelAtom::MVar(_)) && !ordered_atoms.contains(atom) {
                ordered_atoms.push(atom.clone());
            }
        }

        let mut reserved: HashSet<Name> = self.level_params.iter().cloned().collect();
        reserved.extend(self.source_scope.universes.iter().cloned());
        for atom in &ordered_atoms {
            if let matcher::LevelAtom::Param(name) = atom {
                reserved.insert(name.clone());
            }
        }

        let mut f_level_params = Vec::with_capacity(ordered_atoms.len());
        let mut renamed = Vec::with_capacity(ordered_atoms.len());
        let mut call_levels = Vec::with_capacity(ordered_atoms.len());
        let mut next = 1_u64;
        for atom in &ordered_atoms {
            self.tick()?;
            match atom {
                matcher::LevelAtom::Param(name) => {
                    f_level_params.push(name.clone());
                    renamed.push(Level::param(name.clone()));
                    call_levels.push(Level::param(name.clone()));
                }
                matcher::LevelAtom::MVar(id) => {
                    let name = loop {
                        self.tick()?;
                        let spelling = format!("u_{next}");
                        next = next
                            .checked_add(1)
                            .ok_or_else(|| failure(SourceInferenceError::ResourceLimit))?;
                        let candidate = Name::from_components([spelling.as_str()]);
                        if reserved.insert(candidate.clone()) {
                            break candidate;
                        }
                    };
                    f_level_params.push(name.clone());
                    renamed.push(Level::param(name));
                    call_levels.push(Level::mvar(id.clone()));
                }
            }
        }

        let f_type_closed = matcher::replace_expr_level_atoms(&f_type, &ordered_atoms, &renamed)?;
        let mut f_value_closed =
            matcher::replace_expr_level_atoms(&f_value, &ordered_atoms, &renamed)?;
        if f_type_closed.has_level_mvar() || f_value_closed.has_level_mvar() {
            return Ok(fallback());
        }
        // Mirror Lean 4's `abstractNestedProofs` on extracted `<fn>._f` functionals
        // before admitting `<fn>._f`: nested `by omega` / `by simp` proofs inside a
        // structurally recursive `brecOn` body would otherwise stay inline inside the
        // `@[reducible]` functional and get re-walked on every recursive reduction step.
        if self.allow_auxiliary_declarations {
            let aux_before = self.auxiliary_declarations.len();
            let saved_lctx = std::mem::take(&mut self.txn.lctx);
            let saved_levels = std::mem::replace(&mut self.level_params, f_level_params.clone());
            let need_aux_names = self
                .aux_names
                .as_ref()
                .is_none_or(|aux| aux.prefix().to_display_string().starts_with("_fln"));
            let saved_aux_names = need_aux_names.then(|| {
                let private = self.auxiliary_declarations_are_private();
                let names = tactics::AuxNames::new(f_name.parent(), private);
                self.aux_names.replace(names)
            });
            let abstract_result =
                self.abstract_nested_proofs_in_context(&mut f_value_closed, &f_type_closed);
            self.txn.lctx = saved_lctx;
            self.level_params = saved_levels;
            if let Some(saved) = saved_aux_names {
                self.aux_names = saved;
            }
            abstract_result?;
            if let Some(mut env) = self
                .private_decl_world
                .as_ref()
                .map(|(environment, _)| environment.clone())
            {
                let added: Vec<Declaration> = self.auxiliary_declarations[aux_before..].to_vec();
                for aux_decl in added {
                    env = self.admit_auxiliary_into_env(&env, aux_decl)?;
                }
                if let Some((environment, _)) = &mut self.private_decl_world {
                    *environment = env;
                }
            }
        }

        let declaration = Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: f_name.clone(),
                level_params: f_level_params,
                type_: f_type_closed,
            },
            value: f_value_closed,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![f_name.clone()],
        });

        let base = self.txn.env.clone();
        let checked = self.admit_auxiliary_into_env(&base, declaration.clone())?;
        let checked = crate::reducibility::register(
            &checked,
            &f_name,
            crate::reducibility::Reducibility::Reducible,
        )
        .map_err(|error| {
            NatDefinitionElabError::Inference(SourceInferenceError::Unification(Box::new(
                crate::constraint::unify::UnificationError::Reducibility(error),
            )))
        })?;
        self.txn.env = checked;

        if let Some(environment) = self
            .private_decl_world
            .as_ref()
            .map(|(environment, _)| environment.clone())
        {
            let checked = self.admit_auxiliary_into_env(&environment, declaration.clone())?;
            let checked = crate::reducibility::register(
                &checked,
                &f_name,
                crate::reducibility::Reducibility::Reducible,
            )
            .map_err(|error| {
                NatDefinitionElabError::Inference(SourceInferenceError::Unification(Box::new(
                    crate::constraint::unify::UnificationError::Reducibility(error),
                )))
            })?;
            if let Some((environment, _)) = &mut self.private_decl_world {
                *environment = checked;
            }
        }

        self.auxiliary_declarations.push(declaration);
        self.local_function_lifting
            .reducibilities
            .push((f_name.clone(), crate::reducibility::Reducibility::Reducible));

        let call_value = xs
            .iter()
            .fold(Expr::const_(f_name, call_levels), |acc, (local, _)| {
                Expr::app(acc, Expr::fvar(local.id.clone()))
            });
        Ok(Typed {
            value: call_value,
            type_: functional_type,
        })
    }

    pub(super) fn lower_course_call(
        &mut self,
        arguments: &[Expr],
    ) -> Result<Expr, NatDefinitionElabError> {
        // This hook runs before the final whole-body flush. The recursive
        // argument's checked type may still be constraining an implicit uniform
        // parameter; solve existing equations before mistaking that hole for a
        // changed family parameter. No assignment is guessed from a history hit.
        if arguments
            .iter()
            .any(|arg| arg.has_expr_mvar() || arg.has_level_mvar())
        {
            self.flush(false)?;
        }
        let recursion = self.recursion.clone().expect("course call owner");
        let arguments = arguments
            .iter()
            .map(|argument| self.instantiate(argument))
            .collect::<Result<Vec<_>, _>>()?;
        let mut generalize = Vec::new();
        for (position, parameter) in recursion.parameters.iter().enumerate() {
            self.tick()?;
            if position != recursion.decreasing
                && !recursion.varying.contains(&position)
                && !recursion.indices.contains(&position)
                && match arguments.get(position) {
                    Some(arg) => !self.fixed_recursive_argument(arg, parameter)?,
                    None => true,
                }
            {
                generalize.push(position);
            }
        }
        if !generalize.is_empty() {
            return Err(error(RecursionError::GeneralizeParameter {
                owner: recursion.parameters[recursion.decreasing].id.clone(),
                positions: generalize,
            }));
        }
        let argument = self.instantiate(&arguments[recursion.decreasing])?;
        if self
            .elimination_reads(&argument)?
            .contains(&recursion.marker)
        {
            return Err(error(RecursionError::NotDecreasing));
        }
        let name = recursion
            .course_name
            .as_ref()
            .expect("course dictionary name");
        let below_candidates: Vec<LocalDecl> = self
            .txn
            .lctx
            .decls()
            .iter()
            .rev()
            .filter(|decl| &decl.user_name == name)
            .cloned()
            .collect();
        if below_candidates.is_empty() {
            return Err(error(RecursionError::NotDecreasing));
        }
        let parameters = recursion.family.as_ref().expect("course family").1;
        // A history entry is identified by every index AND its smaller major.
        // Equal result types never license selecting another child's entry.
        let mut requested = Vec::new();
        for position in &recursion.indices {
            self.tick()?;
            requested.push(
                arguments
                    .get(*position)
                    .cloned()
                    .ok_or_else(|| error(RecursionError::NotDecreasing))?,
            );
        }
        requested.push(argument);
        let below_name = Name::str(recursion.family.as_ref().unwrap().0.clone(), "below");
        let mut selected_entry = None;
        for below in &below_candidates {
            match self.select_course_entry(
                below,
                &below_name,
                0,
                parameters,
                recursion.indices.len(),
                &requested,
            ) {
                Ok(entry) => {
                    selected_entry = Some(entry);
                    break;
                }
                Err(NatDefinitionElabError::Inference(SourceInferenceError::Recursion(
                    RecursionError::NotDecreasing,
                ))) => continue,
                Err(problem) => return Err(problem),
            }
        }
        let mut result = selected_entry.ok_or_else(|| error(RecursionError::NotDecreasing))?;
        for position in &recursion.varying {
            if let Some(argument) = arguments.get(*position) {
                self.tick()?;
                result = Expr::app(result, argument.clone());
            }
        }
        for argument in arguments.iter().skip(recursion.parameters.len()) {
            self.tick()?;
            result = Expr::app(result, argument.clone());
        }
        Ok(result)
    }

    /// Find the entry for the actual smaller major (and all its indices), with an opaque
    /// motive preventing equal result types from identifying different subterms. Both single
    /// and mutual structural recursion use this same admission-independent selection.
    pub(super) fn select_course_entry(
        &mut self,
        below: &LocalDecl,
        expected_below: &Name,
        target: usize,
        parameters: usize,
        caller_indices: usize,
        requested: &[Expr],
    ) -> Result<Expr, NatDefinitionElabError> {
        let (head, mut args) = self.course_spine(&below.type_)?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Err(error(RecursionError::NotDecreasing));
        };
        let owner = name.parent();
        if name != expected_below {
            return Err(error(RecursionError::NotDecreasing));
        }
        let Some(ConstantInfo::Induct(dictionary_family)) = self.txn.env.find(&owner) else {
            return Err(error(RecursionError::NotDecreasing));
        };
        let motives = dictionary_family
            .all
            .len()
            .saturating_add(dictionary_family.num_nested as usize);
        if target >= motives
            || dictionary_family.num_params as usize != parameters
            || args.len() != parameters + motives + caller_indices + 1
            || (name == &Name::str(owner.clone(), "below")
                && dictionary_family.num_indices as usize != caller_indices)
        {
            return Err(error(RecursionError::NotDecreasing));
        }
        if let Some(family) = dictionary_family.all.get(target) {
            let Some(ConstantInfo::Induct(target_family)) = self.txn.env.find(family) else {
                return Err(error(RecursionError::NotDecreasing));
            };
            if dictionary_family.all != target_family.all
                || target_family.num_params as usize != parameters
                || requested.len() != target_family.num_indices as usize + 1
            {
                return Err(error(RecursionError::NotDecreasing));
            }
        }
        // The available dictionary belongs to the caller's family. Its entries can
        // contain results for any sibling; mark the callee's motive, not the caller's.
        // Keep every sibling's actual motive in place and compare the requested
        // indices and major exactly, so equal result types cannot identify a child.
        let motive = parameters + target;
        let motive_type = self
            .known_type(&args[motive])?
            .ok_or_else(|| error(RecursionError::NotDecreasing))?;
        // A local result type (for example an auto-bound α) can still
        // carry the metavariable for its sort in the local context. Read
        // existing assignments before checking the telescope's exact arity.
        let motive_type = if motive_type.has_expr_mvar() {
            self.instantiate(&motive_type)?
        } else {
            motive_type
        };
        // A nested family's telescope belongs to the motive, not the
        // inductive that owns below_i. Require the entire indexed key.
        let mut result = &motive_type;
        for _ in requested {
            self.tick()?;
            let ExprNode::ForallE { body, .. } = result.node() else {
                return Err(error(RecursionError::NotDecreasing));
            };
            result = body;
        }
        if requested.is_empty() || !matches!(result.node(), ExprNode::Sort { .. }) {
            return Err(error(RecursionError::NotDecreasing));
        }
        let saved = self.txn.lctx.clone();
        let canary = FVarId(self.fresh_name()?);
        self.txn.lctx.add_param(
            canary.clone(),
            Name::anonymous(),
            motive_type,
            BinderInfo::Default,
        );
        args[motive] = Expr::fvar(canary.clone());
        let dictionary = args.into_iter().fold(head, Expr::app);
        // Entries are compared generically over any universe the declaration has yet to
        // generalize; the rigid stand-ins never outlive this search.
        let universes = self.txn.universes.clone();
        let mut terms = vec![&dictionary];
        terms.extend(requested);
        let selected = self.rigid_open_universes(&terms).and_then(|_| {
            self.search_course_dictionary(
                dictionary.clone(),
                Expr::fvar(below.id.clone()),
                &canary,
                requested,
            )
        });
        self.txn.universes = universes;
        self.txn.lctx = saved;
        selected?.ok_or_else(|| error(RecursionError::NotDecreasing))
    }

    fn search_course_dictionary(
        &mut self,
        dictionary: Expr,
        value: Expr,
        canary: &FVarId,
        requested: &[Expr],
    ) -> Result<Option<Expr>, NatDefinitionElabError> {
        let mut pending = vec![(dictionary, value)];
        while let Some((type_, value)) = pending.pop() {
            self.tick()?;
            let type_ = self.whnf(&type_)?;
            let (head, args) = self.course_spine(&type_)?;
            if matches!(head.node(), ExprNode::FVar { id } if id == canary)
                && args.len() == requested.len()
            {
                let mut equal = true;
                for (actual, expected) in args.iter().zip(requested) {
                    self.tick()?;
                    if !self.coercion_kernel_eq(actual.clone(), expected.clone())? {
                        equal = false;
                        break;
                    }
                }
                if equal {
                    return Ok(Some(value));
                }
            } else if matches!(head.node(), ExprNode::Const { name, .. }
                if name == &Name::from_components(["PProd"]) || name == &Name::from_components(["And"]))
                && args.len() == 2
            {
                let ExprNode::Const { name, .. } = head.node() else {
                    unreachable!()
                };
                pending.push((args[1].clone(), Expr::proj(name.clone(), 1, value.clone())));
                pending.push((args[0].clone(), Expr::proj(name.clone(), 0, value)));
            } else if matches!(type_.node(), ExprNode::ForallE { .. })
                && let Some(major) = requested.last()
            {
                // Reflexive / higher-order constructor field (`Structural/BRecOn.lean:44-55`):
                // a `below` dictionary entry for `f : (x₁ : α₁) → … → (xₖ : αₖ) → I …` has type
                // `∀ (x₁ : α₁) … (xₖ : αₖ), …`. Instantiate the telescope with the last `k`
                // arguments of `major` and continue searching the resulting sub-dictionary.
                let mut resolved_major = major.clone();
                loop {
                    self.tick()?;
                    match resolved_major.node() {
                        ExprNode::FVar { id } => {
                            if let Some(local) = self.txn.lctx.find(id)
                                && let Some(let_value) = &local.value
                            {
                                resolved_major = let_value.clone();
                            } else {
                                break;
                            }
                        }
                        ExprNode::LetE {
                            value: let_value,
                            body,
                            ..
                        } => {
                            resolved_major = self.substitute(body, let_value)?;
                        }
                        ExprNode::MData { expr, .. } => {
                            resolved_major = expr.clone();
                        }
                        _ => break,
                    }
                }
                let (_, major_args) = self.course_spine(&resolved_major)?;
                let mut binder_count = 0usize;
                let mut probe = type_.clone();
                loop {
                    self.tick()?;
                    match probe.node() {
                        ExprNode::ForallE { body, .. } => {
                            binder_count += 1;
                            probe = body.clone();
                        }
                        ExprNode::MData { expr, .. } => {
                            probe = expr.clone();
                        }
                        _ => break,
                    }
                }
                if binder_count > 0 && major_args.len() >= binder_count {
                    let tail = &major_args[major_args.len() - binder_count..];
                    let mut instantiated_type = type_;
                    let mut instantiated_value = value;
                    let mut matched = true;
                    for arg in tail {
                        self.tick()?;
                        instantiated_type = self.whnf(&instantiated_type)?;
                        let ExprNode::ForallE {
                            binder_type, body, ..
                        } = instantiated_type.node()
                        else {
                            matched = false;
                            break;
                        };
                        let Some(arg_type) = self.known_type(arg)? else {
                            matched = false;
                            break;
                        };
                        if !self.coercion_kernel_eq(arg_type, binder_type.clone())? {
                            matched = false;
                            break;
                        }
                        instantiated_type = self.substitute(body, arg)?;
                        instantiated_value = Expr::app(instantiated_value, arg.clone());
                    }
                    if matched {
                        pending.push((instantiated_type, instantiated_value));
                    }
                }
            }
        }
        Ok(None)
    }
}
