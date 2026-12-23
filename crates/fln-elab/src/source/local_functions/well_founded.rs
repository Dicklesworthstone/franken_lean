//! `let rec` and `where` functions that recurse on a decreasing measure.
//!
//! The logical fixpoint is irreducible, so it cannot be inlined into the owner as a
//! structural local is: the owner could neither unfold it nor be compiled. Like the pin's
//! `MutualClosure`, the function becomes `owner.go`, a constant closed over the locals it
//! reads, and the owner calls that constant. It passes both checkers before its owner does.
use super::*;

impl Context {
    /// Elaborate the body of `build` by well-founded recursion, leaving its compiler body in
    /// `build.executable`. The result is still open over the function's parameters.
    pub(in crate::source) fn well_founded_local_function(
        &mut self,
        build: &mut Build<'_>,
    ) -> Result<Typed, NatDefinitionElabError> {
        let Some(name) = build.lift_name.clone() else {
            return Err(NatDefinitionElabError::UnexpectedSyntax {
                expected: if self.local_function_lifting.parent.is_none() {
                    // The pin compiles a query's term as an unsafe definition of its own.
                    "a declaration around a well-founded local function"
                } else {
                    // Inside a recursive owner the pin compiles the two as one mutual group.
                    "a well-founded local function in a definition that is not recursive itself"
                },
            });
        };
        let syntax = original(self, build.value_syntax)?;
        let expected = build
            .result_type
            .clone()
            .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
        let hint = match &build.binding.termination {
            Some(recursion::TerminationHint::WellFounded { hint, .. }) => hint.clone(),
            _ => recursion::WellFoundedHint::automatic(),
        };
        let mut locals = build.saved.clone();
        for parameter in &build.parameters {
            self.tick()?;
            tactics::eliminate::add_local(&mut locals, parameter);
        }
        self.txn.lctx = locals;
        self.local_function_lifting.parent = Some(name.clone());
        // This run's effects belong to the local function, not to its owner.
        let first = std::mem::replace(
            &mut self.local_function_lifting.first_deferred,
            self.deferred_local_functions.len(),
        );
        let owner_definition = self.well_founded_definition;
        let owner_executable = self.well_founded_executable.take();
        let result = self.local_well_founded_body(
            (&name, &build.binding.name),
            &build.parameters,
            syntax,
            Some(expected),
            &hint,
            build.header_parameters,
        );
        self.local_function_lifting.first_deferred = first;
        self.well_founded_definition = owner_definition;
        build.executable = std::mem::replace(&mut self.well_founded_executable, owner_executable);
        let value = result?;
        if build.executable.is_none() {
            return Err(failure(SourceInferenceError::Scope));
        }
        Ok(value)
    }

    /// The types and bodies whose universes the owner's generalization must also cover.
    pub(in crate::source) fn well_founded_local_roots(&self) -> Vec<[Expr; 2]> {
        self.deferred_local_functions
            .iter()
            .filter_map(|local| Some((&local.value, local.well_founded.as_ref()?)))
            .flat_map(|(value, executable)| {
                [
                    [value.type_.clone(), value.value.clone()],
                    [
                        executable.factory.type_.clone(),
                        executable.factory.value.clone(),
                    ],
                ]
            })
            .collect()
    }

    /// Publish each completed well-founded local as its own constant and let the owner call
    /// it. `roots` are the owner's and the locals' types and bodies, with their universes
    /// generalized: every function of the group takes the same universe parameters, in the
    /// order of the pin's `fixLevelParams`.
    pub(in crate::source) fn publish_well_founded_locals(
        &mut self,
        roots: &[Expr],
    ) -> Result<(), NatDefinitionElabError> {
        if !self
            .deferred_local_functions
            .iter()
            .any(|local| local.well_founded.is_some())
        {
            return Ok(());
        }
        let mut closed = Vec::with_capacity(roots.len());
        for root in roots {
            closed.push(self.instantiate(root)?);
        }
        let level_params = self.declaration_levels(&closed)?;
        self.local_function_lifting.group = self
            .deferred_local_functions
            .iter()
            .filter_map(|local| local.lift_name.clone())
            .collect();
        let saved = self.txn.lctx.clone();
        // Source order: a later function may call an earlier one, never the reverse.
        for local in std::mem::take(&mut self.deferred_local_functions) {
            self.tick()?;
            let Deferred {
                id,
                value,
                captures: declared,
                lift_name: Some(name),
                mut lift_context,
                attributes,
                well_founded: Some(mut executable),
                ..
            } = local
            else {
                return Err(failure(SourceInferenceError::Scope));
            };
            let mut term = self.finish(value)?;
            // Read the compiler body where its captures are still in scope.
            self.txn.lctx = lift_context.clone();
            executable.factory = self.finish(executable.factory)?;
            for local in &executable.unfolded {
                let initializer = local
                    .value
                    .clone()
                    .ok_or_else(|| failure(SourceInferenceError::Scope))?;
                for part in [
                    &mut term.value,
                    &mut term.type_,
                    &mut executable.factory.value,
                    &mut executable.factory.type_,
                ] {
                    *part = self.unfold_let(part, &local.id, &initializer)?;
                }
                // A capture's type may read the variable as well.
                let mut unfolded = LocalContext::new();
                for capture in lift_context.decls() {
                    self.tick()?;
                    let mut capture = capture.clone();
                    if capture.id != local.id {
                        capture.type_ = self.unfold_let(&capture.type_, &local.id, &initializer)?;
                    }
                    tactics::eliminate::add_local(&mut unfolded, &capture);
                }
                lift_context = unfolded;
            }
            for part in [&mut term.value, &mut executable.factory.value] {
                *part = self.beta_reduce_local_applications(part)?;
            }
            let captures = self.close_over_captures(&mut term, &lift_context)?;
            let base = ConstantVal {
                name: name.clone(),
                level_params: level_params.clone(),
                type_: term.type_,
            };
            let sort = self
                .known_type(&base.type_)?
                .ok_or_else(|| failure(SourceInferenceError::ExpectedType))?;
            let proof = matches!(self.whnf(&sort)?.node(), ExprNode::Sort { level } if level.is_always_zero());
            if proof {
                if attributes.reducibility.is_some() || attributes.inlining {
                    return Err(NatDefinitionElabError::UnexpectedSyntax {
                        expected: "reducibility or inlining attribute on a data local definition",
                    });
                }
                self.txn.lctx = LocalContext::new();
                self.expose_auxiliary_declaration(Declaration::Thm(
                    fln_env::constants::TheoremVal {
                        base,
                        value: term.value,
                        all: vec![name.clone()],
                    },
                ))?;
            } else {
                if !self.declaration_is_noncomputable {
                    self.noncomputable_definition |=
                        self.check_definition_codegen(&executable.factory)?;
                }
                self.txn.lctx = LocalContext::new();
                self.publish_well_founded_definition(
                    DefinitionVal {
                        base,
                        value: term.value,
                        hints: ReducibilityHints::Opaque,
                        safety: DefinitionSafety::Safe,
                        all: vec![name.clone()],
                    },
                    recursion::WellFoundedExecutable {
                        captures: captures.clone(),
                        ..executable
                    },
                    attributes.reducibility,
                )?;
            }
            // The owner's references apply the metavariable to the captures seen when the
            // function was first elaborated; the constant takes those it still reads.
            let mut reference = Expr::const_(
                name,
                level_params.iter().cloned().map(Level::param).collect(),
            );
            for capture in &captures {
                reference = Expr::app(reference, Expr::fvar(capture.id.clone()));
            }
            for local in declared.iter().rev() {
                self.tick()?;
                reference = Expr::lam(
                    local.user_name.clone(),
                    self.instantiate(&local.type_)?,
                    reference
                        .abstract_fvar(&local.id, 0)
                        .map_err(|_| failure(SourceInferenceError::Scope))?,
                    local.binder_info,
                );
            }
            if reference.has_fvar() {
                return Err(failure(SourceInferenceError::Scope));
            }
            self.txn
                .mvars
                .assign(id, reference, AssignmentJustification::UserGiven)
                .map_err(|_| failure(SourceInferenceError::Scope))?;
        }
        self.txn.lctx = saved;
        self.local_function_lifting.levels = Some(level_params);
        Ok(())
    }

    /// `expr` with the `let` variable `id` replaced by its value.
    fn unfold_let(
        &mut self,
        expr: &Expr,
        id: &FVarId,
        value: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let open = self
            .instantiate(expr)?
            .abstract_fvar(id, 0)
            .map_err(|_| failure(SourceInferenceError::Scope))?;
        self.substitute(&open, value)
    }

    /// The pin's `betaReduceLetRecApps` (vendored `Lean/Elab/PreDefinition/Main.lean`): the
    /// source's `let rec go := …; b` leaves `(fun go => b) (owner.go xs)` in the function
    /// around it, and every application of a lambda to published local functions alone is
    /// reduced before that function is stored.
    pub(in crate::source) fn beta_reduce_local_applications(
        &mut self,
        value: &Expr,
    ) -> Result<Expr, NatDefinitionElabError> {
        let group = self.local_function_lifting.group.clone();
        if group.is_empty() {
            return Ok(value.clone());
        }
        let mut value = value.clone();
        // One round for each level of nested local functions.
        loop {
            // `transform` visits an application's head and arguments, never a shorter prefix
            // of the application.
            let mut prefixes = HashSet::new();
            let (reduced, changed) = self.transform_subterms(&value, |context, expr| {
                let ExprNode::App { f, .. } = expr.node() else {
                    return Ok(None);
                };
                prefixes.insert(f.allocation_identity());
                if prefixes.contains(&expr.allocation_identity()) {
                    return Ok(None);
                }
                let mut head = expr;
                while let ExprNode::App { f, a } = head.node() {
                    context.tick()?;
                    let mut argument = a;
                    while let ExprNode::App { f, .. } = argument.node() {
                        argument = f;
                    }
                    if !matches!(argument.node(), ExprNode::Const { name, .. } if group.contains(name))
                    {
                        return Ok(None);
                    }
                    head = f;
                }
                if !matches!(head.node(), ExprNode::Lam { .. }) {
                    return Ok(None);
                }
                context.head_beta(expr.clone()).map(Some)
            })?;
            if !changed {
                return Ok(value);
            }
            value = reduced;
        }
    }

    fn publish_well_founded_definition(
        &mut self,
        mut definition: DefinitionVal,
        executable: recursion::WellFoundedExecutable,
        status: Option<crate::reducibility::Reducibility>,
    ) -> Result<(), NatDefinitionElabError> {
        let name = definition.base.name.clone();
        let sections = executable.captures.len();
        if let Some(body) = self
            .local_function_lifting
            .body_syntaxes
            .get(&name)
            .cloned()
        {
            self.helper_equations(&mut definition, &body, sections)?;
        }
        self.abstract_helper_proofs(&mut definition, None)?;
        definition.hints = self.regular_hints(&definition.value)?;
        if !self.declaration_is_noncomputable {
            let companion = self.close_executable(executable, &definition)?;
            self.local_function_lifting
                .companions
                .push(Declaration::Mutual(vec![companion]));
        }
        self.auxiliary_visibility
            .local_definitions
            .insert(name.clone());
        self.expose_auxiliary_declaration(Declaration::Defn(definition))?;
        // `WF.unfold`'s definitions are irreducible unless the source says otherwise
        // (vendored `Lean/Elab/PreDefinition/WF/Main.lean`).
        let status = status.unwrap_or(crate::reducibility::Reducibility::Irreducible);
        self.txn.env =
            crate::reducibility::register(&self.txn.env, &name, status).map_err(|error| {
                failure(SourceInferenceError::Unification(Box::new(
                    UnificationError::Reducibility(error),
                )))
            })?;
        self.clear_world_caches();
        self.local_function_lifting
            .reducibilities
            .push((name, status));
        Ok(())
    }
}
