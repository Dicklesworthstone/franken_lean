//! Derived proofs and hidden helpers retain their checked implementations in
//! the full world. Only independently checked interfaces enter public replay.
use super::*;
use crate::source_records::{elaboration_outcome, tag_noncomputable};
use fln_elab::source::deriving::{
    DerivingHandler, DerivingTarget, ExistingDeriving, HandlerPublication,
};
use fln_elab::source::scope::SourceScope;
use fln_env::constants::AxiomVal;

pub(super) struct Plan {
    base: Option<ScopedCommandSyntax>,
    namespace: Name,
    steps: Vec<Step>,
}

struct Step {
    handler: DerivingHandler,
    target: DerivingTarget,
    publication: HandlerPublication,
}

pub(super) fn prepare(
    parsed: &ScopedCommandSyntax,
    private: &Engine,
    limits: EngineAdmissionLimits,
    scopes: (&SourceScope, &SourceScope),
) -> Result<Outcome<Option<Plan>>, EngineExecutionError> {
    let (public_scope, private_scope) = scopes;
    let (base, requests) = match parsed {
        ScopedCommandSyntax::Deriving(syntax) => {
            let request = match elaboration_outcome(fln_elab::source::deriving::prepare_existing(
                syntax,
                private.environment(),
                limits.kernel,
                private_scope,
            ))? {
                Outcome::Complete(request) => request,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            if !request.scope.public_declarations {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "a private deriving group entered public publication",
                });
            }
            (None, vec![request])
        }
        ScopedCommandSyntax::Definition(parsed) => {
            let request =
                match elaboration_outcome(fln_elab::source::deriving::prepare(parsed.syntax()))? {
                    Outcome::Complete(Some(request)) if !request.handlers.is_empty() => request,
                    Outcome::Complete(_) => return Ok(Outcome::Complete(None)),
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
            let name = public_scope
                .declaration_name(&request.type_name)
                .map_err(|error| {
                    EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                        fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::NameScope(error),
                        ),
                    ))
                })?;
            let base = parsed.clone().with_expanded_syntax(request.syntax).ok_or(
                EngineExecutionError::UnexpectedPublication {
                    detail: "a deriving suffix must retain its named family declaration",
                },
            )?;
            (
                Some(ScopedCommandSyntax::Definition(base)),
                vec![ExistingDeriving {
                    handlers: request.handlers,
                    targets: vec![DerivingTarget {
                        name,
                        is_record: request.is_record,
                    }],
                    scope: public_scope.clone(),
                }],
            )
        }
        ScopedCommandSyntax::Mutual(members) => {
            let request = match elaboration_outcome(fln_elab::source::deriving::prepare_mutual(
                members,
                private.environment(),
                limits.kernel,
                public_scope,
            ))? {
                Outcome::Complete(Some(request)) if !request.groups.is_empty() => request,
                Outcome::Complete(_) => return Ok(Outcome::Complete(None)),
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            (
                Some(ScopedCommandSyntax::Mutual(request.syntax)),
                request.groups,
            )
        }
        _ => return Ok(Outcome::Complete(None)),
    };
    let definition_base = matches!(&base,
        Some(ScopedCommandSyntax::Definition(base))
            if fln_elab::source::is_definition_body(base.syntax()));
    let paired_base = matches!(&base,
        Some(ScopedCommandSyntax::Definition(base))
            if fln_elab::source::is_record(base.syntax())
                || fln_elab::source::is_definition_body(base.syntax()))
        || matches!(&base, Some(ScopedCommandSyntax::Mutual(_)));
    let namespace = if definition_base {
        requests[0].targets[0].name.parent()
    } else {
        public_scope.namespace.clone()
    };
    let mut steps = Vec::new();
    let mut paired_target = false;
    for request in requests {
        let mut publications = Vec::new();
        for handler in &request.handlers {
            let publication =
                match elaboration_outcome(fln_elab::source::deriving::class_handler_publication(
                    handler,
                    private.environment(),
                    limits.kernel,
                    private_scope,
                ))? {
                    Outcome::Complete(publication) => publication,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
            publications.push(publication);
        }
        paired_target |=
            request
                .targets
                .iter()
                .any(|target| match private.environment().find(&target.name) {
                    Some(ConstantInfo::Defn(_)) => true,
                    Some(ConstantInfo::Induct(family)) => family.all.iter().any(|member| {
                        matches!(
                            private.environment().find(member),
                            Some(ConstantInfo::Induct(info))
                                if info.ctors.iter().any(SourceScope::is_private_name)
                        )
                    }),
                    _ => false,
                });
        // Delta deriving visits targets before classes. Inductive suffix
        // groups already have the pin's first-seen-class/member order.
        let delta = definition_base
            || request.targets.first().is_some_and(|target| {
                matches!(
                    private.environment().find(&target.name),
                    Some(ConstantInfo::Defn(_))
                )
            });
        let (outer_len, inner_len) = if delta {
            (request.targets.len(), request.handlers.len())
        } else {
            (request.handlers.len(), request.targets.len())
        };
        for outer in 0..outer_len {
            for inner in 0..inner_len {
                let (handler, target) = if delta {
                    (inner, outer)
                } else {
                    (outer, inner)
                };
                steps.push(Step {
                    handler: request.handlers[handler].clone(),
                    target: request.targets[target].clone(),
                    publication: publications[handler],
                });
            }
        }
    }
    if !paired_base
        && !paired_target
        && steps.iter().all(|step| {
            matches!(
                step.publication,
                HandlerPublication::Exposed | HandlerPublication::SizeOf
            )
        })
    {
        return Ok(Outcome::Complete(None));
    }
    Ok(Outcome::Complete(Some(Plan {
        base,
        namespace,
        steps,
    })))
}

struct Staged {
    public: Engine,
    private: Engine,
    admissions: Vec<crate::DeclarationAdmission>,
    declarations: Vec<Declaration>,
}

impl PublicWorld<'_> {
    /// Work only on persistent successors until the entire family and all its
    /// handlers pass. A later failure publishes neither world nor its metadata.
    pub(super) fn admit_deriving_plan(
        &mut self,
        source: &[u8],
        plan: Plan,
        equations: StagedPublicEquations,
        original_private: &Engine,
        checking: (&KVMap, EngineAdmissionLimits),
        scopes: (&SourceScope, &SourceScope),
    ) -> Result<Outcome<(Engine, DeclarationBatchAdmission)>, EngineExecutionError> {
        let (options, limits) = checking;
        let (public_scope, private_scope) = scopes;
        let mut staged = Staged {
            public: equations.public,
            private: equations.private,
            admissions: equations.admissions,
            declarations: equations.declarations,
        };
        let mut body_scope = private_scope.clone();
        body_scope.public_declarations = true;
        if plan.base.is_some() {
            body_scope.expose_definitions = public_scope.expose_definitions;
        }
        if let Some(base) = plan.base {
            if matches!(&base, ScopedCommandSyntax::Definition(base)
                if fln_elab::source::is_record(base.syntax())
                    || fln_elab::source::is_definition_body(base.syntax()))
            {
                let checked = match staged.private.admit_public_scoped_command_syntax(
                    &staged.public,
                    source,
                    base,
                    options,
                    limits,
                    public_scope,
                    private_scope,
                )? {
                    Outcome::Complete(checked) => checked,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                if let Some(private) = checked.private_implementation {
                    let private_engine = if checked.metadata_complete {
                        private.engine
                    } else {
                        // Ordinary hidden aliases retain their checked body
                        // here; only their public metadata has yet to replay.
                        // Never replay the same-name public axiom over it.
                        let metadata = replay::Export::capture(
                            &self.module,
                            staged.public.environment(),
                            checked.public.engine.environment(),
                            Vec::new(),
                            self.meter,
                        )
                        .map_err(execution_error)?;
                        match metadata
                            .replay(
                                private.engine,
                                &self.module,
                                options,
                                self.meter,
                                self.cancellation,
                            )
                            .map_err(execution_error)?
                        {
                            Outcome::Complete(engine) => engine,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                    };
                    self.meter
                        .work(checked.public.admissions.len())
                        .map_err(execution_error)?;
                    staged.declarations.extend(
                        checked
                            .public
                            .admissions
                            .into_iter()
                            .map(|admitted| admitted.declaration),
                    );
                    staged.public = checked.public.engine;
                    staged.private = private_engine;
                    staged.admissions.extend(private.admissions);
                } else {
                    match self.stage_derived_data(&mut staged, checked.public, options, limits)? {
                        Outcome::Complete(()) => {}
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                }
            } else {
                let checked = match staged.public.admit_scoped_command_syntax_with_base(
                    source,
                    base,
                    options,
                    limits,
                    public_scope,
                    Some(&self.initial),
                )? {
                    Outcome::Complete(checked) => checked,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                match self.stage_derived_data(&mut staged, checked, options, limits)? {
                    Outcome::Complete(()) => {}
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                }
            }
        }
        for step in &plan.steps {
            let handler = &step.handler;
            let target = &step.target;
            let publication = step.publication;
            self.meter.work(1).map_err(execution_error)?;
            if self
                .cancellation
                .is_some_and(CancellationProbe::is_cancelled)
            {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-module/deriving",
                )));
            }
            if matches!(
                staged.private.environment().find(&target.name),
                Some(ConstantInfo::Defn(_))
            ) {
                // Delta deriving follows the alias's actual exposure,
                // not the inductive handler's helper policy or the current
                // section's exposure setting.
                let exposed = matches!(
                    (
                        staged.public.environment().find(&target.name),
                        staged.private.environment().find(&target.name),
                    ),
                    (Some(ConstantInfo::Defn(public)), Some(ConstantInfo::Defn(private)))
                        if public == private
                );
                let mut scope = if exposed {
                    public_scope.clone()
                } else {
                    body_scope.clone()
                };
                scope.expose_definitions = exposed;
                scope.namespace = plan.namespace.clone();
                scope.computability = if exposed {
                    Some(staged.public.public_computability_provider(&staged.private))
                } else {
                    staged.private.computability_provider()
                };
                let request = ExistingDeriving {
                    handlers: vec![handler.clone()],
                    targets: vec![target.clone()],
                    scope,
                };
                match self.stage_derived_delta(&mut staged, &request, exposed, options, limits)? {
                    Outcome::Complete(()) => {}
                    Outcome::Inconclusive(reason) => {
                        return Ok(Outcome::Inconclusive(reason));
                    }
                    Outcome::InternalFault(fault) => {
                        return Ok(Outcome::InternalFault(fault));
                    }
                }
                continue;
            }
            let Some(ConstantInfo::Induct(family)) =
                staged.private.environment().find(&target.name)
            else {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "derivation requires its admitted inductive target",
                });
            };
            let has_private_constructor = family.all.iter().any(|member| {
                matches!(
                    staged.private.environment().find(member),
                    Some(ConstantInfo::Induct(info))
                        if info.ctors.iter().any(SourceScope::is_private_name)
                )
            });
            if has_private_constructor
                && publication == HandlerPublication::Inhabited
                && family.ctors.len() != 1
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "paired Inhabited derivation over mixed private constructor alternatives",
                });
            }
            if has_private_constructor && publication == HandlerPublication::Exposed {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "paired public deriving helpers for this private-constructor handler",
                });
            }
            let exposed = publication == HandlerPublication::Exposed
                || matches!(
                    publication,
                    HandlerPublication::Inhabited | HandlerPublication::SizeOf
                ) && !has_private_constructor;
            let mut selected_scope = if exposed {
                public_scope.clone()
            } else {
                body_scope.clone()
            };
            if handler.has_expose() {
                selected_scope.expose_definitions = true;
            } else if has_private_constructor
                && matches!(
                    publication,
                    HandlerPublication::Inhabited | HandlerPublication::SizeOf
                )
            {
                // withoutExposeFromCtors removes inherited section exposure
                // for private-constructor helper implementations; exported
                // dictionaries still pass independent public admission.
                selected_scope.expose_definitions = false;
            }
            let request = ExistingDeriving {
                handlers: vec![handler.clone()],
                targets: vec![target.clone()],
                scope: selected_scope,
            };
            let outcome = match publication {
                HandlerPublication::Proof => {
                    self.stage_derived_proof(&mut staged, &request, options, limits)?
                }
                HandlerPublication::HiddenHashHelper => self.stage_derived_hidden_helper(
                    &mut staged,
                    &request,
                    "hash",
                    options,
                    limits,
                )?,
                HandlerPublication::Inhabited if has_private_constructor => self
                    .stage_derived_hidden_helper(
                        &mut staged,
                        &request,
                        "default",
                        options,
                        limits,
                    )?,
                HandlerPublication::SizeOf if has_private_constructor => {
                    self.stage_derived_size_of_private(&mut staged, &request, options, limits)?
                }
                HandlerPublication::Exposed
                | HandlerPublication::Inhabited
                | HandlerPublication::SizeOf => {
                    let checked = match staged.public.admit_existing_deriving(
                        &request,
                        Some(staged.private.environment()),
                        options,
                        limits,
                    )? {
                        Outcome::Complete(checked) => checked,
                        Outcome::Inconclusive(reason) => {
                            return Ok(Outcome::Inconclusive(reason));
                        }
                        Outcome::InternalFault(fault) => {
                            return Ok(Outcome::InternalFault(fault));
                        }
                    };
                    self.stage_derived_data(&mut staged, checked, options, limits)?
                }
            };
            match outcome {
                Outcome::Complete(()) => {}
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        }
        match self.check_new_names(original_private, &staged.public, public_scope)? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/deriving-publication",
            )));
        }
        let batch = DeclarationBatchAdmission {
            engine: staged.private.clone(),
            base_logical_root: original_private.deferred_root(options),
            result_logical_root: staged.private.deferred_root(options),
            admissions: staged.admissions,
            local_instance: None,
            local_symm: Vec::new(),
            local_ext: Vec::new(),
            local_custom_eliminators: Vec::new(),
            local_named_simp: Vec::new(),
            local_simp: Vec::new(),
            congr_theorems: Vec::new(),
        };
        Ok(self
            .commit_public(
                staged.public,
                staged.private.environment(),
                staged.declarations,
                options,
            )?
            .map_complete(|()| (staged.private, batch)))
    }

    fn stage_derived_data(
        &mut self,
        staged: &mut Staged,
        checked: DeclarationBatchAdmission,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        let declarations: Vec<_> = checked
            .admissions
            .iter()
            .map(|admission| admission.declaration.clone())
            .collect();
        self.meter
            .work(declarations.len())
            .map_err(execution_error)?;
        let private = match staged
            .private
            .admit_declarations(&declarations, options, limits)
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(private) => private,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // Replay only this checked public step's journal suffix, retaining the
        // private world's earlier instance order and private declarations.
        let metadata = replay::Export::capture(
            &self.module,
            staged.public.environment(),
            checked.engine.environment(),
            Vec::new(),
            self.meter,
        )
        .map_err(execution_error)?;
        let next = match metadata
            .replay(
                private.engine,
                &self.module,
                options,
                self.meter,
                self.cancellation,
            )
            .map_err(execution_error)?
        {
            Outcome::Complete(next) => next,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        staged.private = next;
        staged.public = checked.engine;
        staged.admissions.extend(private.admissions);
        staged.declarations.extend(declarations);
        Ok(Outcome::Complete(()))
    }

    fn stage_derived_proof(
        &mut self,
        staged: &mut Staged,
        request: &ExistingDeriving,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        let checked = match staged
            .private
            .admit_existing_deriving(request, None, options, limits)?
        {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let [admitted] = checked.admissions.as_slice() else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "a proof deriving handler must admit one complete theorem",
            });
        };
        if !matches!(&admitted.declaration, Declaration::Thm(_)) {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "a proof deriving handler must retain its checked theorem kind",
            });
        }
        self.stage_derived_interface(staged, checked, options, limits)
    }

    fn stage_derived_delta(
        &mut self,
        staged: &mut Staged,
        request: &ExistingDeriving,
        exposed: bool,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        let checked = match if exposed {
            staged.public.admit_existing_deriving(
                request,
                Some(staged.private.environment()),
                options,
                limits,
            )
        } else {
            staged
                .private
                .admit_existing_deriving(request, None, options, limits)
        }? {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let [admitted] = checked.admissions.as_slice() else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "delta deriving must admit one complete dictionary",
            });
        };
        if !exposed {
            return self.stage_derived_interface(staged, checked, options, limits);
        }
        if matches!(&admitted.declaration, Declaration::Defn(_)) {
            return self.stage_derived_data(staged, checked, options, limits);
        }
        if !matches!(&admitted.declaration, Declaration::Thm(_)) {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "delta deriving must retain its checked definition or theorem kind",
            });
        }
        // An exposed alias resolves its dictionary in the public world, even
        // for a Prop-valued class. Keep that independently checked proof in the
        // private world, while publishing only its theorem interface below.
        let mut private = match staged
            .private
            .admit_declarations(std::slice::from_ref(&admitted.declaration), options, limits)
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(private) => private,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let metadata = replay::Export::capture(
            &self.module,
            staged.public.environment(),
            checked.engine.environment(),
            Vec::new(),
            self.meter,
        )
        .map_err(execution_error)?;
        private.engine = match metadata
            .replay(
                private.engine,
                &self.module,
                options,
                self.meter,
                self.cancellation,
            )
            .map_err(execution_error)?
        {
            Outcome::Complete(engine) => engine,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        private.result_logical_root = private.engine.deferred_root(options);
        self.stage_derived_interface(staged, private, options, limits)
    }

    fn stage_derived_interface(
        &mut self,
        staged: &mut Staged,
        checked: DeclarationBatchAdmission,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        let [admitted] = checked.admissions.as_slice() else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "a derived interface requires one complete checked implementation",
            });
        };
        let base = match &admitted.declaration {
            Declaration::Thm(theorem) => &theorem.base,
            Declaration::Defn(definition) if definition.safety == DefinitionSafety::Safe => {
                &definition.base
            }
            _ => {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "a derived interface requires a checked theorem or safe definition",
                });
            }
        };
        let noncomputable = match elaboration_outcome(
            fln_elab::noncomputable::read(checked.engine.environment()).map_err(|error| {
                fln_elab::NatDefinitionElabError::Inference(match error {
                    fln_elab::noncomputable::NoncomputableError::Limit => {
                        fln_elab::source::SourceInferenceError::ResourceLimit
                    }
                    error => fln_elab::source::SourceInferenceError::NoncomputableJournal(error),
                })
            }),
        )? {
            Outcome::Complete(names) => names.contains(&base.name),
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // This is the exact header of the council-admitted implementation. Its
        // independent public check rejects a private dependency before either
        // world becomes observable; the actual body stays in the full world
        // for private replay and native compilation.
        let name = base.name.clone();
        let interface = Declaration::Axiom(AxiomVal {
            base: base.clone(),
            is_unsafe: false,
        });
        let public = match staged
            .public
            .admit_declaration(interface.clone(), options, limits)
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(public) => public,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut next = match public.engine.register_checked_source_instance(
            &name,
            1000,
            None,
            false,
            limits.kernel,
        )? {
            Outcome::Complete(next) => next,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if noncomputable {
            // Register against the public type independently, but preserve the
            // actual checked implementation's non-executable classification.
            next.environment = tag_noncomputable(
                &next,
                &interface,
                &Name::anonymous(),
                &SourceScope::default(),
            )?;
        }
        staged.public = next;
        staged.private = checked.engine;
        staged.admissions.extend(checked.admissions);
        staged.declarations.push(interface);
        Ok(Outcome::Complete(()))
    }

    fn stage_derived_hidden_helper(
        &mut self,
        staged: &mut Staged,
        request: &ExistingDeriving,
        helper_suffix: &str,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        // Hashable always hides its hash implementation. Inhabited does the
        // same for a private constructor's default. The public dictionary only
        // names that checked helper and must pass both public checking seats.
        let checked = match staged
            .private
            .admit_existing_deriving(request, None, options, limits)?
        {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let [helper, dictionary] = checked.admissions.as_slice() else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "hidden-helper deriving must admit its complete helper and dictionary",
            });
        };
        let (Declaration::Defn(helper), Declaration::Defn(dictionary)) =
            (&helper.declaration, &dictionary.declaration)
        else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "hidden-helper deriving must retain its checked definition kinds",
            });
        };
        if helper.safety != DefinitionSafety::Safe
            || dictionary.safety != DefinitionSafety::Safe
            || helper.base.name != Name::str(dictionary.base.name.clone(), helper_suffix)
        {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "hidden-helper deriving requires its actual safe auxiliary definition",
            });
        }
        let name = dictionary.base.name.clone();
        // Build an interface only from the successful helper admission. Its
        // public check rejects any private dependency in the generated header.
        let interface = Declaration::Axiom(AxiomVal {
            base: helper.base.clone(),
            is_unsafe: false,
        });
        let declarations = [interface, Declaration::Defn(dictionary.clone())];
        self.meter
            .work(declarations.len())
            .map_err(execution_error)?;
        let public = match staged
            .public
            .admit_declarations(&declarations, options, limits)
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(public) => public,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let next = match public.engine.register_checked_source_instance(
            &name,
            1000,
            None,
            false,
            limits.kernel,
        )? {
            Outcome::Complete(next) => next,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // Each world registered its own checked instance exactly once. No
        // replay of the public metadata may duplicate the private journal.
        staged.public = next;
        staged.private = checked.engine;
        staged.admissions.extend(checked.admissions);
        staged.declarations.extend(declarations);
        Ok(Outcome::Complete(()))
    }

    fn stage_derived_size_of_private(
        &mut self,
        staged: &mut Staged,
        request: &ExistingDeriving,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        // Matches pinned `Lean/Meta/SizeOf.lean:495-531` under
        // `withoutExposeFromCtors`: `_sizeOf_<k>` helpers export hidden-body
        // interfaces, `_sizeOf_inst` dictionaries stay exposed so public
        // `sizeOf_spec` theorems remain defeq, and private-constructor
        // `sizeOf_spec` theorems remain private to this module.
        let checked = match staged
            .private
            .admit_existing_deriving(request, None, options, limits)?
        {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if checked.admissions.is_empty() {
            staged.private = checked.engine;
            return Ok(Outcome::Complete(()));
        }
        let mut public_defs = Vec::new();
        let mut public_functions = Vec::new();
        let mut public_instances = Vec::new();
        let mut public_specs = Vec::new();
        for admitted in &checked.admissions {
            match &admitted.declaration {
                Declaration::Defn(def) if def.safety == DefinitionSafety::Safe => {
                    if matches!(
                        def.base.name.leaf_view(),
                        fln_core::name::LeafView::Str("_sizeOf_inst")
                    ) {
                        public_instances.push(def.base.name.clone());
                        public_defs.push(Declaration::Defn(def.clone()));
                    } else if matches!(
                        def.base.name.leaf_view(),
                        fln_core::name::LeafView::Str(leaf) if leaf.starts_with("_sizeOf_")
                    ) {
                        public_functions.push(def.base.name.clone());
                        public_defs.push(Declaration::Axiom(AxiomVal {
                            base: def.base.clone(),
                            is_unsafe: false,
                        }));
                    } else {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "private-constructor SizeOf deriving emitted an unexpected definition",
                        });
                    }
                }
                Declaration::Thm(thm)
                    if matches!(
                        thm.base.name.leaf_view(),
                        fln_core::name::LeafView::Str("sizeOf_spec")
                    ) =>
                {
                    if !SourceScope::is_private_name(&thm.base.name.parent()) {
                        public_specs.push((
                            thm.base.name.clone(),
                            Declaration::Axiom(AxiomVal {
                                base: thm.base.clone(),
                                is_unsafe: false,
                            }),
                        ));
                    }
                }
                Declaration::Thm(thm)
                    if matches!(
                        thm.base.name.leaf_view(),
                        fln_core::name::LeafView::Str(leaf)
                            if leaf.starts_with("_sizeOf_") && leaf.ends_with("_eq")
                    ) =>
                {
                    // Nested `_sizeOf_<k>_eq` helpers are proved inside
                    // `withoutExporting do` (`Lean/Meta/SizeOf.lean:454`) and
                    // stay in the private world.
                }
                _ => {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "private-constructor SizeOf deriving emitted an unexpected declaration",
                    });
                }
            }
        }
        self.meter
            .work(public_defs.len() + public_specs.len())
            .map_err(execution_error)?;
        let mut public_engine = if public_defs.is_empty() {
            staged.public.clone()
        } else {
            match staged
                .public
                .admit_declarations(&public_defs, options, limits)
                .map_err(EngineExecutionError::from)?
            {
                Outcome::Complete(public) => public.engine,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        let mut public_declarations = public_defs;
        for fn_name in &public_functions {
            public_engine.environment =
                fln_elab::reducibility::register_default(public_engine.environment(), fn_name)
                    .map_err(|error| {
                        EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                            fln_elab::NatDefinitionElabError::Inference(
                                fln_elab::source::SourceInferenceError::Unification(Box::new(
                                    fln_elab::constraint::unify::UnificationError::Reducibility(
                                        error,
                                    ),
                                )),
                            ),
                        ))
                    })?;
        }
        for inst_name in &public_instances {
            public_engine = match public_engine.register_checked_source_instance(
                inst_name,
                1000,
                None,
                false,
                limits.kernel,
            )? {
                Outcome::Complete(next) => next,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        }
        if !public_specs.is_empty() {
            let spec_decls: Vec<_> = public_specs.iter().map(|(_, decl)| decl.clone()).collect();
            public_engine = match public_engine
                .admit_declarations(&spec_decls, options, limits)
                .map_err(EngineExecutionError::from)?
            {
                Outcome::Complete(public) => public.engine,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            public_declarations.extend(spec_decls);
            for (spec_name, _) in &public_specs {
                let simp_checked = match public_engine.apply_checked_source_simp(
                    spec_name,
                    Some((1000, false, true)),
                    true,
                    true,
                    options,
                    limits,
                )? {
                    Outcome::Complete(simp_checked) => simp_checked,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                public_declarations.extend(
                    simp_checked
                        .admissions
                        .into_iter()
                        .map(|admitted| admitted.declaration),
                );
                public_engine = simp_checked.engine;
            }
        }
        staged.public = public_engine;
        staged.private = checked.engine;
        staged.admissions.extend(checked.admissions);
        staged.declarations.extend(public_declarations);
        Ok(Outcome::Complete(()))
    }
}
