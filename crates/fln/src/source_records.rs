//! One source command may expand to multiple mutually dependent declarations.
//! Preserve the ordinary per-declaration evidence and publish only a full batch.
use super::*;
use fln_kernel::verdict::Verdict;

mod auxiliaries;
mod computed_fields;
mod elaboration;
mod equation_theorems;
pub(crate) use equation_theorems::{may_name_equation_theorems, push_command_admission};
mod library;
mod local_functions;
mod public_body;
mod record_members;
mod simp;
pub(crate) mod traces;
pub use local_functions::SourceDeclarationAdmission;

pub(crate) use elaboration::{
    apply_admission_effects, apply_batch_effects, apply_execution_effects, record_equation_info,
    register_source_reducibility,
};

/// A candidate publication held off to the side until both module worlds and
/// their extension journals are ready. Only the public module driver consumes it.
pub(crate) struct PublicSourceAdmission {
    pub(crate) public: DeclarationBatchAdmission,
    pub(crate) private_implementation: Option<DeclarationBatchAdmission>,
    /// Both checked successors already contain this command's complete
    /// metadata. Ordinary hidden-body admissions instead replay public effects.
    pub(crate) metadata_complete: bool,
}

/// Classify a closed declaration header without changing its declaration kind
/// or granting publication authority. Publication of the complete declaration
/// or its metadata still requires ordinary admission by both checkers.
pub(super) fn declaration_is_proposition(
    environment: &Environment,
    base: &ConstantVal,
    is_unsafe: bool,
    kernel: Budget,
) -> Result<Outcome<bool>, EngineExecutionError> {
    let opaque_definitions = BTreeSet::new();
    let (outcome, non_proposition) = if is_unsafe {
        // The standalone conversion query deliberately has a safe context.
        // Reuse ordinary unsafe declaration checking to ask whether this
        // header has type Prop; neither this private probe nor its verdict
        // publishes a declaration. The original declaration still needs both
        // admission seats under its unchanged safety annotation.
        let probe_name = fresh_generated_command_name(environment, 0)?;
        let probe = Declaration::Defn(DefinitionVal {
            base: ConstantVal {
                name: probe_name.clone(),
                level_params: base.level_params.clone(),
                type_: Expr::sort(Level::zero()),
            },
            value: base.type_.clone(),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Unsafe,
            all: vec![probe_name],
        });
        (
            fln_kernel::check(environment, &probe, kernel),
            RejectClass::DefinitionTypeMismatch,
        )
    } else {
        (
            fln_kernel::check_type_with_unfolding(
                environment,
                &base.level_params,
                &base.type_,
                &Expr::sort(Level::zero()),
                kernel,
                fln_kernel::DefEqUnfolding {
                    opaque_definitions: &opaque_definitions,
                    unfold_theorems: true,
                    allow_unsafe: false,
                },
            ),
            RejectClass::NotDefEq,
        )
    };
    match outcome {
        Outcome::Complete(Verdict::Accepted { .. }) => Ok(Outcome::Complete(true)),
        Outcome::Complete(Verdict::Rejected { class, .. }) if class == non_proposition => {
            Ok(Outcome::Complete(false))
        }
        Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        other => Err(EngineExecutionError::Frontend(
            DefinitionFrontendError::Elaborate(fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::TypeObligation(Box::new(other)),
            )),
        )),
    }
}

/// Elaboration and admission share the same kernel nonanswer convention.
/// Preserve the kernel's complete cause; other frontend errors stay
/// in the error channel. In particular, a failed check is never a declaration.
pub(crate) fn elaboration_outcome<T>(
    result: Result<T, fln_elab::NatDefinitionElabError>,
) -> Result<Outcome<T>, EngineExecutionError> {
    use fln_elab::NatDefinitionElabError;
    use fln_elab::constraint::unify::UnificationError;
    use fln_elab::source::SourceInferenceError;

    let error = match result {
        Ok(value) => return Ok(Outcome::Complete(value)),
        Err(error) => error,
    };
    if let NatDefinitionElabError::Inference(
        SourceInferenceError::ArithmeticInconclusive(reason)
        | SourceInferenceError::NativeEvaluationInconclusive(reason)
        | SourceInferenceError::TacticMacro(fln_elab::tactic_macros::TacticMacroError::Inconclusive(
            reason,
        )),
    ) = &error
    {
        return Ok(Outcome::Inconclusive((**reason).clone()));
    }
    if let NatDefinitionElabError::Inference(SourceInferenceError::NativeEvaluation(
        fln_elab::native::NativeEvaluationError::Fault(fault),
    )) = &error
    {
        return Ok(Outcome::InternalFault(fault.clone()));
    }
    if let NatDefinitionElabError::Inference(SourceInferenceError::TacticMacro(
        fln_elab::tactic_macros::TacticMacroError::InternalFault(fault),
    )) = &error
    {
        return Ok(Outcome::InternalFault(fault.clone()));
    }
    let kernel = match &error {
        NatDefinitionElabError::Inference(SourceInferenceError::TypeObligation(outcome)) => {
            Some(outcome.as_ref())
        }
        NatDefinitionElabError::Inference(SourceInferenceError::Unification(error)) => {
            match error.as_ref() {
                UnificationError::AssignmentCheck { outcome, .. }
                | UnificationError::ConversionCheck { outcome }
                | UnificationError::ConstraintCheck { outcome, .. } => Some(outcome.as_ref()),
                _ => None,
            }
        }
        _ => None,
    };
    match kernel {
        Some(Outcome::Inconclusive(reason)) => Ok(Outcome::Inconclusive(reason.clone())),
        Some(Outcome::InternalFault(fault)) => Ok(Outcome::InternalFault(fault.clone())),
        _ => Err(EngineExecutionError::Frontend(
            DefinitionFrontendError::Elaborate(error),
        )),
    }
}

/// The group admissions record no compiler or tactic-table attributes. Refuse
/// unsupported member attributes here rather than silently dropping them.
fn reject_unsupported_mutual_attributes(
    members: &[fln_syntax::tree::Syntax],
) -> Result<(), EngineExecutionError> {
    for member in members {
        if !fln_elab::source::scope::simp::named::registrations(member)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .is_empty()
        {
            return Err(EngineExecutionError::NotImplemented {
                feature: "named simp registration on a member of a mutual declaration",
            });
        }
        if !fln_elab::source::scope::symm::registrations(member)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .is_empty()
        {
            return Err(EngineExecutionError::NotImplemented {
                feature: "symmetry registration on a member of a mutual declaration",
            });
        }
        if !fln_elab::source::scope::ext::registrations(member)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .is_empty()
        {
            return Err(EngineExecutionError::NotImplemented {
                feature: "extensionality registration on a member of a mutual declaration",
            });
        }
        if !fln_elab::source::scope::grind::registrations(member)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .is_empty()
        {
            return Err(EngineExecutionError::NotImplemented {
                feature: "grind registration on a member of a mutual declaration",
            });
        }
        if !fln_elab::source::scope::congr::registrations(member)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .is_empty()
        {
            return Err(EngineExecutionError::NotImplemented {
                feature: "congr registration on a member of a mutual declaration",
            });
        }
        if !fln_elab::source::scope::eliminators::registrations(member)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .is_empty()
        {
            return Err(EngineExecutionError::NotImplemented {
                feature: "eliminator registration on a member of a mutual declaration",
            });
        }
        if fln_elab::source::scope::simp::macro_inline_requested(member)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
        {
            return Err(EngineExecutionError::Frontend(
                DefinitionFrontendError::Elaborate(
                    fln_elab::source::scope::simp::invalid_macro_inline(member),
                ),
            ));
        }
    }
    Ok(())
}

impl Engine {
    /// Init.Coe marks these class projections semireducible and tags them
    /// with coe_decl. Bare Abbrev hints leave stuck Proj nodes instead of
    /// selecting the field (e.g. the Bool equality needed by source IR).
    pub(super) fn register_seed_coercion(
        &mut self,
        class: Name,
    ) -> Result<(), EngineAdmissionError> {
        let projection = Name::str(class, "coe");
        self.environment = fln_elab::reducibility::register_default(&self.environment, &projection)
            .map_err(|_| EngineAdmissionError::UnexpectedPublication {
                detail: "coercion field reducibility registration failed",
            })?;
        self.environment =
            fln_elab::coe_decl::register(&self.environment, &projection).map_err(|_| {
                EngineAdmissionError::UnexpectedPublication {
                    detail: "coercion field tag registration failed",
                }
            })?;
        Ok(())
    }

    /// Register the seed's explicitly declared structures, including its generated
    /// numeric and coercion dictionaries. The normal structure journal checks
    /// each projection body against the admitted constructor and its field index.
    pub(super) fn register_seed_structures(
        &mut self,
        owners: impl IntoIterator<Item = Name>,
    ) -> Result<(), EngineAdmissionError> {
        use fln_elab::records::imported::{StructureEntry, StructureField};
        let invalid = |_| EngineAdmissionError::UnexpectedPublication {
            detail: "source seed structure registration failed",
        };
        let mut entries = Vec::new();
        for name in owners {
            let mut remaining = fln_elab::records::RecordBudget::default().max_nodes;
            let fields = fln_elab::records::inheritance::direct_fields(
                &self.environment,
                &name,
                &mut remaining,
            )
            .map_err(invalid)?
            .into_iter()
            .map(|(field, _)| StructureField {
                projection: name.append_core(&field),
                name: field,
                binder_info: fln_core::expr::BinderInfo::Default,
                subobject: None,
            })
            .collect();
            entries.push(StructureEntry {
                name,
                fields,
                parents: Vec::new(),
            });
        }
        self.environment =
            fln_elab::records::imported::register(&self.environment, &entries).map_err(invalid)?;
        Ok(())
    }
}

impl EngineBuilder {
    /// Construct a bounded coercion-seed engine using the specified admission limits.
    pub fn build_with_coercion_seed(
        &self,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Engine>, EngineAdmissionError> {
        let engine = match self.build_with_source_seed(limits)? {
            Outcome::Complete(engine) => engine,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let seed = fln_elab::instances::coercions::extension_declarations().map_err(|_| {
            EngineAdmissionError::UnexpectedPublication {
                detail: "coercion seed construction failed",
            }
        })?;
        let mut engine =
            match engine.admit_declarations(&seed.declarations, &self.options, limits)? {
                Outcome::Complete(batch) => batch.engine,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        engine.register_seed_structures(seed.classes.iter().cloned())?;
        for name in seed.classes {
            engine.environment = fln_elab::instances::register_class(&engine.environment, &name)
                .map_err(|_| EngineAdmissionError::UnexpectedPublication {
                    detail: "coercion class registration failed",
                })?;
            engine.register_seed_coercion(name)?;
        }
        for name in seed.instances {
            engine.environment =
                fln_elab::instances::register_instance(&engine.environment, &name, 1000).map_err(
                    |_| EngineAdmissionError::UnexpectedPublication {
                        detail: "coercion instance registration failed",
                    },
                )?;
        }
        library::append_lemmas(engine, limits)
    }

    /// Construct a bounded coercion-seed engine using configured or default calibrated limits.
    pub fn build_coercion_seed(&self) -> Result<Outcome<Engine>, EngineAdmissionError> {
        let limits = self.admission_limits.unwrap_or_else(|| {
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
        });
        self.build_with_coercion_seed(limits)
    }
}

impl Engine {
    fn admit_partial_result(
        &self,
        partial: &fln_elab::source::partial::ElaboratedPartial,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let mut batch = match self.admit_declarations(partial.declarations(), options, limits)? {
            Outcome::Complete(batch) => batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // The private successor has already passed both checkers in its entirety.
        // Failed dependency analysis or metadata publication drops it wholesale.
        let recorded = partial
            .record_codegen(batch.engine.environment())
            .and_then(|env| partial.record_equations(&env));
        match elaboration_outcome(recorded)? {
            Outcome::Complete(environment) => {
                batch.engine.environment = environment;
                // Mutual well-founded members are `@[irreducible]` at the pin
                // (`addPreDefAttributes`); their `_mutual` auxiliary is not.
                for name in partial.irreducible() {
                    let Some(declaration) = partial.declarations().iter().find(|declaration| {
                        matches!(declaration, Declaration::Defn(definition) if &definition.base.name == name)
                    }) else {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "an irreducible mutual member must be an admitted definition",
                        });
                    };
                    elaboration::register_irreducible(&mut batch.engine, declaration)?;
                }
                batch.result_logical_root = batch.engine.logical_root(options);
                Ok(Outcome::Complete(batch))
            }
            Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        }
    }

    /// Build the native source environment with the staged coercion library.
    /// Every class, eliminator, projection and composition instance passes both
    /// checking engines before any of its registrations become observable.
    pub fn with_coercion_seed(
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Self>, EngineAdmissionError> {
        Self::builder().build_with_coercion_seed(limits)
    }

    /// Admit one definition, theorem, instance, structure, class or inductive command,
    /// including a complete `mutual ... end` inductive or partial-definition group.
    /// A record's block and projections all pass K1 and the independent checker
    /// before class metadata is registered. No failed prefix is exposed.
    pub fn admit_source_command(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        self.admit_source_command_in_scope(
            source,
            options,
            limits,
            &self.source_scope_with_options(options),
        )
    }

    pub(crate) fn admit_source_command_in_scope(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        self.admit_source_command_in_scope_with_base(source, options, limits, scope, None)
    }

    /// A file driver can identify definitions introduced by this source file.
    /// Standalone callers retain conservative imported-definition behavior.
    pub(crate) fn admit_source_command_in_scope_with_base(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        source_base: Option<&Environment>,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        // `init_quot` is a checked primitive block, not a named definition with
        // modifiers. The file drivers use the identical control-command path.
        // This byte search is only a prefilter; canonical parsing decides.
        if source
            .windows(b"init_quot".len())
            .any(|part| part == b"init_quot")
            && matches!(
                fln_parse::command_scope::parse(source)
                    .map_err(DefinitionFrontendError::Parse)
                    .map_err(EngineExecutionError::Frontend)?,
                Some(fln_parse::command_scope::ScopeCommand::InitQuot)
            )
        {
            return self
                .admit_declarations(
                    &[fln_elab::seed::quotient_seed_declaration()],
                    options,
                    limits,
                )
                .map_err(EngineExecutionError::from);
        }
        let mut scope = scope.clone();
        if scope.source_site.is_none() {
            scope.source_site = Some(source_check::source_site(source)?);
        }
        let parsed = parse_scoped_command(source)?;
        if !may_name_equation_theorems(source) {
            return self.admit_parsed_command_in_scope(source, parsed, options, limits, &scope);
        }
        self.admit_scoped_command_syntax_with_base(
            source,
            parsed,
            options,
            limits,
            &scope,
            source_base,
        )
    }

    /// Admit already expanded syntax in the caller's exact lexical scope.
    /// Preserve the source buffer only for positions and source-owned metadata;
    /// do not reparse it or replay native template expansion over the result.
    ///
    /// Unlike the ordinary text entry point, this path always discovers equation
    /// references from the supplied syntax: a macro may introduce a reserved
    /// equation name that does not occur in the original source bytes.
    pub(crate) fn admit_scoped_command_syntax_with_base(
        &self,
        source: &[u8],
        parsed: ScopedCommandSyntax,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        source_base: Option<&Environment>,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let mut scope = scope.clone();
        if scope.source_site.is_none() {
            scope.source_site = Some(source_check::source_site(source)?);
        }
        // Equation theorems the command names are generated and admitted first; the
        // command's own admissions follow them in one batch.
        let syntaxes = parsed.syntaxes();
        let realized = match self.realize_equation_theorems(
            &syntaxes,
            &scope,
            options,
            limits,
            source_base,
        )? {
            Outcome::Complete(realized) => realized,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let Some(realized) = realized else {
            return self.admit_parsed_command_in_scope(source, parsed, options, limits, &scope);
        };
        Ok(
            match realized
                .engine
                .admit_parsed_command_in_scope(source, parsed, options, limits, &scope)?
            {
                Outcome::Complete(mut batch) => {
                    let mut admissions = realized.admissions;
                    admissions.append(&mut batch.admissions);
                    batch.admissions = admissions;
                    batch.base_logical_root = realized.base_logical_root;
                    Outcome::Complete(batch)
                }
                other => other,
            },
        )
    }

    fn admit_parsed_command_in_scope(
        &self,
        source: &[u8],
        parsed: ScopedCommandSyntax,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let mut current_scope = scope.clone();
        current_scope.computability = self.computability_provider();
        self.admit_parsed_command_with_bound_scope(
            source,
            parsed,
            options,
            limits,
            &current_scope,
            None,
        )
    }

    /// The caller has bound compiler dependency analysis to these exact checked
    /// predecessors. Public admission uses its paired private predecessor while
    /// every logical operation below continues to use `self.environment()`.
    fn admit_parsed_command_with_bound_scope(
        &self,
        source: &[u8],
        parsed: ScopedCommandSyntax,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        private_names: Option<&Environment>,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let parsed = match parsed {
            ScopedCommandSyntax::Deriving(syntax) => {
                let mut request =
                    match elaboration_outcome(fln_elab::source::deriving::prepare_existing(
                        &syntax,
                        self.environment(),
                        limits.kernel,
                        scope,
                    ))? {
                        Outcome::Complete(request) => request,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                // Preparing a public target selects exposed data publication,
                // but this direct path has no public world to publish into.
                // Hidden helpers and proof handlers must see only an exposure
                // attribute actually requested in the surrounding scope.
                request.scope.expose_definitions = scope.expose_definitions;
                return self.admit_existing_deriving(&request, None, options, limits);
            }
            ScopedCommandSyntax::Mutual(members) => {
                reject_unsupported_mutual_attributes(&members)?;
                if members.iter().any(|member| {
                    fln_elab::source::partial::is_partial(member)
                        || fln_elab::source::partial::is_unsafe_definition(member)
                }) {
                    let declarations = match elaboration_outcome(
                        fln_elab::source::partial::elaborate_group(
                            &members,
                            self.environment(),
                            limits.kernel,
                            scope,
                        ),
                    )? {
                        Outcome::Complete(declarations) => declarations,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    return self.admit_partial_result(&declarations, options, limits);
                }
                if members
                    .iter()
                    .any(fln_elab::source::partial::is_ordinary_group_member)
                {
                    let declarations = match elaboration_outcome(
                        fln_elab::source::partial::elaborate_ordinary_group(
                            &members,
                            self.environment(),
                            limits.kernel,
                            scope,
                        ),
                    )? {
                        Outcome::Complete(declarations) => declarations,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    return self.admit_partial_result(&declarations, options, limits);
                }
                return self.admit_scoped_inductives(&members, options, limits, scope);
            }
            ScopedCommandSyntax::Example(parsed) => {
                return Ok(
                    match self
                        .check_parsed_source_command_in_scope(parsed, options, limits, 0, scope)?
                    {
                        Outcome::Complete(_) => {
                            let root = self.logical_root(options);
                            Outcome::Complete(DeclarationBatchAdmission {
                                engine: self.clone(),
                                base_logical_root: root,
                                result_logical_root: root,
                                admissions: Vec::new(),
                                local_instance: None,
                                local_symm: Vec::new(),
                                local_ext: Vec::new(),
                                local_custom_eliminators: Vec::new(),
                                local_named_simp: Vec::new(),
                                local_simp: Vec::new(),
                                congr_theorems: Vec::new(),
                            })
                        }
                        Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                        Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
                    },
                );
            }
            ScopedCommandSyntax::Definition(parsed) => parsed,
        };
        self.admit_scoped_definition(source, parsed, options, limits, scope, private_names)
    }

    /// Public proof headers are elaborated in the public predecessor; their
    /// hidden implementations pass both checkers in the full predecessor before
    /// a safe signature is proposed to public admission. An explicitly exposed
    /// proof instance additionally passes both checkers in the public world.
    /// Every proof instance remains a theorem privately and an axiom publicly;
    /// the module driver publishes only after metadata can be replayed atomically.
    ///
    /// The original bytes retain source positions only; public signatures and
    /// implementation bodies come from the supplied, already expanded syntax.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn admit_public_scoped_command_syntax(
        &self,
        public: &Engine,
        source: &[u8],
        parsed: ScopedCommandSyntax,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        public_scope: &fln_elab::source::scope::SourceScope,
        private_scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<PublicSourceAdmission>, EngineExecutionError> {
        // Logical elaboration stays in the selected world. Public compiler
        // dependency analysis additionally sees the checked private predecessor,
        // including earlier local bodies hidden behind public axiom headers.
        let mut public_scope = public_scope.clone();
        public_scope.computability = Some(public.public_computability_provider(self));
        let public_scope = &public_scope;
        let mut private_scope = private_scope.clone();
        private_scope.computability = self.computability_provider();
        let private_scope = &private_scope;
        if let ScopedCommandSyntax::Definition(parsed) = &parsed
            && fln_elab::source::is_record(parsed.syntax())
        {
            return self.admit_public_source_record(
                public,
                parsed.syntax(),
                options,
                limits,
                public_scope,
            );
        }
        // Computed getters have hidden logical bodies in a public section,
        // while their cached representation and executable overrides remain
        // exported. The complete pair must be staged before either is visible.
        match &parsed {
            ScopedCommandSyntax::Definition(parsed)
                if fln_elab::source::is_inductive(parsed.syntax()) =>
            {
                if let Some(computed) =
                    fln_elab::source::computed_fields::prepare(parsed.syntax(), private_scope)
                        .map_err(DefinitionFrontendError::Elaborate)
                        .map_err(EngineExecutionError::Frontend)?
                {
                    return self.admit_public_computed_inductive(
                        public,
                        &computed,
                        options,
                        limits,
                        public_scope,
                    );
                }
            }
            ScopedCommandSyntax::Mutual(members) if members.len() == 1 => {
                if let Some(computed) =
                    fln_elab::source::computed_fields::prepare(&members[0], private_scope)
                        .map_err(DefinitionFrontendError::Elaborate)
                        .map_err(EngineExecutionError::Frontend)?
                {
                    return self.admit_public_computed_inductive(
                        public,
                        &computed,
                        options,
                        limits,
                        public_scope,
                    );
                }
            }
            _ => {}
        }
        let parsed = match parsed {
            ScopedCommandSyntax::Deriving(syntax) => {
                // Resolve in the complete predecessor before entering the
                // export world. A private alias may name a public target, but
                // private instance history must not affect its public helpers.
                let mut request =
                    match elaboration_outcome(fln_elab::source::deriving::prepare_existing(
                        &syntax,
                        self.environment(),
                        limits.kernel,
                        private_scope,
                    ))? {
                        Outcome::Complete(request) => request,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                if !request.scope.public_declarations {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "a private deriving group entered public admission",
                    });
                }
                request.scope = public_scope.clone();
                return Ok(
                    match public.admit_existing_deriving(
                        &request,
                        Some(self.environment()),
                        options,
                        limits,
                    )? {
                        Outcome::Complete(public) => Outcome::Complete(PublicSourceAdmission {
                            public,
                            private_implementation: None,
                            metadata_complete: false,
                        }),
                        Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                        Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
                    },
                );
            }
            ScopedCommandSyntax::Mutual(members)
                if members
                    .iter()
                    .all(fln_elab::source::partial::is_ordinary_group_member)
                    && !public_scope.expose_definitions =>
            {
                reject_unsupported_mutual_attributes(&members)?;
                return self.admit_hidden_public_ordinary_group(
                    public,
                    &members,
                    options,
                    limits,
                    public_scope,
                    private_scope,
                );
            }
            ScopedCommandSyntax::Definition(parsed)
                if fln_elab::source::is_definition_body(parsed.syntax())
                    && !public_scope
                        .for_declaration(parsed.syntax())
                        .map_err(DefinitionFrontendError::Elaborate)
                        .map_err(EngineExecutionError::Frontend)?
                        .expose_definitions =>
            {
                return self.admit_hidden_public_definition(
                    public,
                    parsed.syntax(),
                    options,
                    limits,
                    public_scope,
                    private_scope,
                );
            }
            ScopedCommandSyntax::Definition(parsed)
                if fln_elab::source::is_theorem(parsed.syntax())
                    || (fln_elab::source::is_definition_body(parsed.syntax())
                        && !fln_elab::source::partial::is_partial(parsed.syntax()))
                    || fln_elab::source::instance_registration(parsed.syntax())
                        .map_err(DefinitionFrontendError::Elaborate)
                        .map_err(EngineExecutionError::Frontend)?
                        .is_some() =>
            {
                parsed
            }
            parsed => {
                return Ok(
                    match public.admit_parsed_command_with_bound_scope(
                        source,
                        parsed,
                        options,
                        limits,
                        public_scope,
                        Some(self.environment()),
                    )? {
                        Outcome::Complete(public) => Outcome::Complete(PublicSourceAdmission {
                            public,
                            private_implementation: None,
                            metadata_complete: false,
                        }),
                        Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                        Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
                    },
                );
            }
        };
        let worlds = fln_elab::source::TheoremWorlds {
            public: public.environment(),
            private: self.environment(),
            public_scope,
            private_scope,
        };
        let is_theorem = fln_elab::source::is_theorem(parsed.syntax());
        let is_instance = fln_elab::source::is_instance(parsed.syntax());
        let candidate = if is_theorem {
            fln_elab::source::elaborate_public_theorem(parsed.syntax(), &worlds, limits.kernel)
                .map(|theorem| (theorem, true, true))
        } else if is_instance {
            fln_elab::source::elaborate_public_instance(parsed.syntax(), &worlds, limits.kernel)
                .map(|instance| {
                    let proof_valued = instance.proof_valued;
                    let hidden_body = instance.hidden_body;
                    (
                        fln_elab::source::ElaboratedDeclaration {
                            declaration: instance.declaration,
                            auxiliary_declarations: instance.auxiliary_declarations,
                            auxiliary_visibility: instance.auxiliary_visibility,
                            equation_info: instance.equation_info,
                            matchers: instance.matchers,
                            compiled_value: instance.compiled_value,
                            compiled_sunfold: instance.compiled_sunfold,
                            local_functions: instance.local_functions,
                            local_function_reducibilities: instance.local_function_reducibilities,
                            local_function_equations: instance.local_function_equations,
                            irreducible: instance.irreducible,
                            noncomputable: instance.noncomputable,
                        },
                        proof_valued,
                        hidden_body,
                    )
                })
        } else {
            fln_elab::source::elaborate_public_definition(parsed.syntax(), &worlds, limits.kernel)
                .map(|definition| (definition, false, false))
        };
        let (candidate, proof_valued, hidden_body) = match elaboration_outcome(candidate)? {
            Outcome::Complete(candidate) => candidate,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if !proof_valued {
            if hidden_body {
                return self.admit_hidden_public_candidate(
                    public,
                    parsed.syntax(),
                    candidate,
                    options,
                    limits,
                    public_scope,
                    private_scope,
                );
            }
            if is_instance
                && !matches!(&candidate.declaration, Declaration::Defn(definition)
                    if definition.safety == DefinitionSafety::Safe)
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "a public data instance requires its exposed safe definition",
                });
            }
            return self.admit_exposed_public_candidate(
                public,
                parsed.syntax(),
                candidate,
                options,
                limits,
                public_scope,
                private_scope,
            );
        }
        if !matches!(&candidate.declaration, Declaration::Thm(_)) {
            return Err(EngineExecutionError::NotImplemented {
                feature: "a public proof must retain its theorem declaration kind",
            });
        }
        let auxiliaries = match self.admit_public_auxiliaries(
            public,
            &candidate.auxiliary_declarations,
            &candidate.auxiliary_visibility,
            hidden_body,
            options,
            limits,
        )? {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let declaration = if hidden_body {
            candidate.declaration
        } else {
            // Exposure changes the proof's checking world, not its exported
            // declaration kind. Its public auxiliary signatures are already
            // checked, and no hidden predecessor may justify this body.
            let checked = match auxiliaries.public.engine.admit_declarations(
                &[candidate.declaration],
                options,
                limits,
            )? {
                Outcome::Complete(checked) => checked,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            let [admitted] = checked.admissions.as_slice() else {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "an exposed proof instance must admit exactly one public theorem",
                });
            };
            admitted.declaration.clone()
        };
        let mut private_implementation =
            match auxiliaries
                .private
                .engine
                .admit_declarations(&[declaration], options, limits)?
            {
                Outcome::Complete(admitted) => admitted,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        // Inspect the owner's own receipt before prepending its auxiliaries.
        // An earlier auxiliary can never become the owner's public interface.
        let [admitted] = private_implementation.admissions.as_slice() else {
            return Err(EngineExecutionError::NotImplemented {
                feature: "a public proof must admit exactly one checked implementation",
            });
        };
        let Declaration::Thm(theorem) = &admitted.declaration else {
            return Err(EngineExecutionError::NotImplemented {
                feature: "a public proof must preserve its checked theorem declaration",
            });
        };
        let theorem_name = theorem.base.name.clone();
        let interface = Declaration::Axiom(AxiomVal {
            base: theorem.base.clone(),
            is_unsafe: false,
        });
        if fln_elab::source::scope::simp::defeq::direct_rfl(parsed.syntax()) {
            private_implementation.engine.environment =
                fln_elab::source::scope::simp::defeq::infer(
                    private_implementation.engine.environment(),
                    &theorem_name,
                    limits.kernel,
                )
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?;
            private_implementation.result_logical_root =
                private_implementation.engine.logical_root(options);
        }
        let private_implementation = match self.finish_local_function_batch(
            private_implementation,
            &candidate.local_functions,
            &candidate.local_function_reducibilities,
            &candidate.local_function_equations,
            options,
            limits,
        )? {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let private_implementation =
            public_body::prepend_auxiliaries(private_implementation, auxiliaries.private);
        Ok(
            match auxiliaries
                .public
                .engine
                .admit_scoped_candidate_with_private_implementations(
                    parsed.syntax(),
                    interface,
                    false,
                    None,
                    false,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    options,
                    limits,
                    public_scope,
                    Some((&private_implementation.engine, private_scope)),
                )? {
                Outcome::Complete(public) => {
                    let private_implementation = match public_body::sync_public_post_declarations(
                        private_implementation,
                        &public,
                        options,
                        limits,
                    )? {
                        Outcome::Complete(checked) => checked,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    Outcome::Complete(PublicSourceAdmission {
                        public: public_body::prepend_auxiliaries(public, auxiliaries.public),
                        private_implementation: Some(private_implementation),
                        metadata_complete: false,
                    })
                }
                Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
            },
        )
    }

    fn admit_scoped_inductives(
        &self,
        members: &[fln_syntax::tree::Syntax],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let deriving = match elaboration_outcome(fln_elab::source::deriving::prepare_mutual(
            members,
            self.environment(),
            limits.kernel,
            scope,
        ))? {
            Outcome::Complete(request) => request,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let members = deriving
            .as_ref()
            .map_or(members, |request| request.syntax.as_slice());
        let computed = if members.len() == 1 {
            fln_elab::source::computed_fields::prepare(&members[0], scope)
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
        } else {
            // The raw mutual elaborator continues to refuse computed fields;
            // no member may publish a logical-only version of a cached family.
            None
        };
        let family_members = computed
            .as_ref()
            .map_or(members, |computed| std::slice::from_ref(&computed.syntax));
        let candidate = elaboration_outcome(if members.len() == 1 {
            fln_elab::source::scope::elaborate_inductive_with_effects(
                &family_members[0],
                self.environment(),
                limits.kernel,
                fln_elab::records::RecordBudget::default(),
                scope,
            )
        } else {
            fln_elab::source::scope::elaborate_mutual_inductives_with_effects(
                family_members,
                self.environment(),
                limits.kernel,
                fln_elab::records::RecordBudget::default(),
                scope,
            )
        })?;
        let candidate = match candidate {
            Outcome::Complete(candidate) => candidate,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let result = self
            .admit_declarations(&candidate.into_declarations(), options, limits)
            .map_err(EngineExecutionError::from)?;
        // Multi-family mutual blocks never contain classes (`mutual.rs`), but a
        // single-member `mutual class inductive ... end` routes through this path.
        let is_class = members.len() == 1
            && fln_elab::source::class_inductive_registration(&members[0], scope)
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_some();
        let result =
            self.finish_source_inductive_auxiliaries(result, options, limits, scope, is_class)?;
        let result =
            self.finish_source_computed_fields(result, computed.as_ref(), options, limits)?;
        let result = self.finish_source_data_attributes(result, members, options, scope)?;
        let Some(deriving) = deriving else {
            return Ok(result);
        };
        let mut batch = match result {
            Outcome::Complete(batch) => batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // The base family and all requested suffixes remain one unpublished
        // successor. A failure in any later class/member discards the prefix.
        for request in deriving.groups {
            batch = match self.finish_deriving_handlers(
                batch,
                (&request.handlers, &request.targets),
                None,
                options,
                limits,
                &request.scope,
            )? {
                Outcome::Complete(batch) => batch,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        }
        Ok(Outcome::Complete(batch))
    }

    fn finish_source_data_attributes(
        &self,
        result: Outcome<DeclarationBatchAdmission>,
        members: &[fln_syntax::tree::Syntax],
        options: &KVMap,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let Outcome::Complete(mut batch) = result else {
            return Ok(result);
        };
        for syntax in members {
            let class = fln_elab::source::class_inductive_registration(syntax, scope)
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?;
            if let Some(class) = class {
                batch.engine.environment =
                    fln_elab::instances::register_class(batch.engine.environment(), &class)
                        .map_err(|error| {
                            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                                fln_elab::NatDefinitionElabError::Inference(
                                    fln_elab::source::SourceInferenceError::InstanceRegistry(error),
                                ),
                            ))
                        })?;
            }
            let registration =
                fln_elab::source::scope::executable::data_registration(syntax, scope)
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?;
            if let Some((name, rows)) = registration {
                batch.engine.environment = fln_elab::source::scope::executable::apply(
                    batch.engine.environment(),
                    scope,
                    &name,
                    &rows,
                    false,
                )
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?;
            }
            if let Some(protected_name) = fln_elab::source::protected_registration(syntax)
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
            {
                let resolved = scope
                    .for_declaration(syntax)
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?
                    .declaration_name(&protected_name)
                    .map_err(|error| {
                        EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                            fln_elab::NatDefinitionElabError::Inference(
                                fln_elab::source::SourceInferenceError::NameScope(error),
                            ),
                        ))
                    })?;
                batch.engine.environment = tag_protected(&batch.engine, &resolved)?;
            }
            let constructors = fln_elab::source::protected_constructor_registrations(syntax, scope)
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?;
            for constructor in constructors {
                batch.engine.environment = tag_protected(&batch.engine, &constructor)?;
            }
        }
        batch.result_logical_root = batch.engine.logical_root(options);
        Ok(Outcome::Complete(batch))
    }

    /// Admit a scoped candidate before applying its declaration attributes. This
    /// also handles a checked proof's safe public interface: attribute replay
    /// uses the identical name and signature, without exposing its proof.
    #[allow(clippy::too_many_arguments)]
    fn admit_scoped_candidate(
        &self,
        syntax: &fln_syntax::tree::Syntax,
        declaration: Declaration,
        irreducible: bool,
        equation_info: Option<fln_elab::source::equation_theorems::journal::Record>,
        inferred_noncomputable: bool,
        local_functions: Vec<Declaration>,
        local_function_reducibilities: Vec<(Name, fln_elab::reducibility::Reducibility)>,
        local_function_equations: Vec<fln_elab::source::equation_theorems::journal::Record>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        self.admit_scoped_candidate_with_private_implementations(
            syntax,
            declaration,
            irreducible,
            equation_info,
            inferred_noncomputable,
            local_functions,
            local_function_reducibilities,
            local_function_equations,
            options,
            limits,
            scope,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn admit_scoped_candidate_with_private_implementations(
        &self,
        syntax: &fln_syntax::tree::Syntax,
        declaration: Declaration,
        irreducible: bool,
        equation_info: Option<fln_elab::source::equation_theorems::journal::Record>,
        inferred_noncomputable: bool,
        local_functions: Vec<Declaration>,
        local_function_reducibilities: Vec<(Name, fln_elab::reducibility::Reducibility)>,
        local_function_equations: Vec<fln_elab::source::equation_theorems::journal::Record>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        private: Option<(&Engine, &fln_elab::source::scope::SourceScope)>,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let default_priorities = fln_elab::source::default_instance_registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let registration = fln_elab::source::instance_registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let instance_namespace = fln_elab::source::instance_registration_is_scoped(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .then_some(&scope.namespace);
        let local = fln_elab::source::instance_registration_is_local(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let simp = fln_elab::source::scope::simp::registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let local_simp = fln_elab::source::scope::simp::local_registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let named_simp = fln_elab::source::scope::simp::named::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let reducibility = fln_elab::source::scope::simp::reducibility(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let inline_kind = fln_elab::source::scope::simp::inline_kind(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let executable = fln_elab::source::scope::executable::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let symm = fln_elab::source::scope::symm::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let ext = fln_elab::source::scope::ext::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let grind = fln_elab::source::scope::grind::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let congr = fln_elab::source::scope::congr::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let eliminators = fln_elab::source::scope::eliminators::registrations(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let noncomputable = fln_elab::source::noncomputable_registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let protected = fln_elab::source::protected_registration(syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?
            .map(|name| scope.declaration_name(&name))
            .transpose()
            .map_err(|error| {
                EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::NameScope(error),
                    ),
                ))
            })?;
        let result = self
            .admit_declarations(&[declaration], options, limits)
            .map_err(EngineExecutionError::from)?;
        Ok(match result {
            Outcome::Complete(mut batch) => {
                apply_batch_effects(
                    &mut batch,
                    registration.is_some(),
                    irreducible,
                    equation_info.as_ref(),
                    options,
                )?;
                if fln_elab::source::scope::simp::defeq::direct_rfl(syntax) {
                    for admitted in &batch.admissions {
                        let name = match &admitted.declaration {
                            Declaration::Thm(theorem) => &theorem.base.name,
                            Declaration::Defn(definition) => &definition.base.name,
                            _ => continue,
                        };
                        batch.engine.environment = fln_elab::source::scope::simp::defeq::infer(
                            batch.engine.environment(),
                            name,
                            limits.kernel,
                        )
                        .map_err(DefinitionFrontendError::Elaborate)
                        .map_err(EngineExecutionError::Frontend)?;
                    }
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if let Some((name, priority)) = registration {
                    // Definitions, proof theorems and exported interfaces all
                    // retain the exact admitted generated instance name.
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::NotImplemented {
                            feature: "an instance command must admit exactly one declaration",
                        });
                    };
                    let declared = match &admitted.declaration {
                        Declaration::Defn(definition) => &definition.base.name,
                        Declaration::Thm(theorem) => &theorem.base.name,
                        Declaration::Axiom(interface) if !interface.is_unsafe => {
                            &interface.base.name
                        }
                        _ => {
                            return Err(EngineExecutionError::NotImplemented {
                                feature: "an instance command must preserve its checked declaration or proof interface",
                            });
                        }
                    };
                    let name = if name.is_anonymous() {
                        declared.clone()
                    } else {
                        scope.declaration_name(&name).map_err(|error| {
                            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                                fln_elab::NatDefinitionElabError::Inference(
                                    fln_elab::source::SourceInferenceError::NameScope(error),
                                ),
                            ))
                        })?
                    };
                    if &name != declared {
                        return Err(EngineExecutionError::NotImplemented {
                            feature: "instance metadata must name the completed checked declaration",
                        });
                    }
                    batch.engine = match batch.engine.register_checked_source_instance(
                        &name,
                        priority,
                        instance_namespace,
                        local,
                        limits.kernel,
                    )? {
                        Outcome::Complete(engine) => engine,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    batch.local_instance = local.then_some((name, priority));
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if !default_priorities.is_empty() {
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::NotImplemented {
                            feature: "default instance attributes require one checked declaration",
                        });
                    };
                    batch.engine = batch.engine.register_checked_source_defaults(
                        &admitted.declaration,
                        &default_priorities,
                    )?;
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                // The pin applies reducibility after type checking and simp
                // after compilation, independently of inline attribute order.
                if let Some((name, status)) = reducibility {
                    let name = scope.declaration_name(&name).map_err(|error| {
                        EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                            fln_elab::NatDefinitionElabError::Inference(
                                fln_elab::source::SourceInferenceError::NameScope(error),
                            ),
                        ))
                    })?;
                    batch.engine.environment = set_reducibility(&batch.engine, &name, status)?;
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if noncomputable.is_some() || inferred_noncomputable {
                    let name = noncomputable.unwrap_or_else(Name::anonymous);
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::NotImplemented {
                            feature: "noncomputable metadata requires one checked declaration",
                        });
                    };
                    batch.engine.environment =
                        tag_noncomputable(&batch.engine, &admitted.declaration, &name, scope)?;
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if let Some(name) = protected {
                    batch.engine.environment = tag_protected(&batch.engine, &name)?;
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if let Some(kind) = inline_kind {
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::NotImplemented {
                            feature: "inlining metadata requires one checked declaration",
                        });
                    };
                    batch.engine.environment = match (private, &admitted.declaration) {
                        (Some((implementation, _)), Declaration::Axiom(interface)) => {
                            if fln_elab::source::scope::simp::macro_inline_requested(syntax)
                                .map_err(DefinitionFrontendError::Elaborate)
                                .map_err(EngineExecutionError::Frontend)?
                            {
                                return Err(EngineExecutionError::Frontend(
                                    DefinitionFrontendError::Elaborate(
                                        fln_elab::NatDefinitionElabError::UnexpectedSyntax {
                                            expected: "a `macro_inline` attribute on an exposed definition",
                                        },
                                    ),
                                ));
                            }
                            let complete = checked_implementations(implementation, limits)?;
                            fln_elab::macro_inline::register_projected(
                                batch.engine.environment(),
                                &complete,
                                &interface.base.name,
                                kind,
                            )
                            .map_err(inline_error)?
                        }
                        _ => tag_inline(&batch.engine, &admitted.declaration, kind)?,
                    };
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if !executable.is_empty() {
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "executable metadata requires one checked declaration",
                        });
                    };
                    batch.engine.environment =
                        match private {
                            Some((private, private_scope))
                                if executable.iter().any(|attribute| {
                                    matches!(
                                    attribute,
                                    fln_elab::source::scope::executable::Attribute::ImplementedBy(_)
                                )
                                }) =>
                            {
                                tag_public_executable(
                                    &batch.engine,
                                    private,
                                    &admitted.declaration,
                                    scope,
                                    private_scope,
                                    &executable,
                                    limits,
                                )?
                            }
                            _ => tag_executable(
                                &batch.engine,
                                &admitted.declaration,
                                scope,
                                &executable,
                            )?,
                        };
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if !symm.is_empty() {
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "symmetry metadata requires one checked declaration",
                        });
                    };
                    let (environment, local) = match tag_symm(
                        &batch.engine,
                        &admitted.declaration,
                        scope,
                        &symm,
                        limits.kernel,
                    )? {
                        Outcome::Complete(value) => value,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    batch.engine.environment = environment;
                    batch.local_symm = local;
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                let mut ext_iff_candidate = None;
                let mut grind_scope = scope.clone();
                if !ext.is_empty() {
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "extensionality metadata requires one checked declaration",
                        });
                    };
                    let (environment, local) = match tag_ext(
                        &batch.engine,
                        &admitted.declaration,
                        scope,
                        &ext,
                        limits.kernel,
                    )? {
                        Outcome::Complete(value) => value,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    batch.engine.environment = environment;
                    for lemma in &local {
                        let _ = grind_scope
                            .ext_scopes
                            .register_local(batch.engine.environment(), lemma.clone());
                    }
                    if ext.iter().any(|request| request.iff)
                        && let Some(name) = declared_name(&admitted.declaration)
                    {
                        ext_iff_candidate = match elaboration_outcome(
                            fln_elab::source::scope::ext::synthesize_ext_iff(
                                batch.engine.environment(),
                                &grind_scope,
                                name,
                                limits.kernel,
                            ),
                        )? {
                            Outcome::Complete(candidate) => candidate,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                    }
                    batch.local_ext = local;
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if !grind.is_empty() {
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "grind metadata requires one checked declaration",
                        });
                    };
                    let environment = match tag_grind_with_kind_env(
                        &batch.engine,
                        private.map(|(engine, _)| engine.environment()),
                        &admitted.declaration,
                        &grind_scope,
                        &grind,
                        limits.kernel,
                    )? {
                        Outcome::Complete(value) => value,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    batch.engine.environment = environment;
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if !congr.is_empty() {
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "congr metadata requires one checked declaration",
                        });
                    };
                    let name = declared_name(&admitted.declaration).ok_or(
                        EngineExecutionError::UnexpectedPublication {
                            detail: "congr metadata requires one checked constant",
                        },
                    )?;
                    let mut env_changed = false;
                    for request in &congr {
                        match elaboration_outcome(fln_elab::source::scope::congr::validate(
                            batch.engine.environment(),
                            &grind_scope,
                            name,
                            request.priority,
                            limits.kernel,
                        ))? {
                            Outcome::Complete(entry) => match request.kind {
                                fln_elab::source::scope::congr::Kind::Local => {
                                    batch.congr_theorems.push((request.kind, entry));
                                }
                                fln_elab::source::scope::congr::Kind::Global => {
                                    let stored = fln_elab::congr::StoredCongrEntry {
                                        entry,
                                        namespace: None,
                                    };
                                    batch.engine.environment =
                                        fln_elab::congr::register(&batch.engine.environment, stored)
                                            .map_err(|error| {
                                                let elab = if error
                                                    == fln_elab::congr::CongrRegistryError::Limit
                                                {
                                                    fln_elab::NatDefinitionElabError::Inference(
                                                        fln_elab::source::SourceInferenceError::ResourceLimit,
                                                    )
                                                } else {
                                                    fln_elab::NatDefinitionElabError::Inference(
                                                        fln_elab::source::SourceInferenceError::Congr(
                                                            error,
                                                        ),
                                                    )
                                                };
                                                EngineExecutionError::Frontend(
                                                    DefinitionFrontendError::Elaborate(elab),
                                                )
                                            })?;
                                    env_changed = true;
                                }
                                fln_elab::source::scope::congr::Kind::Scoped => {
                                    let scoped_namespace = name.parent();
                                    if scoped_namespace.is_anonymous() {
                                        return Err(EngineExecutionError::Frontend(
                                            DefinitionFrontendError::Elaborate(
                                                fln_elab::NatDefinitionElabError::UnexpectedSyntax {
                                                    expected: "scoped congr inside a namespace",
                                                },
                                            ),
                                        ));
                                    }
                                    let stored = fln_elab::congr::StoredCongrEntry {
                                        entry,
                                        namespace: Some(scoped_namespace),
                                    };
                                    batch.engine.environment =
                                        fln_elab::congr::register(&batch.engine.environment, stored)
                                            .map_err(|error| {
                                                let elab = if error
                                                    == fln_elab::congr::CongrRegistryError::Limit
                                                {
                                                    fln_elab::NatDefinitionElabError::Inference(
                                                        fln_elab::source::SourceInferenceError::ResourceLimit,
                                                    )
                                                } else {
                                                    fln_elab::NatDefinitionElabError::Inference(
                                                        fln_elab::source::SourceInferenceError::Congr(
                                                            error,
                                                        ),
                                                    )
                                                };
                                                EngineExecutionError::Frontend(
                                                    DefinitionFrontendError::Elaborate(elab),
                                                )
                                            })?;
                                    env_changed = true;
                                }
                            },
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                    }
                    if env_changed {
                        batch.result_logical_root = batch.engine.logical_root(options);
                    }
                }
                if !eliminators.is_empty() {
                    let [admitted] = batch.admissions.as_slice() else {
                        return Err(EngineExecutionError::UnexpectedPublication {
                            detail: "eliminator metadata requires one checked declaration",
                        });
                    };
                    let (environment, local) = match tag_eliminators(
                        &batch.engine,
                        &admitted.declaration,
                        scope,
                        &eliminators,
                    )? {
                        Outcome::Complete(value) => value,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    batch.engine.environment = environment;
                    batch.local_custom_eliminators = local;
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                if let Some(declared) = batch
                    .admissions
                    .first()
                    .and_then(|admitted| declared_name(&admitted.declaration))
                    .cloned()
                    && let Some(environment) =
                        tag_deprecated(&batch.engine, syntax, &declared, scope, limits.kernel)?
                {
                    batch.engine.environment = environment;
                    batch.result_logical_root = batch.engine.logical_root(options);
                }
                let batch = match self.finish_local_function_batch(
                    batch,
                    &local_functions,
                    &local_function_reducibilities,
                    &local_function_equations,
                    options,
                    limits,
                )? {
                    Outcome::Complete(batch) => batch,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                let scope = scope
                    .for_declaration(syntax)
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?;
                let mut batch = match self.finish_source_simp_batch(
                    batch,
                    simp,
                    local_simp,
                    &named_simp,
                    &scope,
                    options,
                    limits,
                )? {
                    Outcome::Complete(batch) => batch,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                if let Some(iff_decl) = ext_iff_candidate {
                    let iff_name = declared_name(&iff_decl).cloned();
                    match batch.engine.admit_declaration(iff_decl, options, limits) {
                        Ok(Outcome::Complete(admitted)) => {
                            batch.engine = admitted.engine.clone();
                            if let Some(name) = iff_name
                                && !name.parent().is_anonymous()
                            {
                                batch.engine.environment = tag_protected(&batch.engine, &name)?;
                            }
                            batch.admissions.push(admitted);
                            batch.result_logical_root = batch.engine.logical_root(options);
                        }
                        Ok(Outcome::Inconclusive(reason)) => {
                            return Ok(Outcome::Inconclusive(reason));
                        }
                        Ok(Outcome::InternalFault(fault)) => {
                            return Ok(Outcome::InternalFault(fault));
                        }
                        Err(_) => {
                            // If the synthesized reflexivity proof does not
                            // typecheck in a corner case, skip emitting `_iff`
                            // rather than weakening kernel admission.
                        }
                    }
                }
                return Ok(Outcome::Complete(batch));
            }
            Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
        })
    }

    /// Admit a definition whose body was rejected, with `sorryAx` for the body and its attributes
    /// applied, as the pin's `elabMutualDef` goes on to do. `None` when the rejection is not the
    /// body's or the recovered declaration is itself rejected: the caller reports what it has.
    pub(super) fn admit_recovered_definition(
        &self,
        syntax: &fln_syntax::tree::Syntax,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Option<Outcome<DeclarationBatchAdmission>>, EngineExecutionError> {
        let rejected = |error: &EngineExecutionError| source_check::classify(error).2 == 1;
        let Ok((elaborated, Some(_))) = fln_elab::source::elaborate_definition_with_body_recovery(
            syntax,
            self.environment(),
            limits.kernel,
            scope,
            |error| {
                rejected(&EngineExecutionError::Frontend(
                    DefinitionFrontendError::Elaborate(error.clone()),
                ))
            },
        ) else {
            return Ok(None);
        };
        match self.admit_scoped_elaboration(syntax, elaborated, options, limits, scope) {
            Ok(outcome) => Ok(Some(outcome)),
            Err(error) if rejected(&error) => Ok(None),
            Err(error) => Err(error),
        }
    }

    /// Auxiliary effects are a checked predecessor of the source owner. Keep
    /// owner-specific metadata on its own batch, then prepend the real receipts
    /// only after every attribute and local helper succeeds.
    fn admit_scoped_elaboration(
        &self,
        syntax: &fln_syntax::tree::Syntax,
        elaborated: fln_elab::source::ElaboratedDeclaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let matched = if elaborated.matchers.is_empty() {
            None
        } else {
            match self.admit_matchers(&elaborated.matchers, options, limits)? {
                Outcome::Complete(matched) => matched,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        let after_matchers = matched.as_ref().map_or(self, |batch| &batch.engine);
        let auxiliaries = if elaborated.auxiliary_declarations.is_empty() {
            None
        } else {
            match after_matchers.admit_source_auxiliaries(
                &elaborated.auxiliary_declarations,
                options,
                limits,
            )? {
                Outcome::Complete(batch) => batch,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        let predecessor = auxiliaries
            .as_ref()
            .map_or(after_matchers, |batch| &batch.engine);
        let result = predecessor.admit_scoped_candidate(
            syntax,
            elaborated.declaration,
            elaborated.irreducible,
            elaborated.equation_info,
            elaborated.noncomputable,
            elaborated.local_functions,
            elaborated.local_function_reducibilities,
            elaborated.local_function_equations,
            options,
            limits,
            scope,
        )?;
        Ok(result.map_complete(|mut batch| {
            if let Some(auxiliaries) = auxiliaries {
                batch.base_logical_root = auxiliaries.base_logical_root;
                batch.admissions.splice(0..0, auxiliaries.admissions);
            }
            if let Some(matched) = matched {
                batch.base_logical_root = matched.base_logical_root;
                batch.admissions.splice(0..0, matched.admissions);
            }
            batch
        }))
    }

    /// Register defaults under the actual checked declaration identity, including
    /// anonymous instances, private names and a public proof's safe interface.
    pub(super) fn register_checked_source_defaults(
        &self,
        declaration: &Declaration,
        priorities: &[u32],
    ) -> Result<Self, EngineExecutionError> {
        let name = match declaration {
            Declaration::Defn(definition) => &definition.base.name,
            Declaration::Thm(theorem) => &theorem.base.name,
            Declaration::Opaque(value) if !value.is_unsafe => &value.base.name,
            Declaration::Axiom(interface) if !interface.is_unsafe => &interface.base.name,
            _ => {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "default instance metadata requires a checked safe declaration",
                });
            }
        };
        let mut next = self.clone();
        for &priority in priorities {
            next.environment =
                fln_elab::instances::defaults::register(next.environment(), name, priority)
                    .map_err(|error| {
                        EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                            fln_elab::NatDefinitionElabError::Inference(
                                fln_elab::source::SourceInferenceError::InstanceRegistry(error),
                            ),
                        ))
                    })?;
        }
        Ok(next)
    }

    /// Metadata follows a completed admission. Native instance fallback is
    /// implicitReducible, so proof instances need a known semireducible default;
    /// data instances retain the pin's automatic reducibility behavior.
    pub(super) fn register_checked_source_instance(
        &self,
        name: &Name,
        priority: u32,
        namespace: Option<&Name>,
        local: bool,
        kernel: Budget,
    ) -> Result<Outcome<Engine>, EngineExecutionError> {
        if namespace.is_some_and(Name::is_anonymous) {
            return Err(EngineExecutionError::Frontend(
                DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::UnexpectedSyntax {
                        expected: "scoped instances inside a non-root namespace",
                    },
                ),
            ));
        }
        let info = self
            .environment()
            .find(name)
            .ok_or(EngineExecutionError::NotImplemented {
                feature: "instance metadata requires an already admitted declaration",
            })?;
        let is_unsafe = match info {
            ConstantInfo::Axiom(value) => value.is_unsafe,
            ConstantInfo::Defn(value) => value.safety == DefinitionSafety::Unsafe,
            ConstantInfo::Opaque(value) => value.is_unsafe,
            ConstantInfo::Induct(value) => value.is_unsafe,
            ConstantInfo::Ctor(value) => value.is_unsafe,
            ConstantInfo::Rec(value) => value.is_unsafe,
            ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => false,
        };
        let proof = match declaration_is_proposition(
            self.environment(),
            info.constant_val(),
            is_unsafe,
            kernel,
        )? {
            Outcome::Complete(proof) => proof,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut engine = self.clone();
        let registry_error = |error| {
            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::InstanceRegistry(error),
                ),
            ))
        };
        let registered = if local {
            // The pin rejects uninferable instance parameters at declaration
            // time. Reuse the same bounded telescope/index derivation used by
            // native search; an unsupported model cannot become a local effect.
            let registry = fln_elab::instances::InstanceRegistry::read_arc(engine.environment())
                .map_err(registry_error)?;
            let mut work_left = usize::try_from(kernel.steps)
                .unwrap_or(usize::MAX)
                .min(1_000_000);
            if fln_elab::instances::export::derive_registration_index(
                engine.environment(),
                &registry,
                name,
                &mut work_left,
            )
            .map_err(registry_error)?
            .is_none()
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "a local instance requires a supported inferable telescope and index",
                });
            }
            // Validate the same checked class and declaration as a persistent
            // instance, without publishing its selection beyond the scope.
            fln_elab::instances::scoped::ActiveScopes::default()
                .register_local(engine.environment(), name, priority)
                .map(|()| engine.environment().clone())
        } else {
            match namespace {
                Some(namespace) => fln_elab::instances::scoped::register(
                    engine.environment(),
                    namespace,
                    name,
                    priority,
                ),
                None => {
                    fln_elab::instances::register_instance(engine.environment(), name, priority)
                }
            }
        };
        engine.environment = registered.map_err(registry_error)?;
        if proof || local {
            let registered = if proof {
                fln_elab::reducibility::register_default(engine.environment(), name)
            } else {
                // Local data instances have no persistent instance row
                // from which the usual instance-reducibility fallback
                // could be derived. The status belongs to the declaration.
                fln_elab::reducibility::register(
                    engine.environment(),
                    name,
                    fln_elab::reducibility::Reducibility::InstanceReducible,
                )
            };
            engine.environment = registered.map_err(|error| {
                EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                    fln_elab::NatDefinitionElabError::Inference(
                        fln_elab::source::SourceInferenceError::Unification(Box::new(
                            fln_elab::constraint::unify::UnificationError::Reducibility(error),
                        )),
                    ),
                ))
            })?;
        }
        Ok(Outcome::Complete(engine))
    }

    fn admit_scoped_definition(
        &self,
        source: &[u8],
        parsed: fln_parse::ParsedDefinition,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        private_names: Option<&Environment>,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        if fln_elab::source::partial::is_partial(parsed.syntax()) {
            if !fln_elab::source::scope::simp::named::registrations(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
            {
                return Err(EngineExecutionError::Frontend(
                    DefinitionFrontendError::Elaborate(
                        fln_elab::NatDefinitionElabError::UnexpectedSyntax {
                            expected: "a named simp attribute on a total definition or proof",
                        },
                    ),
                ));
            }
            if !fln_elab::source::scope::symm::registrations(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "symmetry registration on a partial declaration",
                });
            }
            if !fln_elab::source::scope::ext::registrations(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "extensionality registration on a partial declaration",
                });
            }
            if !fln_elab::source::scope::grind::registrations(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "grind registration on a partial declaration",
                });
            }
            if !fln_elab::source::scope::congr::registrations(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "congr registration on a partial declaration",
                });
            }
            if !fln_elab::source::scope::eliminators::registrations(parsed.syntax())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_empty()
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "eliminator registration on a partial declaration",
                });
            }
            let declarations = match elaboration_outcome(fln_elab::source::partial::elaborate(
                parsed.syntax(),
                self.environment(),
                limits.kernel,
                scope,
            ))? {
                Outcome::Complete(declarations) => declarations,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            // One ordinary council batch: a failed companion never publishes
            // the logical default as a successful executable definition.
            return self.admit_partial_result(&declarations, options, limits);
        }
        let deriving =
            match elaboration_outcome(fln_elab::source::deriving::prepare(parsed.syntax()))? {
                Outcome::Complete(request) => request,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        let syntax = deriving
            .as_ref()
            .map_or_else(|| parsed.syntax(), |request| &request.syntax);
        if fln_elab::source::is_inductive(syntax) {
            let computed = fln_elab::source::computed_fields::prepare(syntax, scope)
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?;
            let family_syntax = computed
                .as_ref()
                .map_or(syntax, |computed| &computed.syntax);
            let candidate = match elaboration_outcome(
                fln_elab::source::scope::elaborate_inductive_with_effects(
                    family_syntax,
                    self.environment(),
                    limits.kernel,
                    fln_elab::records::RecordBudget::default(),
                    scope,
                ),
            )? {
                Outcome::Complete(candidate) => candidate,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            let result = self
                .admit_declarations(&candidate.into_declarations(), options, limits)
                .map_err(EngineExecutionError::from)?;
            let is_class = fln_elab::source::class_inductive_registration(syntax, scope)
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?
                .is_some();
            let result =
                self.finish_source_inductive_auxiliaries(result, options, limits, scope, is_class)?;
            let result =
                self.finish_source_computed_fields(result, computed.as_ref(), options, limits)?;
            let result = self.finish_source_data_attributes(
                result,
                std::slice::from_ref(syntax),
                options,
                scope,
            )?;
            return self.finish_source_deriving(result, deriving.as_ref(), options, limits, scope);
        }
        if !fln_elab::source::is_record(syntax) {
            if scope != &fln_elab::source::scope::SourceScope::default()
                || scope.tactic_macros.is_some()
                || fln_elab::source::instance_registration_is_local(parsed.syntax())
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?
                || fln_elab::source::scope::symm::registrations(parsed.syntax())
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?
                    .contains(&fln_elab::source::scope::symm::Kind::Local)
                || !fln_elab::source::scope::ext::registrations(parsed.syntax())
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?
                    .is_empty()
                || !fln_elab::source::scope::congr::registrations(parsed.syntax())
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?
                    .is_empty()
                || fln_elab::source::scope::eliminators::registrations(parsed.syntax())
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?
                    .iter()
                    .any(|request| {
                        request.kind == fln_elab::source::scope::eliminators::Kind::Local
                    })
                || fln_elab::source::scope::simp::local_registration(parsed.syntax())
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?
                    .is_some()
                || fln_elab::source::scope::simp::named::registrations(parsed.syntax())
                    .map_err(DefinitionFrontendError::Elaborate)
                    .map_err(EngineExecutionError::Frontend)?
                    .iter()
                    .any(|registration| {
                        registration.scope
                            == fln_elab::source::scope::simp::named::AttributeScope::Local
                    })
            {
                // Axioms have no private body, but their public headers must
                // still distinguish an unknown binder from a private name.
                let candidate = if let Some(private) = private_names {
                    fln_elab::source::elaborate_definition_with_private_names(
                        syntax,
                        self.environment(),
                        private,
                        limits.kernel,
                        scope,
                    )
                } else {
                    fln_elab::elaborate_definition_with_effects_in_scope_with_budget(
                        syntax,
                        self.environment(),
                        limits.kernel,
                        scope,
                    )
                };
                let elaborated = match elaboration_outcome(candidate)? {
                    Outcome::Complete(declaration) => declaration,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                let result =
                    self.admit_scoped_elaboration(syntax, elaborated, options, limits, scope)?;
                return self.finish_source_deriving(
                    result,
                    deriving.as_ref(),
                    options,
                    limits,
                    scope,
                );
            }
            let result = match self.admit_source_syntax(source, syntax, options, limits)? {
                Outcome::Complete(admitted) => Outcome::Complete(admitted.into_batch()),
                Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
            };
            return self.finish_source_deriving(result, deriving.as_ref(), options, limits, scope);
        }
        let record = match elaboration_outcome(fln_elab::source::scope::elaborate_record(
            syntax,
            self.environment(),
            limits.kernel,
            fln_elab::records::RecordBudget::default(),
            scope,
        ))? {
            Outcome::Complete(record) => record,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let result = self.admit_prepared_source_record(syntax, record, options, limits, scope)?;
        self.finish_source_deriving(result, deriving.as_ref(), options, limits, scope)
    }

    fn finish_source_deriving(
        &self,
        result: Outcome<DeclarationBatchAdmission>,
        request: Option<&fln_elab::source::deriving::DerivingRequest>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let Some(request) = request.filter(|request| !request.handlers.is_empty()) else {
            return Ok(result);
        };
        let batch = match result {
            Outcome::Complete(batch) => batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let frontend = |reason| {
            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(reason),
            ))
        };
        // The declaration's own modifiers decide its name: `private` hides it even in a file
        // whose other declarations are public.
        let declared = scope
            .for_declaration(&request.syntax)
            .map_err(DefinitionFrontendError::Elaborate)
            .map_err(EngineExecutionError::Frontend)?;
        let type_name = declared
            .declaration_name(&request.type_name)
            .map_err(|error| frontend(fln_elab::source::SourceInferenceError::NameScope(error)))?;
        let mut deriving_scope = scope.clone();
        if matches!(
            batch.engine.environment().find(&type_name),
            Some(ConstantInfo::Defn(_))
        ) {
            // A private definition's derived instance is private too; at the pin a private
            // data type's instances keep their ordinary names.
            if fln_elab::source::scope::SourceScope::is_private_name(&type_name) {
                deriving_scope = declared;
            }
            // A suffix elaborates inside the definition's namespace. A later
            // standalone deriving command instead uses its current namespace.
            let mut public_name_scope = scope.clone();
            public_name_scope.public_declarations = true;
            deriving_scope.namespace = public_name_scope
                .declaration_name(&request.type_name)
                .map_err(|error| {
                    frontend(fln_elab::source::SourceInferenceError::NameScope(error))
                })?
                .parent();
        }
        self.finish_deriving_handlers(
            batch,
            (
                &request.handlers,
                &[fln_elab::source::deriving::DerivingTarget {
                    name: type_name,
                    is_record: request.is_record,
                }],
            ),
            None,
            options,
            limits,
            &deriving_scope,
        )
    }

    pub(super) fn admit_existing_deriving(
        &self,
        request: &fln_elab::source::deriving::ExistingDeriving,
        names: Option<&Environment>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let root = self.logical_root(options);
        self.finish_deriving_handlers(
            DeclarationBatchAdmission {
                engine: self.clone(),
                base_logical_root: root,
                result_logical_root: root,
                admissions: Vec::new(),
                local_instance: None,
                local_symm: Vec::new(),
                local_ext: Vec::new(),
                local_custom_eliminators: Vec::new(),
                local_named_simp: Vec::new(),
                local_simp: Vec::new(),
                congr_theorems: Vec::new(),
            },
            (&request.handlers, &request.targets),
            names,
            options,
            limits,
            &request.scope,
        )
    }

    fn finish_deriving_handlers(
        &self,
        mut batch: DeclarationBatchAdmission,
        group: (
            &[fln_elab::source::deriving::DerivingHandler],
            &[fln_elab::source::deriving::DerivingTarget],
        ),
        names: Option<&Environment>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<DeclarationBatchAdmission>, EngineExecutionError> {
        let (handlers, targets) = group;
        if targets.len() > 1
            && targets.iter().all(|target| {
                matches!(
                    batch.engine.environment().find(&target.name),
                    Some(ConstantInfo::Defn(_))
                )
            })
        {
            // Delta deriving traverses definitions first, then handlers;
            // inductive handlers traverse each complete target group instead.
            for target in targets {
                batch = match self.finish_deriving_handlers(
                    batch,
                    (handlers, std::slice::from_ref(target)),
                    names,
                    options,
                    limits,
                    scope,
                )? {
                    Outcome::Complete(batch) => batch,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
            }
            return Ok(Outcome::Complete(batch));
        }
        let frontend = |reason| {
            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(reason),
            ))
        };
        // `applyDerivingHandlers` processes each handler over the complete
        // target group. The caller publishes only this complete successor;
        // failure of any later helper, target, or handler drops the prefix.
        for handler in handlers {
            let size_of =
                match elaboration_outcome(fln_elab::source::deriving::is_size_of_class_handler(
                    handler,
                    batch.engine.environment(),
                    limits.kernel,
                    scope,
                ))? {
                    Outcome::Complete(size_of) => size_of,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
            for target in targets {
                let delta = matches!(
                    batch.engine.environment().find(&target.name),
                    Some(ConstantInfo::Defn(_))
                );
                if size_of
                    && !delta
                    && matches!(
                        handler,
                        fln_elab::source::deriving::DerivingHandler::Named { .. }
                    )
                {
                    batch = match self.finish_source_inductive_size_of(
                        batch,
                        Some(&target.name),
                        options,
                        limits,
                        scope,
                    )? {
                        Outcome::Complete(batch) => batch,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    batch.result_logical_root = batch.engine.logical_root(options);
                    continue;
                }
                let derived = match elaboration_outcome(
                    fln_elab::source::deriving::elaborate_class_handler_with_names(
                        handler,
                        &target.name,
                        target.is_record,
                        batch.engine.environment(),
                        names,
                        limits.kernel,
                        scope,
                    ),
                )? {
                    Outcome::Complete(derived) => derived,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                let mut successor = match batch
                    .engine
                    .admit_declarations(&derived.declarations, options, limits)
                    .map_err(EngineExecutionError::from)?
                {
                    Outcome::Complete(successor) => successor,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                successor.engine.environment = fln_elab::instances::register_instance(
                    successor.engine.environment(),
                    &derived.instance,
                    1000,
                )
                .map_err(|error| {
                    frontend(fln_elab::source::SourceInferenceError::InstanceRegistry(
                        error,
                    ))
                })?;
                let registered = if matches!(
                    successor.engine.environment().find(&derived.instance),
                    Some(ConstantInfo::Thm(_))
                ) {
                    fln_elab::reducibility::register_default(
                        successor.engine.environment(),
                        &derived.instance,
                    )
                } else {
                    fln_elab::reducibility::register(
                        successor.engine.environment(),
                        &derived.instance,
                        fln_elab::reducibility::Reducibility::InstanceReducible,
                    )
                };
                successor.engine.environment = registered.map_err(|error| {
                    frontend(fln_elab::source::SourceInferenceError::Unification(
                        Box::new(fln_elab::constraint::unify::UnificationError::Reducibility(
                            error,
                        )),
                    ))
                })?;
                if delta && scope.noncomputable_section {
                    for admission in &successor.admissions {
                        if matches!(admission.declaration, Declaration::Defn(_)) {
                            successor.engine.environment = tag_noncomputable(
                                &successor.engine,
                                &admission.declaration,
                                &Name::anonymous(),
                                scope,
                            )?;
                        }
                    }
                }
                // Include every checked helper and dictionary in the ordinary
                // admission stream. Module export/replay must see the whole command.
                batch.admissions.extend(successor.admissions);
                batch.engine = successor.engine;
                batch.result_logical_root = batch.engine.logical_root(options);
            }
        }
        Ok(Outcome::Complete(batch))
    }
}

/// The syntax of one command on the checked source path.
pub(crate) enum ScopedCommandSyntax {
    /// A complete `mutual` group, including a single supported member.
    Mutual(Vec<fln_syntax::tree::Syntax>),
    /// An `example`, checked and discarded.
    Example(fln_parse::ParsedSourceCommand),
    /// Derive instances for an already admitted group of inductives or definitions.
    Deriving(fln_syntax::tree::Syntax),
    /// Every other declaration command.
    Definition(fln_parse::ParsedDefinition),
}

impl ScopedCommandSyntax {
    /// Route a classified declaration to its ordinary checked command path.
    /// Examples retain their scratch-only parser view and never become named
    /// declarations, including when a command macro produced the syntax.
    pub(crate) fn from_declaration(parsed: fln_parse::ParsedSourceCommand) -> Option<Self> {
        match parsed.kind() {
            fln_parse::SourceCommandKind::Example => Some(Self::Example(parsed)),
            fln_parse::SourceCommandKind::Definition => {
                if fln_parse::command_scope::mutual::syntax_members(parsed.syntax()).is_some() {
                    parsed.into_mutual().map(Self::Mutual)
                } else {
                    parsed.into_definition().map(Self::Definition)
                }
            }
            _ => None,
        }
    }

    /// The complete declaration trees, retaining mutual source order.
    pub(crate) fn syntaxes(&self) -> Vec<&fln_syntax::tree::Syntax> {
        match self {
            Self::Mutual(members) => members.iter().collect(),
            Self::Example(parsed) => vec![parsed.syntax()],
            Self::Deriving(syntax) => vec![syntax],
            Self::Definition(parsed) => vec![parsed.syntax()],
        }
    }
}

/// Parse one command exactly as [`Engine::admit_source_command_in_scope`] does,
/// consulting the parsers in the same order. Every parser here reads only the
/// command's bytes, which is what lets [`crate::source_check::preflight_source_files`]
/// run this before any environment exists.
pub(crate) fn parse_scoped_command(
    source: &[u8],
) -> Result<ScopedCommandSyntax, EngineExecutionError> {
    parse_scoped_command_with_expansion(source, true)
}

/// Parse the same command forms without running native notation templates.
/// An external expander owns the supplied syntax from this boundary onward.
/// Mutual members retain offsets in the normalized view of the whole group;
/// definitions and examples also retain their original source metadata.
pub(crate) fn parse_scoped_command_without_expansion(
    source: &[u8],
) -> Result<ScopedCommandSyntax, EngineExecutionError> {
    parse_scoped_command_with_expansion(source, false)
}

/// Detect the standalone command without imposing a second full parse on
/// ordinary declarations. The byte search is only a prefilter: the parser's
/// exact command kind, including comments and escaped identifiers, decides.
pub(crate) fn parse_deriving_command(
    source: &[u8],
) -> Result<Option<fln_parse::ParsedSourceCommand>, EngineExecutionError> {
    if !source
        .windows(b"deriving".len())
        .any(|part| part == b"deriving")
    {
        return Ok(None);
    }
    let Ok(parsed) = fln_parse::parse_source_command(source) else {
        // A different command, such as a mutual group with a deriving suffix,
        // may contain this token. Its ordinary parser owns any diagnostic.
        return Ok(None);
    };
    Ok(fln_elab::source::deriving::is_command(parsed.syntax()).then_some(parsed))
}

/// Expand native command macros before selecting a declaration's public or
/// private checking scope. The result also takes the syntax-based equation
/// discovery path, since generated references need not occur in source bytes.
pub(crate) fn parse_native_command_macro(
    source: &[u8],
) -> Result<Option<ScopedCommandSyntax>, EngineExecutionError> {
    let Ok(parsed) = fln_parse::parse_source_command(source) else {
        return Ok(None);
    };
    if !fln_parse::extensions::is_active_command_macro(parsed.syntax()) {
        return Ok(None);
    }
    let parsed = parsed
        .expanded()
        .map_err(DefinitionFrontendError::Parse)
        .map_err(EngineExecutionError::Frontend)?;
    let declaration = ScopedCommandSyntax::from_declaration(parsed).ok_or(
        EngineExecutionError::NotImplemented {
            feature: "a command macro that does not expand to a declaration, example or mutual group",
        },
    )?;
    Ok(Some(declaration))
}

fn parse_scoped_command_with_expansion(
    source: &[u8],
    expand_templates: bool,
) -> Result<ScopedCommandSyntax, EngineExecutionError> {
    if let Some(members) = fln_parse::command_scope::mutual::parse(source)
        .map_err(DefinitionFrontendError::Parse)
        .map_err(EngineExecutionError::Frontend)?
    {
        return Ok(ScopedCommandSyntax::Mutual(members));
    }
    if let Some(parsed) = parse_deriving_command(source)? {
        return Ok(ScopedCommandSyntax::Deriving(parsed.syntax().clone()));
    }
    // Under an entered grammar (`source_check::grammar`), the file's notations are expanded
    // before the elaborator reads the tree.
    let parsed = match fln_parse::parse_definition(source) {
        Ok(parsed) => {
            if expand_templates {
                parsed.expanded()
            } else {
                Ok(parsed)
            }
        }
        Err(original) if expand_templates => {
            // A source-defined command macro has no declaration keyword until
            // expansion. Keep its original source view and route the same
            // declaration/example forms accepted at the imported MacroM door.
            // Syntax declarations, queries and command sequences cannot enter
            // the kernel through this fallback.
            return fln_parse::parse_source_command(source)
                .and_then(fln_parse::ParsedSourceCommand::expanded)
                .and_then(|parsed| ScopedCommandSyntax::from_declaration(parsed).ok_or(original))
                .map_err(DefinitionFrontendError::Parse)
                .map_err(EngineExecutionError::Frontend);
        }
        Err(error) => Err(error),
    }
    .map_err(DefinitionFrontendError::Parse)
    .map_err(EngineExecutionError::Frontend)?;
    if fln_elab::source::scope::is_example(parsed.syntax()) {
        let parsed = fln_parse::parse_source_command(source)
            .and_then(|parsed| {
                if expand_templates {
                    parsed.expanded()
                } else {
                    Ok(parsed)
                }
            })
            .map_err(DefinitionFrontendError::Parse)
            .map_err(EngineExecutionError::Frontend)?;
        return Ok(ScopedCommandSyntax::Example(parsed));
    }
    Ok(ScopedCommandSyntax::Definition(parsed))
}

/// Tag an admitted `protected` declaration in the protected-declaration journal,
/// after the council admitted it, so later commands (and this module's olean)
/// see it as the pin's `addProtected` leaves it. A refusal is the command's.
pub(crate) fn tag_protected(
    engine: &Engine,
    name: &Name,
) -> Result<Environment, EngineExecutionError> {
    fln_elab::protected_names::register_module(engine.environment(), std::slice::from_ref(name))
        .map_err(|error| {
            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::ProtectedJournal(error),
                ),
            ))
        })
}

/// Record an admitted declaration's `@[deprecated …]` in the deprecation journal, after the
/// council admitted it, as the pin's `deprecatedAttr` sets its parameter after type checking:
/// later commands report the declaration's uses. `declared` is the admitted declaration, and its
/// replacement resolves in its namespace. `None` when the command carries no such attribute. A
/// refusal is the command's.
pub(crate) fn tag_deprecated(
    engine: &Engine,
    syntax: &fln_syntax::tree::Syntax,
    declared: &Name,
    scope: &fln_elab::source::scope::SourceScope,
    kernel: Budget,
) -> Result<Option<Environment>, EngineExecutionError> {
    let frontend =
        |error| EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(error));
    fln_elab::source::validate_deprecated_args(syntax, declared, engine.environment(), kernel)
        .map_err(frontend)?;
    let Some(entry) =
        fln_elab::source::deprecation_entry(syntax, declared, engine.environment(), kernel, scope)
            .map_err(frontend)?
    else {
        return Ok(None);
    };
    fln_elab::deprecations::register_module(engine.environment(), &[entry])
        .map(Some)
        .map_err(|error| {
            frontend(fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::DeprecationJournal(error),
            ))
        })
}

/// The admitted declaration a single-declaration command names, which its attributes describe.
pub(crate) fn declared_name(declaration: &Declaration) -> Option<&Name> {
    match declaration {
        Declaration::Defn(value) => Some(&value.base.name),
        Declaration::Thm(value) => Some(&value.base.name),
        Declaration::Opaque(value) => Some(&value.base.name),
        Declaration::Axiom(value) => Some(&value.base.name),
        _ => None,
    }
}

/// Bind a source noncomputable request to the declaration that just passed the council.
/// Anonymous instances take their generated name from that admission. Named requests must
/// match it after namespace/private-name expansion; an unrelated existing declaration is
/// never a valid substitute. The journal only removes a runtime binding, not proof authority.
pub(crate) fn tag_noncomputable(
    engine: &Engine,
    declaration: &Declaration,
    requested: &Name,
    scope: &fln_elab::source::scope::SourceScope,
) -> Result<Environment, EngineExecutionError> {
    let declared = match declaration {
        Declaration::Defn(value) => &value.base.name,
        Declaration::Thm(value) => &value.base.name,
        Declaration::Opaque(value) => &value.base.name,
        // Public proof, opaque, and hidden unsafe interfaces retain the checked declaration's exact name.
        Declaration::Axiom(value) => &value.base.name,
        _ => {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "noncomputable metadata requires one checked declaration",
            });
        }
    };
    let name = if requested.is_anonymous() {
        declared.clone()
    } else {
        scope.declaration_name(requested).map_err(|error| {
            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::NameScope(error),
                ),
            ))
        })?
    };
    if &name != declared {
        return Err(EngineExecutionError::UnexpectedPublication {
            detail: "noncomputable metadata must name the completed checked declaration",
        });
    }
    fln_elab::noncomputable::register(engine.environment(), &name).map_err(|_| {
        EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::UnexpectedSyntax {
                expected: "a noncomputable tag on an admitted declaration",
            },
        ))
    })
}

/// Record a `@[reducible]`-style attribute's status for an admitted declaration of this module
/// (`scope::simp::reducibility` validated it), as the pin's `setReducibilityStatus`.
/// Its semireducible result is the default retained by an inline instance
/// attribute; explicit standalone overrides use the source attribute handler.
pub(crate) fn set_reducibility(
    engine: &Engine,
    name: &Name,
    status: fln_elab::reducibility::Reducibility,
) -> Result<Environment, EngineExecutionError> {
    let registered = if status == fln_elab::reducibility::Reducibility::Semireducible {
        fln_elab::reducibility::register_default(engine.environment(), name)
    } else {
        fln_elab::reducibility::register(engine.environment(), name, status)
    };
    registered.map_err(|error| {
        EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::Unification(Box::new(
                    fln_elab::constraint::unify::UnificationError::Reducibility(error),
                )),
            ),
        ))
    })
}

/// Bind the final inlining choice to the actual admitted name, including
/// generated instance names. The elaborator has checked each macro request.
pub(crate) fn tag_inline(
    engine: &Engine,
    declaration: &Declaration,
    kind: fln_elab::macro_inline::Kind,
) -> Result<Environment, EngineExecutionError> {
    let name = declared_name(declaration).ok_or(EngineExecutionError::UnexpectedPublication {
        detail: "inlining metadata requires one admitted name",
    })?;
    fln_elab::macro_inline::register_kind(engine.environment(), name, kind).map_err(inline_error)
}

fn inline_error(error: fln_elab::macro_inline::MacroInlineError) -> EngineExecutionError {
    match error {
        fln_elab::macro_inline::MacroInlineError::Limit => {
            EngineExecutionError::Ingress(IngressError::MetadataResourceExhausted {
                kind: "native inlining journal capacity",
            })
        }
        _ => EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::MacroInlineJournal(error),
            ),
        )),
    }
}

/// Install executable metadata only after the exact declaration has passed
/// ordinary admission. Logical declarations are never substituted here.
pub(crate) fn tag_executable(
    engine: &Engine,
    declaration: &Declaration,
    scope: &fln_elab::source::scope::SourceScope,
    rows: &[fln_elab::source::scope::executable::Attribute],
) -> Result<Environment, EngineExecutionError> {
    let name = match declaration {
        Declaration::Defn(value) => &value.base.name,
        Declaration::Thm(value) => &value.base.name,
        Declaration::Opaque(value) => &value.base.name,
        Declaration::Axiom(value) => &value.base.name,
        _ => {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "executable metadata requires one checked constant",
            });
        }
    };
    fln_elab::source::scope::executable::apply(engine.environment(), scope, name, rows, false)
        .map_err(DefinitionFrontendError::Elaborate)
        .map_err(EngineExecutionError::Frontend)
}

/// Only compiler replacement targets use the non-exporting source scope. The
/// public owner and every other attribute retain the ordinary public validator.
#[allow(clippy::too_many_arguments)]
fn tag_public_executable(
    public: &Engine,
    private: &Engine,
    declaration: &Declaration,
    scope: &fln_elab::source::scope::SourceScope,
    private_scope: &fln_elab::source::scope::SourceScope,
    rows: &[fln_elab::source::scope::executable::Attribute],
    limits: EngineAdmissionLimits,
) -> Result<Environment, EngineExecutionError> {
    let name = declared_name(declaration).ok_or(EngineExecutionError::UnexpectedPublication {
        detail: "public executable metadata requires one checked constant",
    })?;
    let complete = checked_implementations(private, limits)?;
    fln_elab::source::scope::executable::apply_with_private_implementations(
        public.environment(),
        scope,
        name,
        rows,
        fln_elab::source::scope::executable::PrivateImplementations {
            source: private.environment(),
            complete: &complete,
            scope: private_scope,
        },
    )
    .map_err(DefinitionFrontendError::Elaborate)
    .map_err(EngineExecutionError::Frontend)
}

/// Include prior modules' hidden implementations so rebinding an exact
/// metadata prefix preserves the validation of inherited entries.
fn checked_implementations(
    private: &Engine,
    limits: EngineAdmissionLimits,
) -> Result<Environment, EngineExecutionError> {
    let mut ingress = IngressLimits::default();
    ingress.max_nodes = ingress
        .max_nodes
        .min(usize::try_from(limits.kernel.steps).unwrap_or(usize::MAX));
    private
        .runtime_environment(ingress)
        .map(|complete| complete.environment)
        .map_err(|error| match error {
            IngressError::UnsupportedNode { kind } => {
                EngineExecutionError::NotImplemented { feature: kind }
            }
            error => EngineExecutionError::Ingress(error),
        })
}

/// Compile metadata from the exact admitted type. Keep local registrations in
/// the source receipt so only the caller's successful lexical batch selects them.
pub(crate) fn tag_symm(
    engine: &Engine,
    declaration: &Declaration,
    scope: &fln_elab::source::scope::SourceScope,
    kinds: &[fln_elab::source::scope::symm::Kind],
    kernel: Budget,
) -> Result<Outcome<(Environment, Vec<fln_elab::symm::SymmLemma>)>, EngineExecutionError> {
    use fln_elab::source::scope::symm;
    let name = declared_name(declaration).ok_or(EngineExecutionError::UnexpectedPublication {
        detail: "symmetry metadata requires one checked constant",
    })?;
    let lemma = match elaboration_outcome(symm::compile(engine.environment(), scope, name, kernel))?
    {
        Outcome::Complete(lemma) => lemma,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    let mut scope = scope.clone();
    let environment =
        match elaboration_outcome(symm::apply(engine.environment(), &mut scope, &lemma, kinds))? {
            Outcome::Complete(environment) => environment,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
    let local = kinds
        .iter()
        .filter(|kind| **kind == symm::Kind::Local)
        .map(|_| lemma.clone())
        .collect();
    Ok(Outcome::Complete((environment, local)))
}

/// Validate and register inline `@[ext ...]` attributes on a newly admitted
/// declaration. Local extensionality lemmas stay in the source receipt and
/// never enter module exports.
pub(crate) fn tag_ext(
    engine: &Engine,
    declaration: &Declaration,
    scope: &fln_elab::source::scope::SourceScope,
    requests: &[fln_elab::source::scope::ext::Request],
    kernel: Budget,
) -> Result<Outcome<(Environment, Vec<fln_elab::ext::ExtLemma>)>, EngineExecutionError> {
    use fln_elab::source::scope::ext;
    let name = declared_name(declaration).ok_or(EngineExecutionError::UnexpectedPublication {
        detail: "extensionality metadata requires one checked constant",
    })?;
    let mut scope = scope.clone();
    elaboration_outcome(ext::apply(
        engine.environment(),
        &mut scope,
        name,
        requests,
        kernel,
        false,
    ))
}

/// Validate and apply inline `@[grind ...]` attributes on a newly admitted
/// declaration, registering any compatible native `grind_patterns` rows.
pub(crate) fn tag_grind(
    engine: &Engine,
    declaration: &Declaration,
    scope: &fln_elab::source::scope::SourceScope,
    requests: &[fln_elab::source::scope::grind::Request],
    kernel: Budget,
) -> Result<Outcome<Environment>, EngineExecutionError> {
    tag_grind_with_kind_env(engine, None, declaration, scope, requests, kernel)
}

/// Like [`tag_grind`], consulting `kind_environment` (e.g. a module's private
/// world) to distinguish erased `public theorem` / unexposed `public def`
/// interfaces from genuine axioms.
pub(crate) fn tag_grind_with_kind_env(
    engine: &Engine,
    kind_environment: Option<&Environment>,
    declaration: &Declaration,
    scope: &fln_elab::source::scope::SourceScope,
    requests: &[fln_elab::source::scope::grind::Request],
    kernel: Budget,
) -> Result<Outcome<Environment>, EngineExecutionError> {
    use fln_elab::source::scope::grind;
    let name = declared_name(declaration).ok_or(EngineExecutionError::UnexpectedPublication {
        detail: "grind metadata requires one checked constant",
    })?;
    elaboration_outcome(grind::apply_with_kind_env(
        engine.environment(),
        kind_environment,
        scope,
        name,
        requests,
        kernel,
        false,
    ))
}

/// Validate and register inline `cases_eliminator`, `induction_eliminator` and
/// `elab_as_elim` attributes on a newly admitted declaration. Local custom
/// eliminators stay in the source receipt and never enter module exports.
pub(crate) fn tag_eliminators(
    engine: &Engine,
    declaration: &Declaration,
    scope: &fln_elab::source::scope::SourceScope,
    requests: &[fln_elab::source::scope::eliminators::Request],
) -> Result<
    Outcome<(
        Environment,
        Vec<fln_elab::custom_eliminators::CustomEliminator>,
    )>,
    EngineExecutionError,
> {
    use fln_elab::source::scope::eliminators;
    let name = declared_name(declaration).ok_or(EngineExecutionError::UnexpectedPublication {
        detail: "eliminator metadata requires one checked constant",
    })?;
    let mut scope = scope.clone();
    elaboration_outcome(eliminators::apply(
        engine.environment(),
        &mut scope,
        name,
        requests,
        false,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::MVarId;
    use fln_core::outcome::{Inconclusive, InternalFault};
    use fln_elab::NatDefinitionElabError;
    use fln_elab::constraint::{ConstraintId, unify::UnificationError};
    use fln_elab::source::SourceInferenceError;
    use fln_kernel::verdict::{Consumption, RejectClass, Verdict};

    #[test]
    fn unsafe_header_classification_preserves_errors_budget_and_safety() {
        let kernel = Budget::for_stack_bytes(2 * 1024 * 1024);
        let options = KVMap::new();
        let carrier = Name::from_components(["UnsafeCarrier"]);
        let proposition = Name::from_components(["UnsafeProposition"]);
        let declarations = [
            (carrier.clone(), Expr::sort(Level::one())),
            (proposition.clone(), Expr::sort(Level::zero())),
            (Name::num(Name::anonymous(), 0), Expr::sort(Level::zero())),
        ]
        .map(|(name, type_)| {
            Declaration::Axiom(AxiomVal {
                base: ConstantVal {
                    name,
                    level_params: Vec::new(),
                    type_,
                },
                is_unsafe: true,
            })
        });
        let admitted = Engine::from_environment(Environment::new())
            .admit_declarations(&declarations, &options, EngineAdmissionLimits::new(kernel))
            .unwrap()
            .into_complete()
            .unwrap();
        let environment = admitted.engine.environment();
        let header = |type_| ConstantVal {
            name: Name::from_components(["candidate"]),
            level_params: Vec::new(),
            type_,
        };
        for (name, proof) in [(carrier, false), (proposition.clone(), true)] {
            assert_eq!(
                declaration_is_proposition(
                    environment,
                    &header(Expr::const_(name, Vec::new())),
                    true,
                    kernel,
                )
                .unwrap()
                .into_complete()
                .unwrap(),
                proof,
            );
        }
        for (type_, is_unsafe, class) in [
            (
                Expr::const_(proposition.clone(), Vec::new()),
                false,
                RejectClass::SafetyViolation,
            ),
            (
                Expr::app(Expr::sort(Level::zero()), Expr::sort(Level::zero())),
                true,
                RejectClass::FunctionExpected,
            ),
            (
                Expr::const_(Name::from_components(["unknown"]), Vec::new()),
                true,
                RejectClass::UnknownConstant,
            ),
        ] {
            let error = declaration_is_proposition(environment, &header(type_), is_unsafe, kernel)
                .unwrap_err();
            let EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                NatDefinitionElabError::Inference(SourceInferenceError::TypeObligation(outcome)),
            )) = error
            else {
                panic!("expected the original type obligation error: {error:?}");
            };
            assert!(
                matches!(*outcome, Outcome::Complete(Verdict::Rejected { class: actual, .. }) if actual == class)
            );
        }
        assert!(matches!(
            declaration_is_proposition(
                environment,
                &header(Expr::const_(proposition, Vec::new())),
                true,
                kernel.narrowed(0, kernel.depth),
            )
            .unwrap(),
            Outcome::Inconclusive(_),
        ));
        assert_eq!(environment.len(), declarations.len());
        assert!(!environment.contains(&Name::num(Name::anonymous(), 1)));
    }

    #[test]
    fn raw_command_parser_preserves_templates_for_the_external_expander() {
        use crate::source_check::grammar::{Resolution, SourceGrammar};
        use fln_syntax::tree::Syntax;

        let has_atom = |syntax: &Syntax, expected: &str| {
            let mut pending = vec![syntax];
            while let Some(syntax) = pending.pop() {
                match syntax {
                    Syntax::Node { args, .. } => pending.extend(args),
                    Syntax::Atom { val, .. } if val == expected => return true,
                    _ => {}
                }
            }
            false
        };
        let mut grammar = SourceGrammar::implicit_init();
        assert!(
            grammar
                .declare(
                    b"notation \"picked!\" => 7",
                    |_| Resolution::Nothing,
                    |_| false,
                )
                .unwrap()
        );
        for source in [
            "-- λ🦀\r\ndef chosen : Nat := picked!\r\n",
            "-- λ🦀\r\nexample : Nat := picked!\r\n",
        ] {
            let raw = grammar
                .enter(|| parse_scoped_command_without_expansion(source.as_bytes()))
                .unwrap();
            let ordinary = grammar
                .enter(|| parse_scoped_command(source.as_bytes()))
                .unwrap();
            let (raw_syntax, ordinary_syntax) = match (&raw, &ordinary) {
                (
                    ScopedCommandSyntax::Definition(raw),
                    ScopedCommandSyntax::Definition(ordinary),
                ) => {
                    assert_eq!(raw.reconstruct_original(), source.as_bytes());
                    assert_eq!(raw.source_view(), ordinary.source_view());
                    assert_eq!(raw.epilogue(), ordinary.epilogue());
                    (raw.syntax(), ordinary.syntax())
                }
                (ScopedCommandSyntax::Example(raw), ScopedCommandSyntax::Example(ordinary)) => {
                    assert_eq!(raw.reconstruct_original(), source.as_bytes());
                    assert_eq!(raw.source_view(), ordinary.source_view());
                    assert_eq!(raw.epilogue(), ordinary.epilogue());
                    (raw.syntax(), ordinary.syntax())
                }
                _ => panic!("raw parsing must preserve the ordinary command classification"),
            };
            assert!(has_atom(raw_syntax, "picked!"));
            assert!(!has_atom(ordinary_syntax, "picked!"));
            assert!(has_atom(ordinary_syntax, "7"));
            assert_ne!(raw_syntax, ordinary_syntax);
        }
    }

    #[test]
    fn raw_mutual_members_share_the_whole_groups_normalized_source_coordinates() {
        use fln_syntax::source::{SourceInfo, SourceText};
        use fln_syntax::tree::Syntax;
        use fln_syntax::view::SourceView;

        let source =
            "-- λ🦀\r\nmutual\r\n  def first : Nat := 7\r\n  def second : Nat := first\r\nend\r\n";
        let ScopedCommandSyntax::Mutual(raw) =
            parse_scoped_command_without_expansion(source.as_bytes()).unwrap()
        else {
            panic!("raw parsing must retain the complete mutual group");
        };
        let ScopedCommandSyntax::Mutual(ordinary) =
            parse_scoped_command(source.as_bytes()).unwrap()
        else {
            panic!("ordinary parsing must retain the complete mutual group");
        };
        assert_eq!(raw, ordinary);
        assert_eq!(raw.len(), 2);
        let view = SourceView::of(&SourceText::from_utf8(source.as_bytes()).unwrap());
        let mut pending = vec![&raw[1]];
        let mut named_member = false;
        while let Some(syntax) = pending.pop() {
            match syntax {
                Syntax::Node { args, .. } => pending.extend(args),
                Syntax::Ident {
                    info, raw_val, val, ..
                } if *val == Name::from_components(["second"]) => {
                    let SourceInfo::Original { pos, .. } = info else {
                        panic!("a parsed member name retains its original position");
                    };
                    assert_eq!(raw_val.text(view.normalized()), Some("second"));
                    assert_eq!(pos.0, view.normalized().as_str().find("second").unwrap());
                    assert_eq!(view.to_original(*pos).0, source.find("second").unwrap());
                    named_member = true;
                }
                _ => {}
            }
        }
        assert!(named_member);
    }

    #[test]
    fn expanded_syntax_in_the_default_scope_never_reparses_original_source() {
        let options = KVMap::new();
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let engine = Engine::with_source_seed(limits)
            .unwrap()
            .into_complete()
            .unwrap();
        let root = engine.logical_root(&options);
        let original = b"def chosen : Nat := 1";
        let expanded = parse_scoped_command(b"def chosen : Nat := 2").unwrap();
        let admitted = engine
            .admit_scoped_command_syntax_with_base(
                original,
                expanded,
                &options,
                limits,
                &fln_elab::source::scope::SourceScope::default(),
                Some(engine.environment()),
            )
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(admitted.base_logical_root, root);
        admitted
            .engine
            .admit_source_command(
                b"theorem kept_expansion : chosen = 2 := by rfl",
                &options,
                limits,
            )
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(engine.logical_root(&options), root);
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["chosen"]))
        );
    }

    #[test]
    fn expanded_syntax_realizes_equations_absent_from_source_without_leaking_failed_admissions() {
        let options = KVMap::new();
        let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let seed = Engine::with_source_seed(limits)
            .unwrap()
            .into_complete()
            .unwrap();
        let engine = seed
            .admit_source_command(b"def N.wrapped (n : Nat) : Nat := n + 1", &options, limits)
            .unwrap()
            .into_complete()
            .unwrap()
            .engine;
        let root = engine.logical_root(&options);
        let equation = Name::from_components(["N", "wrapped", "eq_1"]);
        let theorem = Name::from_components(["N", "result"]);
        let mut scope = engine.base_source_scope();
        scope.namespace = Name::from_components(["N"]);
        assert!(!engine.environment().contains(&equation));

        // This isolates the already-expanded admission seam. The original
        // source carries no equation request; the supplied replacement tree
        // does. Neither re-reading the original proof nor applying its text
        // prefilter is allowed to discard the replacement's dependency.
        let original = b"theorem result (n : Nat) : wrapped n = n + 1 := by rfl";
        assert!(!may_name_equation_theorems(original));
        let expanded =
            parse_scoped_command(b"theorem result (n : Nat) : wrapped n = n + 1 := wrapped.eq_1 n")
                .unwrap();
        let admitted = engine
            .admit_scoped_command_syntax_with_base(
                original,
                expanded,
                &options,
                limits,
                &scope,
                Some(seed.environment()),
            )
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(admitted.base_logical_root, root);
        assert_eq!(
            admitted.result_logical_root,
            admitted.engine.logical_root(&options)
        );
        assert_eq!(
            admitted
                .admissions
                .iter()
                .filter_map(|row| declared_name(&row.declaration))
                .collect::<Vec<_>>(),
            vec![&equation, &theorem],
            "the expanded dependency has its own preceding council admission"
        );
        assert!(admitted.engine.environment().contains(&equation));
        assert!(admitted.engine.environment().contains(&theorem));
        assert_eq!(engine.logical_root(&options), root);
        assert!(!engine.environment().contains(&equation));
        assert!(!engine.environment().contains(&theorem));

        // The same dependency can be checked privately before the expanded
        // theorem fails. Neither the auxiliary nor a successor may escape.
        let original = b"theorem bad (n : Nat) : wrapped n = n := by rfl";
        assert!(!may_name_equation_theorems(original));
        let expanded =
            parse_scoped_command(b"theorem bad (n : Nat) : wrapped n = n := wrapped.eq_1 n")
                .unwrap();
        let failure = engine.admit_scoped_command_syntax_with_base(
            original,
            expanded,
            &options,
            limits,
            &scope,
            Some(seed.environment()),
        );
        assert!(matches!(failure, Err(EngineExecutionError::Frontend(_))));
        assert_eq!(engine.logical_root(&options), root);
        assert!(!engine.environment().contains(&equation));
        assert!(
            !engine
                .environment()
                .contains(&Name::from_components(["N", "bad"]))
        );
    }

    #[test]
    fn kernel_carriers_preserve_nonanswers_and_never_turn_verdict_errors_into_values() {
        // Adapter coverage, including a planted internal fault and the currently
        // unobserved source ConstraintCheck carrier; not live kernel-fault proof.
        for outcome in [
            Outcome::Inconclusive(Inconclusive::cancelled("kernel probe").with_progress("term")),
            Outcome::InternalFault(
                InternalFault::new("FL-INV-07", "probe").with_evidence("adapter test"),
            ),
            Outcome::Complete(Verdict::Rejected {
                class: RejectClass::TypeMismatch,
                message: "probe".into(),
                consumption: Consumption::default(),
            }),
            Outcome::Complete(Verdict::Accepted {
                consumption: Consumption::default(),
            }),
        ] {
            for inference in [
                SourceInferenceError::TypeObligation(Box::new(outcome.clone())),
                SourceInferenceError::Unification(Box::new(UnificationError::AssignmentCheck {
                    id: MVarId(Name::from_components(["probe"])),
                    outcome: Box::new(outcome.clone()),
                })),
                SourceInferenceError::Unification(Box::new(UnificationError::ConversionCheck {
                    outcome: Box::new(outcome.clone()),
                })),
                SourceInferenceError::Unification(Box::new(UnificationError::ConstraintCheck {
                    id: ConstraintId(0),
                    outcome: Box::new(outcome.clone()),
                })),
            ] {
                let error = NatDefinitionElabError::Inference(inference);
                let result = elaboration_outcome::<()>(Err(error.clone()));
                match &outcome {
                    Outcome::Inconclusive(reason) => assert!(
                        matches!(result, Ok(Outcome::Inconclusive(ref actual)) if actual == reason)
                    ),
                    Outcome::InternalFault(fault) => assert!(
                        matches!(result, Ok(Outcome::InternalFault(ref actual)) if actual == fault)
                    ),
                    Outcome::Complete(_) => assert!(
                        matches!(result, Err(EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(ref actual))) if actual == &error)
                    ),
                }
            }
        }
        let ordinary = NatDefinitionElabError::Inference(SourceInferenceError::ResourceLimit);
        assert!(
            matches!(elaboration_outcome::<()>(Err(ordinary.clone())), Err(EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(actual))) if actual == ordinary)
        );
        assert!(matches!(
            elaboration_outcome(Ok(17)),
            Ok(Outcome::Complete(17))
        ));
    }
}
