//! Separate public and private source worlds. Exported declarations are checked
//! against exported imports and prior exports. A hidden proof fixes its statement
//! in that world, checks its implementation privately, and exports the checked signature.
//! Every declaration still passes ordinary admission; no caller-authored proof is trusted.
use super::*;
use crate::source_records::ScopedCommandSyntax;

mod deriving;

/// This receipt is private to the source module driver. Public source interfaces
/// are checked against the exported predecessor. A private-named constructor
/// may remain in an exported inductive's kernel family; its presence grants no
/// source access and does not expose private projections or helper bodies.
#[derive(Clone)]
pub(crate) struct PublicWorldSnapshot {
    engine: Engine,
    scope: fln_elab::source::scope::SourceScope,
    declarations_len: usize,
}

/// Where a loop of its own over the commands that follow begins.
pub(super) struct PublicWorldStart {
    initial: Environment,
    engine: Engine,
    scope: fln_elab::source::scope::SourceScope,
}

impl PublicWorldStart {
    pub(super) fn engine(&self) -> &Engine {
        &self.engine
    }

    pub(super) fn open<'a>(
        self,
        module: &Name,
        meter: &'a mut Meter,
        cancellation: Option<&'a dyn CancellationProbe>,
    ) -> PublicWorld<'a> {
        PublicWorld {
            module: module.clone(),
            initial: self.initial,
            engine: self.engine,
            scope: self.scope,
            declarations: Vec::new(),
            meter,
            cancellation,
        }
    }
}

pub(crate) struct PublicWorld<'a> {
    module: Name,
    initial: Environment,
    engine: Engine,
    scope: fln_elab::source::scope::SourceScope,
    declarations: Vec<Declaration>,
    meter: &'a mut Meter,
    cancellation: Option<&'a dyn CancellationProbe>,
}

struct StagedPublicEquations {
    public: Engine,
    private: Engine,
    admissions: Vec<crate::DeclarationAdmission>,
    declarations: Vec<Declaration>,
}

pub(crate) struct PrivateSourceAdmission {
    pub(crate) engine: Engine,
    pub(crate) admission: DeclarationBatchAdmission,
    pub(crate) traces: Vec<fln_elab::source::trace::SourceTrace>,
}

enum PrivateCommand<'a> {
    Source,
    Parsed(Box<ScopedCommandSyntax>),
    Observed(&'a fln_parse::ParsedSourceCommand),
}

impl<'a> PublicWorld<'a> {
    pub(super) fn new(
        module: &Name,
        engine: Engine,
        meter: &'a mut Meter,
        cancellation: Option<&'a dyn CancellationProbe>,
    ) -> Self {
        let scope = fln_elab::source::scope::SourceScope {
            private_module: Some(module.clone()),
            frontier_recursors: engine.mode().permits_frontier(),
            ..engine.base_source_scope()
        };
        Self {
            module: module.clone(),
            initial: engine.environment.clone(),
            engine,
            scope,
            declarations: Vec::new(),
            meter,
            cancellation,
        }
    }

    pub(crate) fn engine(&self) -> &Engine {
        &self.engine
    }

    pub(super) fn start(&self) -> PublicWorldStart {
        PublicWorldStart {
            initial: self.initial.clone(),
            engine: self.engine.with_own_runtime_views(),
            scope: self.scope.clone(),
        }
    }

    pub(crate) fn file_base(&self) -> &Environment {
        &self.initial
    }

    pub(crate) fn scope(&self) -> &fln_elab::source::scope::SourceScope {
        &self.scope
    }

    /// Save the actual final lexical prefix, including private commands between
    /// public declarations. Its activation anchors belong to this engine only.
    pub(crate) fn retain_scope(&mut self, scope: fln_elab::source::scope::SourceScope) {
        self.scope = scope;
    }

    pub(crate) fn snapshot(&self) -> PublicWorldSnapshot {
        PublicWorldSnapshot {
            engine: self.engine.clone(),
            scope: self.scope.clone(),
            declarations_len: self.declarations.len(),
        }
    }

    pub(crate) fn restore(&mut self, snapshot: PublicWorldSnapshot) {
        self.engine = snapshot.engine;
        self.scope = snapshot.scope;
        self.declarations.truncate(snapshot.declarations_len);
    }

    /// A syntax command generates a public meta definition at the pin. Its
    /// implementation has already passed ordinary private admission. Check its
    /// exact signature, or its complete body under explicit `expose` visibility,
    /// again in the public predecessor before making it available to importers.
    pub(crate) fn admit_parser_interface(
        &mut self,
        private: &Engine,
        admitted: &DeclarationBatchAdmission,
        scope: &fln_elab::source::scope::SourceScope,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        if admitted.admissions.is_empty() {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "a source grammar command must have checked implementations",
            });
        }
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/public-parser",
            )));
        }
        let interfaces = admitted
            .admissions
            .iter()
            .map(|row| {
                let Declaration::Defn(definition) = &row.declaration else {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "a source parser implementation must be a definition",
                    });
                };
                if definition.safety != DefinitionSafety::Safe {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "a source parser implementation must be safe",
                    });
                }
                Ok(if scope.expose_definitions {
                    Declaration::Defn(definition.clone())
                } else {
                    Declaration::Axiom(fln_env::constants::AxiomVal {
                        base: definition.base.clone(),
                        is_unsafe: false,
                    })
                })
            })
            .collect::<Result<Vec<_>, EngineExecutionError>>()?;
        let checked = match self
            .engine
            .admit_declarations(&interfaces, options, limits)?
        {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut scope = scope.clone();
        scope.public_declarations = true;
        match self.check_new_names(private, &checked.engine, &scope)? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/public-parser",
            )));
        }
        self.engine = checked.engine;
        self.declarations.extend(interfaces);
        Ok(Outcome::Complete(()))
    }

    /// Stage both grammar journals before publishing either successor. Public
    /// parser activations retain the same descriptions and scoped registration
    /// order as the private implementation, with independently checked names.
    pub(crate) fn publish_grammar(
        &mut self,
        private: &Engine,
        grammar: &grammar::SourceGrammar,
    ) -> Result<Outcome<Engine>, EngineExecutionError> {
        let next_private = grammar.record(private.environment())?;
        let next_public =
            grammar.record_public(private.environment(), self.engine.environment())?;
        replay::Export::capture(
            &self.module,
            self.engine.environment(),
            &next_public,
            Vec::new(),
            self.meter,
        )
        .map_err(execution_error)?;
        replay::Export::capture(
            &self.module,
            private.environment(),
            &next_private,
            Vec::new(),
            self.meter,
        )
        .map_err(execution_error)?;
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/public-grammar",
            )));
        }
        let mut next = private.clone();
        next.environment = next_private;
        self.engine.environment = next_public;
        Ok(Outcome::Complete(next))
    }

    /// An implementation may first request an exposed public definition's
    /// equation. Stage only those checked equations in both worlds; the caller
    /// publishes them only after the complete source command succeeds.
    #[allow(clippy::too_many_arguments)]
    fn stage_command_equations(
        &mut self,
        private: &Engine,
        syntaxes: &[&fln_syntax::tree::Syntax],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        source_base: Option<&Environment>,
    ) -> Result<Outcome<StagedPublicEquations>, EngineExecutionError> {
        use fln_elab::source::equation_theorems::{self as equations, Request, Suffix};
        use fln_elab::source::scope::simp::equations as simp_equations;

        if syntaxes.is_empty() {
            return Ok(Outcome::Complete(StagedPublicEquations {
                public: self.engine.clone(),
                private: private.clone(),
                admissions: Vec::new(),
                declarations: Vec::new(),
            }));
        }
        // Resolve names in the real private lexical scope. A same-spelled
        // private definition must never trigger generation for a public one.
        let requests = match crate::source_records::elaboration_outcome(equations::requests(
            syntaxes,
            private.environment(),
            scope,
            limits.kernel,
        ))? {
            Outcome::Complete(requests) => requests,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut public = self.engine.clone();
        let mut equations = Vec::new();
        for request in requests {
            if self
                .cancellation
                .is_some_and(CancellationProbe::is_cancelled)
            {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-module/private-equations",
                )));
            }
            let origin = match &request {
                Request::Equations(origin) => Some((origin.clone(), true)),
                Request::Name(name) => equations::target(private.environment(), name)
                    .map(|(origin, suffix)| (origin, suffix == Suffix::Equation)),
            };
            let Some((origin, is_equation_family)) = origin else {
                continue;
            };
            if source_base.is_some_and(|base| base.contains(&origin))
                || self.initial.contains(&origin)
            {
                continue;
            }
            // The body must be the same exposed definition in both worlds.
            // Hidden interfaces, private declarations and imported defaults
            // provide no authority to infer an exposed source policy here.
            if !matches!(
                (public.environment().find(&origin), private.environment().find(&origin)),
                (Some(ConstantInfo::Defn(exported)), Some(ConstantInfo::Defn(local)))
                    if exported == local && exported.safety == DefinitionSafety::Safe
            ) {
                continue;
            }
            let prepared =
                if is_equation_family {
                    match crate::source_records::elaboration_outcome(
                        simp_equations::prepare_owned(public.environment(), &origin, limits.kernel),
                    )? {
                        Outcome::Complete(simp_equations::Preparation::Ready(candidate)) => {
                            Some(candidate)
                        }
                        Outcome::Complete(
                            simp_equations::Preparation::NotRequired
                            | simp_equations::Preparation::Unsupported,
                        ) => None,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                } else {
                    None
                };
            if let Some(candidate) = prepared {
                if candidate.existing {
                    continue;
                }
                let status = |environment: &Environment| {
                    fln_elab::reducibility::table(environment)
                        .map(|table| table.status(&origin))
                        .map_err(|error| {
                            fln_elab::NatDefinitionElabError::Inference(
                                fln_elab::source::SourceInferenceError::Unification(Box::new(
                                    fln_elab::constraint::unify::UnificationError::Reducibility(
                                        error,
                                    ),
                                )),
                            )
                        })
                };
                match crate::source_records::elaboration_outcome(
                    status(public.environment()).and_then(|exported| {
                        status(private.environment()).map(|local| exported == local)
                    }),
                )? {
                    Outcome::Complete(true) => {}
                    Outcome::Complete(false) => continue,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                }
                // A private reducibility attribute can differ without changing
                // the constant record. Require the private realization policy and
                // candidate too before moving a public equation into that world.
                match crate::source_records::elaboration_outcome(simp_equations::prepare_owned(
                    private.environment(),
                    &origin,
                    limits.kernel,
                ))? {
                    Outcome::Complete(simp_equations::Preparation::Ready(local))
                        if local == candidate => {}
                    Outcome::Complete(_) => continue,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                }
                let admitted = match public.admit_declaration(
                    candidate.declaration.clone(),
                    options,
                    limits,
                )? {
                    Outcome::Complete(admitted) => admitted,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                public = admitted.engine.clone();
                public.environment = match crate::source_records::elaboration_outcome(
                    simp_equations::finish(public.environment(), &candidate, limits.kernel),
                )? {
                    Outcome::Complete(environment) => environment,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                equations.push(admitted);
            } else {
                // Multi-equation pattern-matched definitions and `eq_def`/`eq_unfold`
                // requests for exposed public definitions use the shared equation
                // realizer when both worlds agree on the exact generated theorems.
                let public_decls =
                    match equations::realize(public.environment(), &request, limits.kernel) {
                        Ok(declarations) => Ok(declarations),
                        Err(fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::EquationTheorem(_),
                        )) => continue,
                        Err(error) => Err(error),
                    };
                let public_decls = match crate::source_records::elaboration_outcome(public_decls)? {
                    Outcome::Complete(declarations) => declarations,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                if public_decls.is_empty() {
                    continue;
                }
                // The publisher makes this comparison. A draft goes by its usual outcome.
                if !crate::look_ahead::draft::is_draft() {
                    let private_decls =
                        match equations::realize(private.environment(), &request, limits.kernel) {
                            Ok(declarations) => Ok(declarations),
                            Err(fln_elab::NatDefinitionElabError::Inference(
                                fln_elab::source::SourceInferenceError::EquationTheorem(_),
                            )) => continue,
                            Err(error) => Err(error),
                        };
                    match crate::source_records::elaboration_outcome(private_decls)? {
                        Outcome::Complete(local) if local == public_decls => {}
                        Outcome::Complete(_) => continue,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                }
                for decl in public_decls {
                    let admitted = match public.admit_declaration(decl, options, limits)? {
                        Outcome::Complete(admitted) => admitted,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                    public = admitted.engine.clone();
                    if let Declaration::Thm(theorem) = &admitted.declaration {
                        public.environment = match crate::source_records::elaboration_outcome(
                            fln_elab::source::scope::simp::defeq::infer_generated(
                                public.environment(),
                                &theorem.base.name,
                                limits.kernel,
                            ),
                        )? {
                            Outcome::Complete(environment) => environment,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                    }
                    equations.push(admitted);
                }
            }
        }
        let declarations: Vec<_> = equations
            .iter()
            .map(|admitted| admitted.declaration.clone())
            .collect();
        let staged = if equations.is_empty() {
            private.clone()
        } else {
            let mut public_scope = scope.clone();
            public_scope.public_declarations = true;
            match self.check_new_names(private, &public, &public_scope)? {
                Outcome::Complete(()) => {}
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
            let export = replay::Export::capture(
                &self.module,
                self.engine.environment(),
                public.environment(),
                declarations.clone(),
                self.meter,
            )
            .map_err(execution_error)?;
            match export
                .replay(
                    private.clone(),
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
            }
        };
        Ok(Outcome::Complete(StagedPublicEquations {
            public,
            private: staged,
            admissions: equations,
            declarations,
        }))
    }

    /// A private theorem's generated public equations remain provisional until
    /// its proof passes both checkers. Executable source retains any observations.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn admit_private_command(
        &mut self,
        private: &Engine,
        source: &[u8],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        source_base: &Environment,
        observed: Option<&fln_parse::ParsedSourceCommand>,
    ) -> Result<Outcome<PrivateSourceAdmission>, EngineExecutionError> {
        let parsed = match observed {
            Some(parsed) => PrivateCommand::Observed(parsed),
            None if crate::source_records::may_name_equation_theorems(source) => {
                PrivateCommand::Parsed(Box::new(crate::source_records::parse_scoped_command(
                    source,
                )?))
            }
            None => PrivateCommand::Source,
        };
        self.admit_private_command_parsed(
            private,
            source,
            parsed,
            options,
            limits,
            scope,
            source_base,
        )
    }

    /// Expanded private implementations may introduce public equation names
    /// absent from the source text. Stage those equations from the exact tree,
    /// and publish neither world until its complete command has been checked.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn admit_private_command_syntax(
        &mut self,
        private: &Engine,
        source: &[u8],
        parsed: ScopedCommandSyntax,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        source_base: &Environment,
    ) -> Result<Outcome<PrivateSourceAdmission>, EngineExecutionError> {
        self.admit_private_command_parsed(
            private,
            source,
            PrivateCommand::Parsed(Box::new(parsed)),
            options,
            limits,
            scope,
            source_base,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn admit_private_command_parsed(
        &mut self,
        private: &Engine,
        source: &[u8],
        parsed: PrivateCommand<'_>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &fln_elab::source::scope::SourceScope,
        source_base: &Environment,
    ) -> Result<Outcome<PrivateSourceAdmission>, EngineExecutionError> {
        let syntaxes = match &parsed {
            PrivateCommand::Parsed(parsed) => parsed.syntaxes(),
            PrivateCommand::Observed(parsed)
                if crate::source_records::may_name_equation_theorems(source) =>
            {
                vec![parsed.syntax()]
            }
            // Ordinary text and observed commands retain the lexical
            // prefilter. Expanded commands always enter through Parsed.
            PrivateCommand::Source | PrivateCommand::Observed(_) => Vec::new(),
        };
        let mut staged = match self.stage_command_equations(
            private,
            &syntaxes,
            options,
            limits,
            scope,
            Some(source_base),
        )? {
            Outcome::Complete(staged) => staged,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let (mut checked, traces) = match parsed {
            PrivateCommand::Source => {
                let checked = match staged.private.admit_source_command_in_scope_with_base(
                    source,
                    options,
                    limits,
                    scope,
                    Some(source_base),
                )? {
                    Outcome::Complete(checked) => checked,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                (checked, Vec::new())
            }
            PrivateCommand::Observed(parsed) => {
                // Observed elaboration has no lazy prepass of its own. Keep the
                // ordinary private equations and their receipts before collecting
                // observations, just as the unobserved command path does.
                let mut equations = match staged.private.realize_equation_theorems(
                    &[parsed.syntax()],
                    scope,
                    options,
                    limits,
                    Some(source_base),
                )? {
                    Outcome::Complete(equations) => equations,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                let engine = equations
                    .as_ref()
                    .map_or(&staged.private, |batch| &batch.engine);
                let mut observed = match engine
                    .admit_observed_source_definition(parsed, options, limits, scope)?
                {
                    Outcome::Complete(observed) => observed,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                if let Some(mut equations) = equations.take() {
                    equations
                        .admissions
                        .append(&mut observed.admission.admissions);
                    observed.admission.admissions = equations.admissions;
                    observed.admission.base_logical_root = equations.base_logical_root;
                }
                (observed.admission, observed.traces)
            }
            PrivateCommand::Parsed(parsed) => {
                let checked = match staged.private.admit_scoped_command_syntax_with_base(
                    source,
                    *parsed,
                    options,
                    limits,
                    scope,
                    Some(source_base),
                )? {
                    Outcome::Complete(checked) => checked,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                (checked, Vec::new())
            }
        };
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/private-equations",
            )));
        }
        if !staged.admissions.is_empty() {
            staged.admissions.append(&mut checked.admissions);
            checked.admissions = staged.admissions;
            checked.base_logical_root = private.deferred_root(options);
            match self.commit_public(
                staged.public,
                checked.engine.environment(),
                staged.declarations,
                options,
            )? {
                Outcome::Complete(()) => {}
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        }
        Ok(Outcome::Complete(PrivateSourceAdmission {
            engine: checked.engine.clone(),
            admission: checked,
            traces,
        }))
    }

    /// Check and atomically publish a source command in its appropriate worlds.
    /// The returned admission retains the proof's ordinary council evidence;
    /// only this receipt's export journal substitutes its safe signature.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn admit_command(
        &mut self,
        private: &Engine,
        source: &[u8],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        public_scope: &fln_elab::source::scope::SourceScope,
        private_scope: &fln_elab::source::scope::SourceScope,
        source_base: &Environment,
    ) -> Result<Outcome<(Engine, DeclarationBatchAdmission)>, EngineExecutionError> {
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/public-command",
            )));
        }
        self.admit_command_parsed(
            private,
            source,
            crate::source_records::parse_scoped_command(source)?,
            options,
            limits,
            public_scope,
            private_scope,
            source_base,
            crate::source_records::may_name_equation_theorems(source),
        )
    }

    /// Publish the expanded command through the ordinary separate public-type
    /// and private-implementation checks. No source reparse may replace its tree.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn admit_command_syntax(
        &mut self,
        private: &Engine,
        source: &[u8],
        parsed: ScopedCommandSyntax,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        public_scope: &fln_elab::source::scope::SourceScope,
        private_scope: &fln_elab::source::scope::SourceScope,
        source_base: &Environment,
    ) -> Result<Outcome<(Engine, DeclarationBatchAdmission)>, EngineExecutionError> {
        self.admit_command_parsed(
            private,
            source,
            parsed,
            options,
            limits,
            public_scope,
            private_scope,
            source_base,
            true,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn admit_command_parsed(
        &mut self,
        private: &Engine,
        source: &[u8],
        parsed: ScopedCommandSyntax,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        public_scope: &fln_elab::source::scope::SourceScope,
        private_scope: &fln_elab::source::scope::SourceScope,
        source_base: &Environment,
        discover_equations: bool,
    ) -> Result<Outcome<(Engine, DeclarationBatchAdmission)>, EngineExecutionError> {
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/public-command",
            )));
        }
        // The ordinary text path retains its cheap lexical prefilter. Expanded
        // syntax always participates: a macro can introduce an equation name.
        let syntaxes = if discover_equations {
            parsed.syntaxes()
        } else {
            Vec::new()
        };
        let mut equations = match self.stage_command_equations(
            private,
            &syntaxes,
            options,
            limits,
            private_scope,
            None,
        )? {
            Outcome::Complete(equations) => equations,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let deriving = match deriving::prepare(
            &parsed,
            &equations.private,
            limits,
            (public_scope, private_scope),
        )? {
            Outcome::Complete(deriving) => deriving,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if let Some(plan) = deriving {
            return self.admit_deriving_plan(
                source,
                plan,
                equations,
                private,
                (options, limits),
                (public_scope, private_scope),
            );
        }
        // Private and hidden-body definitions (such as `let rec` helpers or
        // non-exposed `public def`s) are absent from `equations.public`, so
        // `stage_command_equations` skips them. Realize their equation theorems
        // in `equations.private` so public theorem proofs and hidden/private
        // bodies can rewrite with them without leaking them into `public`.
        let private_equations = if syntaxes.is_empty() {
            None
        } else {
            match equations.private.realize_equation_theorems(
                &syntaxes,
                private_scope,
                options,
                limits,
                Some(source_base),
            )? {
                Outcome::Complete(batch) => batch,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        if let Some(batch) = &private_equations {
            equations.private = batch.engine.clone();
        }
        let mut staged = match equations.private.admit_public_scoped_command_syntax(
            &equations.public,
            source,
            parsed,
            options,
            limits,
            public_scope,
            private_scope,
        )? {
            Outcome::Complete(staged) => staged,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut declarations = equations.declarations;
        declarations.extend(
            staged
                .public
                .admissions
                .iter()
                .map(|row| row.declaration.clone()),
        );
        let Some(mut checked) = staged.private_implementation else {
            if !equations.admissions.is_empty() {
                equations.admissions.append(&mut staged.public.admissions);
                staged.public.admissions = equations.admissions;
                staged.public.base_logical_root = self.engine.deferred_root(options);
            }
            return Ok(
                match self.publish(
                    private,
                    staged.public.engine.clone(),
                    declarations,
                    public_scope,
                    options,
                )? {
                    Outcome::Complete(engine) => Outcome::Complete((engine, staged.public)),
                    Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
                    Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
                },
            );
        };
        match self.check_new_names(private, &staged.public.engine, public_scope)? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        let engine = if staged.metadata_complete {
            // Paired families validate and register their complete metadata
            // separately in both worlds. Replaying that suffix would duplicate
            // noncomputable/auxiliary tags. Both successors already descend from
            // the staged equation predecessors above.
            checked.engine.clone()
        } else {
            // The private successor already contains its checked body. Replay
            // only metadata, never its same-name public axiom, so ordinary
            // hidden bodies retain public priorities and reducibility.
            let metadata = replay::Export::capture(
                &self.module,
                equations.public.environment(),
                staged.public.engine.environment(),
                Vec::new(),
                self.meter,
            )
            .map_err(execution_error)?;
            match metadata
                .replay(
                    checked.engine.clone(),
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
            }
        };
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/public-proof",
            )));
        }
        checked.engine = engine.clone();
        checked.result_logical_root = engine.deferred_root(options);
        checked.local_instance = staged.public.local_instance;
        checked.local_symm = staged.public.local_symm;
        checked.local_ext = staged.public.local_ext;
        checked.local_custom_eliminators = staged.public.local_custom_eliminators;
        checked.local_named_simp = staged.public.local_named_simp;
        checked.local_simp = staged.public.local_simp;
        for item in staged.public.congr_theorems {
            if !checked.congr_theorems.contains(&item) {
                checked.congr_theorems.push(item);
            }
        }
        if !equations.admissions.is_empty() || private_equations.is_some() {
            let mut prefix = equations.admissions;
            if let Some(mut priv_eqs) = private_equations {
                prefix.append(&mut priv_eqs.admissions);
            }
            prefix.append(&mut checked.admissions);
            checked.admissions = prefix;
            checked.base_logical_root = private.deferred_root(options);
        }
        Ok(self
            .commit_public(
                staged.public.engine,
                engine.environment(),
                declarations,
                options,
            )?
            .map_complete(|()| (engine, checked)))
    }

    fn check_new_names(
        &mut self,
        private: &Engine,
        next: &Engine,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        for (name, _) in next
            .environment()
            .constants_added_since(self.engine.environment())
        {
            self.meter.work(1).map_err(execution_error)?;
            if self
                .cancellation
                .is_some_and(CancellationProbe::is_cancelled)
            {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-module/public-name",
                )));
            }
            scope
                .check_public_name(name, private.environment())
                .map_err(DefinitionFrontendError::Elaborate)
                .map_err(EngineExecutionError::Frontend)?;
        }
        Ok(Outcome::Complete(()))
    }

    /// Publish the public subset of an already staged global default attribute.
    /// The private journal keeps its complete source order; replaying the public
    /// subset into it would duplicate registrations and change equal priorities.
    pub(crate) fn publish_default_attributes(
        &mut self,
        private: &Engine,
        next_private: Environment,
    ) -> Result<Outcome<Engine>, EngineExecutionError> {
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/default-attributes",
            )));
        }
        let remaining = self.meter.limits.max_work.saturating_sub(self.meter.work);
        let registrations = fln_elab::instances::defaults::registrations(
            private.environment(),
            &next_private,
            remaining,
        )
        .map_err(|error| {
            execution_error(match error {
                fln_elab::instances::InstanceRegistryError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "module work",
                        limit: self.meter.limits.max_work,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: self.module.clone(),
                    extension: fln_elab::instances::defaults::journal_name(),
                    reason: "default attributes must extend the checked predecessor journal",
                },
            })
        })?;
        self.meter
            .work(registrations.work)
            .map_err(execution_error)?;
        self.meter
            .bytes(registrations.bytes_examined)
            .map_err(execution_error)?;
        let mut next_public = self.engine.clone();
        for registration in registrations.entries {
            self.meter.work(1).map_err(execution_error)?;
            if self
                .cancellation
                .is_some_and(CancellationProbe::is_cancelled)
            {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-module/default-attributes",
                )));
            }
            let candidate = &registration.candidate;
            if next_public.environment().contains(&candidate.declaration) {
                next_public.environment = fln_elab::instances::defaults::register(
                    next_public.environment(),
                    &candidate.declaration,
                    candidate.priority,
                )
                .map_err(|error| {
                    EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                        fln_elab::NatDefinitionElabError::Inference(
                            fln_elab::source::SourceInferenceError::InstanceRegistry(error),
                        ),
                    ))
                })?;
            }
        }
        replay::Export::capture(
            &self.module,
            self.engine.environment(),
            next_public.environment(),
            Vec::new(),
            self.meter,
        )
        .map_err(execution_error)?;
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/default-attributes",
            )));
        }
        let mut next = private.clone();
        next.environment = next_private;
        self.engine = next_public;
        Ok(Outcome::Complete(next))
    }

    /// Keep compiled trigger groups in source order in both checked worlds.
    /// The native journal is replayable in memory; pinned artifact emission
    /// remains explicitly refused by the separate codec support whitelist.
    pub(crate) fn publish_grind_patterns(
        &mut self,
        private: &Engine,
        next_private: Environment,
        next_public: Environment,
    ) -> Result<Outcome<Engine>, EngineExecutionError> {
        let cancelled =
            || Outcome::Inconclusive(Inconclusive::cancelled("source-module/grind-patterns"));
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(cancelled());
        }
        let journal = fln_elab::grind_patterns::journal_name();
        for environment in [
            private.environment(),
            &next_private,
            self.engine.environment(),
            &next_public,
        ] {
            if let Some(extension) = environment.extension(&journal) {
                self.meter.work(extension.len()).map_err(execution_error)?;
                for entry in extension.entries() {
                    self.meter
                        .bytes(entry.payload.len())
                        .map_err(execution_error)?;
                }
            }
        }
        let invalid = || {
            execution_error(SourceModuleCheckError::Extension {
                module: self.module.clone(),
                extension: journal.clone(),
                reason: "grind patterns require checked chronological journals",
            })
        };
        let work_limit = self.meter.limits.max_work;
        let registry_error = |error| match fln_elab::source::grind_patterns::registry_error(error) {
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::ResourceLimit,
            ) => execution_error(SourceModuleCheckError::Limit {
                resource: "module work",
                limit: work_limit,
            }),
            _ => invalid(),
        };
        let rows = |environment: &Environment| {
            fln_elab::grind_patterns::Rows::read(environment).map_err(registry_error)
        };
        let (before, after) = (rows(private.environment())?, rows(&next_private)?);
        let (public_before, public_after) = (rows(self.engine.environment())?, rows(&next_public)?);
        let mut exported = after.after(&before).ok_or_else(invalid)?;
        exported.retain(|row| self.engine.environment().contains(&row.declaration));
        if public_after.after(&public_before).ok_or_else(invalid)? != exported {
            return Err(invalid());
        }
        replay::Export::capture(
            &self.module,
            self.engine.environment(),
            &next_public,
            Vec::new(),
            self.meter,
        )
        .map_err(execution_error)?;
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(cancelled());
        }
        let mut next = private.clone();
        next.environment = next_private;
        self.engine.environment = next_public;
        Ok(Outcome::Complete(next))
    }

    /// Preserve the private command's exact insertion order while exporting its
    /// public subset. Replaying that subset into the private journal would add
    /// synthetic duplicate rows and move local activation boundaries.
    pub(crate) fn publish_symm_attributes(
        &mut self,
        private: &Engine,
        next_private: Environment,
        next_public: Environment,
    ) -> Result<Outcome<Engine>, EngineExecutionError> {
        let cancelled =
            || Outcome::Inconclusive(Inconclusive::cancelled("source-module/symm-attributes"));
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(cancelled());
        }
        let journal = fln_elab::symm::journal_name();
        // Charge before decoding; all four snapshots are bounded journals, and
        // each prefix validation must account for the rows and bytes it reads.
        for environment in [
            private.environment(),
            &next_private,
            self.engine.environment(),
            &next_public,
        ] {
            if let Some(extension) = environment.extension(&journal) {
                self.meter.work(extension.len()).map_err(execution_error)?;
                for entry in extension.entries() {
                    self.meter
                        .bytes(entry.payload.len())
                        .map_err(execution_error)?;
                }
            }
        }
        let registry_error = |error| {
            execution_error(match error {
                fln_elab::symm::SymmRegistryError::Limit => SourceModuleCheckError::Limit {
                    resource: "module work",
                    limit: self.meter.limits.max_work,
                },
                _ => SourceModuleCheckError::Extension {
                    module: self.module.clone(),
                    extension: journal.clone(),
                    reason: "symmetry attributes require checked chronological journals",
                },
            })
        };
        let before = fln_elab::symm::read(private.environment()).map_err(registry_error)?;
        let after = fln_elab::symm::read(&next_private).map_err(registry_error)?;
        let public_before =
            fln_elab::symm::read(self.engine.environment()).map_err(registry_error)?;
        let public_after = fln_elab::symm::read(&next_public).map_err(registry_error)?;
        if !after.starts_with(&before) || !public_after.starts_with(&public_before) {
            return Err(registry_error(fln_elab::symm::SymmRegistryError::Malformed));
        }
        let exported: Vec<_> = after[before.len()..]
            .iter()
            .filter(|entry| self.engine.environment().contains(&entry.lemma.declaration))
            .cloned()
            .collect();
        if public_after[public_before.len()..] != exported {
            return Err(registry_error(fln_elab::symm::SymmRegistryError::Malformed));
        }
        replay::Export::capture(
            &self.module,
            self.engine.environment(),
            &next_public,
            Vec::new(),
            self.meter,
        )
        .map_err(execution_error)?;
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(cancelled());
        }
        let mut next = private.clone();
        next.environment = next_private;
        self.engine.environment = next_public;
        Ok(Outcome::Complete(next))
    }

    /// Preserve the private command's exact insertion order for extensionality
    /// registrations while exporting only the public subset.
    pub(crate) fn publish_ext_attributes(
        &mut self,
        private: &Engine,
        next_private: Environment,
        next_public: Environment,
    ) -> Result<Outcome<Engine>, EngineExecutionError> {
        let cancelled =
            || Outcome::Inconclusive(Inconclusive::cancelled("source-module/ext-attributes"));
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(cancelled());
        }
        let journal = fln_elab::ext::journal_name();
        for environment in [
            private.environment(),
            &next_private,
            self.engine.environment(),
            &next_public,
        ] {
            if let Some(extension) = environment.extension(&journal) {
                self.meter.work(extension.len()).map_err(execution_error)?;
                for entry in extension.entries() {
                    self.meter
                        .bytes(entry.payload.len())
                        .map_err(execution_error)?;
                }
            }
        }
        let registry_error = |error| {
            execution_error(match error {
                fln_elab::ext::ExtRegistryError::Limit => SourceModuleCheckError::Limit {
                    resource: "module work",
                    limit: self.meter.limits.max_work,
                },
                _ => SourceModuleCheckError::Extension {
                    module: self.module.clone(),
                    extension: journal.clone(),
                    reason: "extensionality attributes require checked chronological journals",
                },
            })
        };
        let before = fln_elab::ext::read(private.environment()).map_err(registry_error)?;
        let after = fln_elab::ext::read(&next_private).map_err(registry_error)?;
        let public_before =
            fln_elab::ext::read(self.engine.environment()).map_err(registry_error)?;
        let public_after = fln_elab::ext::read(&next_public).map_err(registry_error)?;
        if !after.starts_with(&before) || !public_after.starts_with(&public_before) {
            return Err(registry_error(fln_elab::ext::ExtRegistryError::Malformed));
        }
        let exported: Vec<_> = after[before.len()..]
            .iter()
            .filter(|entry| self.engine.environment().contains(&entry.lemma.declaration))
            .cloned()
            .collect();
        if public_after[public_before.len()..] != exported {
            return Err(registry_error(fln_elab::ext::ExtRegistryError::Malformed));
        }
        replay::Export::capture(
            &self.module,
            self.engine.environment(),
            &next_public,
            Vec::new(),
            self.meter,
        )
        .map_err(execution_error)?;
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(cancelled());
        }
        let mut next = private.clone();
        next.environment = next_private;
        self.engine.environment = next_public;
        Ok(Outcome::Complete(next))
    }

    /// Preserve the private command's exact insertion order for custom eliminators
    /// and `elab_as_elim` tags while exporting only the public subset.
    pub(crate) fn publish_custom_eliminator_attributes(
        &mut self,
        private: &Engine,
        next_private: Environment,
        next_public: Environment,
    ) -> Result<Outcome<Engine>, EngineExecutionError> {
        let cancelled = || {
            Outcome::Inconclusive(Inconclusive::cancelled(
                "source-module/custom-eliminator-attributes",
            ))
        };
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(cancelled());
        }
        let custom_journal = fln_elab::custom_eliminators::journal_name();
        let elab_journal =
            fln_elab::eliminator_tags::journal_name(fln_elab::eliminator_tags::TagKind::ElabAsElim);
        for journal in [&custom_journal, &elab_journal] {
            for environment in [
                private.environment(),
                &next_private,
                self.engine.environment(),
                &next_public,
            ] {
                if let Some(extension) = environment.extension(journal) {
                    self.meter.work(extension.len()).map_err(execution_error)?;
                    for entry in extension.entries() {
                        self.meter
                            .bytes(entry.payload.len())
                            .map_err(execution_error)?;
                    }
                }
            }
        }
        let custom_error = |error| {
            execution_error(match error {
                fln_elab::custom_eliminators::CustomEliminatorError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "module work",
                        limit: self.meter.limits.max_work,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: self.module.clone(),
                    extension: custom_journal.clone(),
                    reason: "custom eliminator attributes require checked chronological journals",
                },
            })
        };
        let before =
            fln_elab::custom_eliminators::read(private.environment()).map_err(custom_error)?;
        let after = fln_elab::custom_eliminators::read(&next_private).map_err(custom_error)?;
        let public_before =
            fln_elab::custom_eliminators::read(self.engine.environment()).map_err(custom_error)?;
        let public_after =
            fln_elab::custom_eliminators::read(&next_public).map_err(custom_error)?;
        if !after.starts_with(&before) || !public_after.starts_with(&public_before) {
            return Err(custom_error(
                fln_elab::custom_eliminators::CustomEliminatorError::Malformed,
            ));
        }
        let exported: Vec<_> = after[before.len()..]
            .iter()
            .filter(|entry| {
                self.engine
                    .environment()
                    .contains(&entry.eliminator.elim_name)
            })
            .cloned()
            .collect();
        if public_after[public_before.len()..] != exported {
            return Err(custom_error(
                fln_elab::custom_eliminators::CustomEliminatorError::Malformed,
            ));
        }
        let elab_error = |error| {
            execution_error(match error {
                fln_elab::eliminator_tags::EliminatorTagError::Limit => {
                    SourceModuleCheckError::Limit {
                        resource: "module work",
                        limit: self.meter.limits.max_work,
                    }
                }
                _ => SourceModuleCheckError::Extension {
                    module: self.module.clone(),
                    extension: elab_journal.clone(),
                    reason: "elab_as_elim attributes require checked tag journals",
                },
            })
        };
        let elab_kind = fln_elab::eliminator_tags::TagKind::ElabAsElim;
        let elab_before = fln_elab::eliminator_tags::read(private.environment(), elab_kind)
            .map_err(elab_error)?;
        let elab_after =
            fln_elab::eliminator_tags::read(&next_private, elab_kind).map_err(elab_error)?;
        let elab_pub_before = fln_elab::eliminator_tags::read(self.engine.environment(), elab_kind)
            .map_err(elab_error)?;
        let elab_pub_after =
            fln_elab::eliminator_tags::read(&next_public, elab_kind).map_err(elab_error)?;
        if !elab_before.is_subset(&elab_after) || !elab_pub_before.is_subset(&elab_pub_after) {
            return Err(elab_error(
                fln_elab::eliminator_tags::EliminatorTagError::Malformed,
            ));
        }
        let expected_public_added: std::collections::BTreeSet<_> = elab_after
            .difference(&elab_before)
            .filter(|name| self.engine.environment().contains(name))
            .cloned()
            .collect();
        let actual_public_added: std::collections::BTreeSet<_> = elab_pub_after
            .difference(&elab_pub_before)
            .cloned()
            .collect();
        if actual_public_added != expected_public_added {
            return Err(elab_error(
                fln_elab::eliminator_tags::EliminatorTagError::Malformed,
            ));
        }
        replay::Export::capture(
            &self.module,
            self.engine.environment(),
            &next_public,
            Vec::new(),
            self.meter,
        )
        .map_err(execution_error)?;
        if self
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Ok(cancelled());
        }
        let mut next = private.clone();
        next.environment = next_private;
        self.engine.environment = next_public;
        Ok(Outcome::Complete(next))
    }

    /// Publish one successfully checked public command in both worlds. A failure
    /// in name collision checking, replay or metadata leaves this receipt intact.
    pub(crate) fn publish(
        &mut self,
        private: &Engine,
        next: Engine,
        declarations: Vec<Declaration>,
        scope: &fln_elab::source::scope::SourceScope,
        options: &KVMap,
    ) -> Result<Outcome<Engine>, EngineExecutionError> {
        if !declarations.is_empty() {
            match self.check_new_names(private, &next, scope)? {
                Outcome::Complete(()) => {}
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        }
        let export = replay::Export::capture(
            &self.module,
            self.engine.environment(),
            next.environment(),
            declarations.clone(),
            self.meter,
        )
        .map_err(execution_error)?;
        let replayed = export
            .replay(
                private.clone(),
                &self.module,
                options,
                self.meter,
                self.cancellation,
            )
            .map_err(execution_error)?;
        let complete = match replayed {
            Outcome::Complete(engine) => engine,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        Ok(self
            .commit_public(next, complete.environment(), declarations, options)?
            .map_complete(|()| complete))
    }

    /// Mark `names`, which the command just checked declares, as `meta`: in the public world and
    /// its replay into the private one, or in the private world alone.
    pub(super) fn record_meta(
        &mut self,
        private: &Engine,
        names: &[Name],
        scope: &fln_elab::source::scope::SourceScope,
        options: &KVMap,
    ) -> Result<Outcome<Engine>, EngineExecutionError> {
        let (public, hidden): (Vec<_>, Vec<_>) = names
            .iter()
            .cloned()
            .partition(|name| self.engine.environment().contains(name));
        let mut next = private.clone();
        if !public.is_empty() {
            let mut tagged = self.engine.clone();
            tagged.environment = self.register_meta(tagged.environment(), &public)?;
            next = match self.publish(private, tagged, Vec::new(), scope, options)? {
                Outcome::Complete(engine) => engine,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        }
        if !hidden.is_empty() {
            next.environment = self.register_meta(next.environment(), &hidden)?;
        }
        Ok(Outcome::Complete(next))
    }

    fn register_meta(
        &mut self,
        environment: &Environment,
        names: &[Name],
    ) -> Result<Environment, EngineExecutionError> {
        let registered = phase::register_checked(
            environment,
            &self.module,
            names,
            self.meter.limits.max_work.saturating_sub(self.meter.work),
            self.meter
                .limits
                .max_extension_bytes
                .saturating_sub(self.meter.bytes),
        )?;
        self.meter.work(registered.work).map_err(execution_error)?;
        self.meter
            .bytes(registered.bytes)
            .map_err(execution_error)?;
        Ok(registered.environment)
    }

    /// Generated theorems can arrive alongside exposed definitions or whole
    /// inductive families. Like ordinary theorems, their proofs belong to the
    /// implementation even in an expose section (Lean/AddDecl.lean, addDeclCore).
    /// Recheck only the affected command against the public predecessor so
    /// later source, cache replay and artifact capture see the same interface.
    fn commit_public(
        &mut self,
        mut next: Engine,
        complete: &Environment,
        declarations: Vec<Declaration>,
        options: &KVMap,
    ) -> Result<Outcome<()>, EngineExecutionError> {
        use fln_elab::source::scope::simp;

        if !declarations
            .iter()
            .any(|d| matches!(d, Declaration::Thm(_)))
        {
            self.engine = next;
            self.declarations.extend(declarations);
            return Ok(Outcome::Complete(()));
        }
        let mut export = replay::Export::capture(
            &self.module,
            self.engine.environment(),
            next.environment(),
            declarations,
            self.meter,
        )
        .map_err(execution_error)?;
        let mut exposed = std::collections::BTreeSet::new();
        for (descriptor, entries) in export.journal_suffixes() {
            if simp::export::supports(descriptor) || simp::named::supports(descriptor) {
                for entry in entries {
                    let proofs =
                        simp::export::exposed_proofs(descriptor, entry).map_err(|error| {
                            EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                                fln_elab::NatDefinitionElabError::Inference(
                                    fln_elab::source::SourceInferenceError::SimpSet(error),
                                ),
                            ))
                        })?;
                    self.meter.work(proofs.len()).map_err(execution_error)?;
                    exposed.extend(proofs);
                }
            }
        }
        let mut projected = false;
        for declaration in &mut export.declarations {
            let Declaration::Thm(proof) = declaration else {
                continue;
            };
            if !matches!(complete.find(&proof.base.name), Some(ConstantInfo::Thm(checked)) if checked == proof)
            {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "a projected theorem requires its exact checked implementation",
                });
            }
            // Equations are realized in the public predecessor and can be
            // requested again by a subsequent simp command. It compares the
            // checked proof itself, even when the first request was private.
            if exposed.contains(&proof.base.name)
                || fln_elab::source::equation_theorems::target(next.environment(), &proof.base.name)
                    .is_some()
            {
                continue;
            }
            *declaration = Declaration::Axiom(fln_env::constants::AxiomVal {
                base: proof.base.clone(),
                is_unsafe: false,
            });
            projected = true;
        }
        if projected {
            next = match export
                .replay(
                    self.engine.clone(),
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
        }
        self.engine = next;
        self.declarations.extend(export.declarations);
        Ok(Outcome::Complete(()))
    }

    /// Return the environment used for the export, including journals added
    /// during finalization. Its logical root is the one replay must reproduce.
    pub(super) fn finish(
        mut self,
        private: &Environment,
    ) -> Result<(replay::Export, Environment), SourceModuleCheckError> {
        use fln_elab::original_const_kinds::{OriginalConstKind, OriginalConstKindEntry};

        let mut original_kinds = Vec::new();
        for declaration in &self.declarations {
            let Declaration::Axiom(signature) = declaration else {
                continue;
            };
            let Some(implementation) = private.find(&signature.base.name) else {
                continue;
            };
            let kind = match implementation {
                ConstantInfo::Defn(_) => OriginalConstKind::Defn,
                ConstantInfo::Thm(_) => OriginalConstKind::Thm,
                ConstantInfo::Opaque(_) => OriginalConstKind::Opaque,
                _ => continue,
            };
            original_kinds.push(OriginalConstKindEntry {
                declaration: signature.base.name.clone(),
                kind,
                axioms: None,
            });
        }
        if !original_kinds.is_empty() {
            let erased: Vec<_> = original_kinds
                .iter()
                .map(|entry| entry.declaration.clone())
                .collect();
            let lists = axioms_behind(&self.module, private, &erased, self.meter.limits)?;
            for (entry, axioms) in original_kinds.iter_mut().zip(lists) {
                entry.axioms = Some(axioms);
            }
            self.engine.environment = fln_elab::original_const_kinds::register_module(
                self.engine.environment(),
                &original_kinds,
            )
            .map_err(|_| SourceModuleCheckError::Extension {
                module: self.module.clone(),
                extension: fln_elab::original_const_kinds::journal_name(),
                reason: "original-const-kind journal registration failed",
            })?;
        }
        let export = replay::Export::capture(
            &self.module,
            &self.initial,
            self.engine.environment(),
            self.declarations,
            self.meter,
        )?;
        Ok((export, self.engine.environment))
    }
}

/// The axioms that each of these declarations depends on, found where the proofs are. The walk
/// goes on into the import world, which the limits of a module do not charge.
pub(super) fn axioms_behind(
    module: &Name,
    private: &Environment,
    declarations: &[Name],
    limits: SourceModuleCheckLimits,
) -> Result<Vec<std::sync::Arc<[Name]>>, SourceModuleCheckError> {
    let erased =
        crate::axioms::Erased::read(private).map_err(|_| SourceModuleCheckError::Extension {
            module: module.clone(),
            extension: fln_elab::original_const_kinds::journal_name(),
            reason: "the original kinds of the imports cannot be read",
        })?;
    let mut meter = Meter::for_imports(limits);
    crate::axioms::collect_each(
        declarations,
        |name| private.find(name),
        |name| erased.axioms(name),
        |amount| meter.work(amount),
    )
}

/// Build the module's exported import world independently of the private world.
/// The mixed source/artifact order is retained, including instance precedence.
pub(super) fn imports(
    request: &mut contexts::ImportReplay<'_>,
    local_declarations: Option<contexts::LocalDeclarations<'_>>,
    index: usize,
    meter: &mut Meter,
) -> Result<Outcome<(Engine, usize)>, SourceModuleCheckError> {
    let contexts = request.contexts;
    let modules = request.modules;
    let plan = request.plan;
    let cancellation = request.cancellation;
    let steps = match contexts {
        Some(contexts) => contexts.public_order(index, plan, modules, meter)?,
        None => contexts::source_order(index, plan, modules, meter, true)?,
    };
    let ready = match contexts {
        Some(contexts) => contexts.ready_world(&steps, request.options, meter, cancellation)?,
        None => None,
    };
    match ready {
        Some(Outcome::Complete(engine)) => {
            return Ok(
                contexts::finish_imports(engine, request, index, true, meter)?
                    .map_complete(|engine| (engine, 0)),
            );
        }
        Some(Outcome::Inconclusive(reason)) => return Ok(Outcome::Inconclusive(reason)),
        Some(Outcome::InternalFault(fault)) => return Ok(Outcome::InternalFault(fault)),
        None => {}
    }
    let external = match contexts {
        Some(contexts) => contexts.external_part(&steps, request.options, meter, cancellation)?,
        None => Outcome::Complete(None),
    };
    let external = match external.non_answer_for() {
        Ok(stopped) => return Ok(stopped),
        Err(external) => external,
    };
    let base = match (&external, contexts) {
        (Some(external), _) => external.engine.clone(),
        (None, Some(contexts)) => match contexts.project_public(
            &steps,
            request.options,
            meter,
            cancellation,
            local_declarations,
        )? {
            Outcome::Complete(engine) => engine,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        },
        (None, None) => request.base.clone(),
    };
    let (mut engine, replayed_declarations) =
        match request.declarations(base, &steps, false, meter)? {
            Outcome::Complete(result) => result,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
    let replayed = request.metadata(engine, &steps, external.as_ref(), meter)?;
    engine = match replayed.non_answer_for() {
        Ok(stopped) => return Ok(stopped),
        Err(engine) => engine,
    };
    engine = match contexts::finish_imports(engine, request, index, true, meter)? {
        Outcome::Complete(engine) => engine,
        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
    };
    Ok(Outcome::Complete((engine, replayed_declarations)))
}

fn execution_error(error: SourceModuleCheckError) -> EngineExecutionError {
    match error {
        SourceModuleCheckError::Replay { error, .. } => *error,
        SourceModuleCheckError::Source { error, .. } => error.into_execution_error(),
        SourceModuleCheckError::Limit { resource, limit } => {
            EngineExecutionError::SourceScopeLimit { resource, limit }
        }
        SourceModuleCheckError::Extension { reason, .. } => {
            EngineExecutionError::NotImplemented { feature: reason }
        }
        other => EngineExecutionError::ScopeTransition {
            message: other.to_string(),
        },
    }
}
