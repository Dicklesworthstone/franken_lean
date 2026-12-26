//! Source effects follow successful ordinary admission. They are explicit
//! elaboration results, never guesses from a declaration's name or body.
use super::*;

fn has_source_reducibility(declaration: &Declaration, is_instance: bool) -> bool {
    matches!(declaration, Declaration::Defn(definition)
        if definition.hints == fln_env::constants::ReducibilityHints::Abbrev
            || (!is_instance && definition.safety != DefinitionSafety::Partial))
}

/// Record the checked source declaration's default before explicit attributes.
/// Source elaboration emits Abbrev hints only for an abbreviation; ordinary
/// definitions start semireducible. Data instances retain their separate
/// implicit-reducibility effect instead of acquiring an ordinary default.
/// An imported definition's hints alone must not authorize a consumer to infer
/// either status.
pub(crate) fn register_source_reducibility(
    engine: &mut Engine,
    declaration: &Declaration,
    is_instance: bool,
) -> Result<bool, EngineExecutionError> {
    if !has_source_reducibility(declaration, is_instance) {
        return Ok(false);
    }
    let Declaration::Defn(definition) = declaration else {
        unreachable!("source definition effects require a definition")
    };
    if !matches!(engine.environment().find(&definition.base.name),
        Some(ConstantInfo::Defn(checked)) if checked == definition)
    {
        return Err(EngineExecutionError::UnexpectedPublication {
            detail: "source reducibility effects require the exact admitted definition",
        });
    }
    let status = if definition.hints == fln_env::constants::ReducibilityHints::Abbrev {
        fln_elab::reducibility::Reducibility::Reducible
    } else {
        fln_elab::reducibility::Reducibility::Semireducible
    };
    engine.environment = set_reducibility(engine, &definition.base.name, status)?;
    if engine
        .environment()
        .extension(&fln_elab::csimp::journal_name())
        .is_some()
    {
        let mut references = BTreeSet::new();
        collect_constant_references(&definition.value, &mut references, &mut 0, usize::MAX)
            .map_err(|error| match error {
                ConstantReferenceCollectionError::PresentationLimit { observed, limit } => {
                    EngineExecutionError::SourceDependencyPresentationLimit { observed, limit }
                }
                ConstantReferenceCollectionError::AllocationFailure { requested } => {
                    EngineExecutionError::AllocationFailure {
                        resource: "csimp dependency worklist",
                        requested,
                    }
                }
            })?;
        engine.environment =
            fln_elab::csimp::bind_body(engine.environment(), &definition.base.name, &references)
                .map_err(|error| {
                    EngineExecutionError::Ingress(match error {
                        fln_elab::csimp::Error::Limit => IngressError::MetadataResourceExhausted {
                            kind: "csimp dependency journal",
                        },
                        _ => IngressError::UnsupportedNode {
                            kind: "invalid csimp dependency journal",
                        },
                    })
                })?;
    }
    Ok(true)
}

pub(crate) fn register_irreducible(
    engine: &mut Engine,
    declaration: &Declaration,
) -> Result<(), EngineExecutionError> {
    let Declaration::Defn(definition) = declaration else {
        return Err(EngineExecutionError::UnexpectedPublication {
            detail: "well-founded source lowering must produce a checked definition",
        });
    };
    if !matches!(engine.environment().find(&definition.base.name),
        Some(ConstantInfo::Defn(checked)) if checked == definition)
    {
        return Err(EngineExecutionError::UnexpectedPublication {
            detail: "source effects require the exact admitted definition",
        });
    }
    engine.environment = fln_elab::reducibility::register(
        engine.environment(),
        &definition.base.name,
        fln_elab::reducibility::Reducibility::Irreducible,
    )
    .map_err(|error| {
        EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
            fln_elab::NatDefinitionElabError::Inference(
                fln_elab::source::SourceInferenceError::Unification(Box::new(
                    fln_elab::constraint::unify::UnificationError::Reducibility(error),
                )),
            ),
        ))
    })?;
    Ok(())
}

/// Record a definition's equation information (`fln_elab::source::equation_theorems::journal`)
/// with the exact definition it was elaborated with.
pub(crate) fn record_equation_info(
    engine: &mut Engine,
    declaration: &Declaration,
    record: &fln_elab::source::equation_theorems::journal::Record,
) -> Result<(), EngineExecutionError> {
    let Declaration::Defn(definition) = declaration else {
        return Err(EngineExecutionError::UnexpectedPublication {
            detail: "equation information requires a checked definition",
        });
    };
    if definition.base.name != record.declaration
        || !matches!(engine.environment().find(&definition.base.name),
            Some(ConstantInfo::Defn(checked)) if checked == definition)
    {
        return Err(EngineExecutionError::UnexpectedPublication {
            detail: "equation information requires the exact admitted definition",
        });
    }
    engine.environment =
        fln_elab::source::equation_theorems::journal::push(engine.environment(), record).map_err(
            |error| EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(error)),
        )?;
    Ok(())
}

pub(crate) fn apply_admission_effects(
    admission: &mut DeclarationAdmission,
    is_instance: bool,
    irreducible: bool,
    equations: Option<&fln_elab::source::equation_theorems::journal::Record>,
    options: &KVMap,
) -> Result<(), EngineExecutionError> {
    if register_source_reducibility(&mut admission.engine, &admission.declaration, is_instance)? {
        admission.result_logical_root = admission.engine.deferred_root(options);
    }
    if irreducible {
        register_irreducible(&mut admission.engine, &admission.declaration)?;
        admission.result_logical_root = admission.engine.deferred_root(options);
    }
    if let Some(record) = equations {
        record_equation_info(&mut admission.engine, &admission.declaration, record)?;
        admission.result_logical_root = admission.engine.deferred_root(options);
    }
    Ok(())
}

pub(crate) fn apply_batch_effects(
    batch: &mut DeclarationBatchAdmission,
    is_instance: bool,
    irreducible: bool,
    equations: Option<&fln_elab::source::equation_theorems::journal::Record>,
    options: &KVMap,
) -> Result<(), EngineExecutionError> {
    if irreducible
        || equations.is_some()
        || batch
            .admissions
            .iter()
            .any(|admission| has_source_reducibility(&admission.declaration, is_instance))
    {
        let [admission] = batch.admissions.as_mut_slice() else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "a source definition effect requires one admitted declaration",
            });
        };
        apply_admission_effects(admission, is_instance, irreducible, equations, options)?;
        batch.engine = admission.engine.clone();
        batch.result_logical_root = admission.result_logical_root.clone();
    }
    Ok(())
}

pub(crate) fn apply_execution_effects(
    execution: &mut DefinitionExecution,
    is_instance: bool,
    irreducible: bool,
    equations: Option<&fln_elab::source::equation_theorems::journal::Record>,
    options: &KVMap,
) -> Result<(), EngineExecutionError> {
    if register_source_reducibility(&mut execution.engine, &execution.declaration, is_instance)? {
        execution.result_logical_root = execution.engine.deferred_root(options);
    }
    if irreducible {
        register_irreducible(&mut execution.engine, &execution.declaration)?;
        execution.result_logical_root = execution.engine.deferred_root(options);
    }
    if let Some(record) = equations {
        record_equation_info(&mut execution.engine, &execution.declaration, record)?;
        execution.result_logical_root = execution.engine.deferred_root(options);
    }
    Ok(())
}

impl Engine {
    /// Admit the matchers a definition's value (or `_sunfold`) applies, each through K1 and the
    /// independent checker, before the definition: the pin adds a matcher when its `match` is
    /// elaborated (`mkMatcherAuxDefinition`, vendored `Lean/Meta/Match/Match.lean:1094-1132`).
    /// Each new matcher is `[instance_reducible]` unless it is private, and its information is
    /// recorded (`fln_elab::source::matcher::journal`). `None` when there is nothing to admit.
    pub(crate) fn admit_matchers(
        &self,
        matchers: &[fln_elab::source::matcher::Matcher],
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Option<DeclarationBatchAdmission>>, EngineExecutionError> {
        self.admit_matchers_checked_before(matchers, options, limits, None)
    }

    /// [`Self::admit_matchers`], which publishes what `before` says both seats accept.
    pub(crate) fn admit_matchers_checked_before(
        &self,
        matchers: &[fln_elab::source::matcher::Matcher],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        before: Option<&fln_admission::snapshot::SnapshotAdmissions>,
    ) -> Result<Outcome<Option<DeclarationBatchAdmission>>, EngineExecutionError> {
        let mut declarations = Vec::new();
        for matcher in matchers {
            for sparse in &matcher.sparse_cases {
                declarations.push(Declaration::Defn(sparse.clone()));
            }
            if let Some(declaration) = &matcher.declaration {
                declarations.push(Declaration::Defn(declaration.clone()));
            }
        }
        if declarations.is_empty() {
            return Ok(Outcome::Complete(None));
        }
        let mut batch = match self
            .admit_declarations_checked_before(&declarations, options, limits, before)
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(batch) => batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let elaborate =
            |error| EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(error));
        for matcher in matchers {
            for sparse in &matcher.sparse_cases {
                if !matches!(batch.engine.environment().find(&sparse.base.name),
                    Some(ConstantInfo::Defn(checked)) if checked == sparse)
                {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "sparse casesOn information requires the exact admitted definition",
                    });
                }
                batch.engine.environment = set_reducibility(
                    &batch.engine,
                    &sparse.base.name,
                    fln_elab::reducibility::Reducibility::Reducible,
                )?;
                batch.engine.environment = fln_elab::eliminator_tags::register_module(
                    batch.engine.environment(),
                    fln_elab::eliminator_tags::TagKind::SparseCasesOn,
                    std::slice::from_ref(&sparse.base.name),
                )
                .map_err(|error| {
                    elaborate(fln_elab::NatDefinitionElabError::Inference(match error {
                        fln_elab::eliminator_tags::EliminatorTagError::Limit => {
                            fln_elab::source::SourceInferenceError::ResourceLimit
                        }
                        other => fln_elab::source::SourceInferenceError::EliminatorTags(other),
                    }))
                })?;
            }
            let Some(declaration) = &matcher.declaration else {
                continue;
            };
            if !matches!(batch.engine.environment().find(&declaration.base.name),
                Some(ConstantInfo::Defn(checked)) if checked == declaration)
            {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "matcher information requires the exact admitted matcher",
                });
            }
            let name = &declaration.base.name;
            let status = if fln_elab::source::scope::SourceScope::is_private_name(name) {
                // Lean's `mkMatcherAuxDefinition` (Match.lean:1111-1123) gives every matcher
                // kernel `.abbrev` hints but skips `setReducibilityStatus` for private ones,
                // leaving their Meta status `.semireducible` rather than `.reducible`.
                fln_elab::reducibility::Reducibility::Semireducible
            } else {
                fln_elab::reducibility::Reducibility::InstanceReducible
            };
            batch.engine.environment = set_reducibility(&batch.engine, name, status)?;
            batch.engine.environment =
                fln_elab::source::matcher::journal::push(batch.engine.environment(), &matcher.info)
                    .map_err(elaborate)?;
            if matcher.info.compile {
                batch.engine.environment = fln_elab::macro_inline::register_inline(
                    batch.engine.environment(),
                    &declaration.base.name,
                )
                .map_err(|error| {
                    EngineExecutionError::Ingress(match error {
                        fln_elab::macro_inline::MacroInlineError::Limit => {
                            IngressError::MetadataResourceExhausted {
                                kind: "native inline journal capacity",
                            }
                        }
                        _ => IngressError::UnsupportedNode {
                            kind: "invalid native inline journal",
                        },
                    })
                })?;
            }
        }
        batch.result_logical_root = batch.engine.deferred_root(options);
        if let Some(last) = batch.admissions.last_mut() {
            last.engine = batch.engine.clone();
            last.result_logical_root = batch.result_logical_root.clone();
        }
        Ok(Outcome::Complete(Some(batch)))
    }

    /// Admit elaborated auxiliary predecessor declarations (`_proof_*`, `_decide`,
    /// `<fn>._f` `brecOn` functionals, quotation helpers) through both checkers,
    /// recording `@[reducible]` on any admitted `ReducibilityHints::Abbrev` definition
    /// (matching `Lean/Elab/PreDefinition/Structural/Main.lean:106`).
    pub(crate) fn admit_source_auxiliaries(
        &self,
        declarations: &[Declaration],
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Result<Outcome<Option<DeclarationBatchAdmission>>, EngineExecutionError> {
        self.admit_source_auxiliaries_checked_before(declarations, options, limits, None)
    }

    /// [`Self::admit_source_auxiliaries`], which publishes what `before` says both seats accept.
    pub(crate) fn admit_source_auxiliaries_checked_before(
        &self,
        declarations: &[Declaration],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        before: Option<&fln_admission::snapshot::SnapshotAdmissions>,
    ) -> Result<Outcome<Option<DeclarationBatchAdmission>>, EngineExecutionError> {
        if declarations.is_empty() {
            return Ok(Outcome::Complete(None));
        }
        let mut batch = match self
            .admit_declarations_checked_before(declarations, options, limits, before)
            .map_err(EngineExecutionError::from)?
        {
            Outcome::Complete(batch) => batch,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut updated = false;
        for declaration in declarations {
            if let Declaration::Defn(definition) = declaration
                && definition.hints == fln_env::constants::ReducibilityHints::Abbrev
            {
                batch.engine.environment = set_reducibility(
                    &batch.engine,
                    &definition.base.name,
                    fln_elab::reducibility::Reducibility::Reducible,
                )?;
                updated = true;
            }
        }
        if updated {
            batch.result_logical_root = batch.engine.deferred_root(options);
            if let Some(last) = batch.admissions.last_mut() {
                last.engine = batch.engine.clone();
                last.result_logical_root = batch.result_logical_root.clone();
            }
        }
        Ok(Outcome::Complete(Some(batch)))
    }
}
