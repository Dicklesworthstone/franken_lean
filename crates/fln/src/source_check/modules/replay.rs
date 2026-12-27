use super::*;
use fln_env::extensions::{ExtensionDescriptor, MergeSemantics, PayloadProvenance};
use std::sync::Arc;

struct ExtensionSuffix {
    descriptor: ExtensionDescriptor,
    entries: Vec<Arc<[u8]>>,
}

/// A reused declaration still consumes one unit before polling the caller.
pub(super) fn declaration_checkpoint(
    meter: &mut Meter,
    cancellation: Option<&dyn CancellationProbe>,
) -> Result<Option<Inconclusive>, SourceModuleCheckError> {
    meter.work(1)?;
    Ok(cancellation
        .is_some_and(CancellationProbe::is_cancelled)
        .then(|| Inconclusive::cancelled("source-modules/replay-declaration")))
}

/// Only this module's successful ordinary source checker can construct an export.
/// No public API accepts a caller-authored declaration or metadata inventory here.
pub(super) struct Export {
    pub(super) declarations: Vec<Declaration>,
    extensions: Vec<ExtensionSuffix>,
    private: Option<Box<Export>>,
    source_import: bool,
}
fn extension_error(
    module: &Name,
    extension: &Name,
    reason: &'static str,
) -> SourceModuleCheckError {
    SourceModuleCheckError::Extension {
        module: module.clone(),
        extension: extension.clone(),
        reason,
    }
}
pub(super) fn supports_artifact_extension(descriptor: &ExtensionDescriptor) -> bool {
    super::phase::supports(descriptor)
        || fln_elab::instances::export::supports(descriptor)
        || fln_elab::instances::defaults::supports(descriptor)
        || fln_elab::aliases::export::supports(descriptor)
        || fln_elab::namespaces::supports(descriptor)
        || fln_elab::protected_names::supports(descriptor)
        || fln_elab::aux_recursors::supports(descriptor)
        || fln_elab::aux_recursors::supports_no_confusion(descriptor)
        || fln_elab::noncomputable::supports(descriptor)
        || fln_elab::original_const_kinds::supports(descriptor)
        || fln_elab::unbox::supports(descriptor)
        || fln_elab::never_extract::supports(descriptor)
        || fln_elab::coe_decl::supports(descriptor)
        || fln_elab::externs::tagged_return::supports(descriptor)
        || fln_elab::computed_fields::supports(descriptor)
        || fln_elab::computed_fields::tags::supports(descriptor)
        || fln_elab::match_pattern::supports(descriptor)
        || fln_elab::symm::supports(descriptor)
        || fln_elab::ext::supports(descriptor)
        || fln_elab::congr::supports(descriptor)
        || fln_elab::custom_eliminators::supports(descriptor)
        || fln_elab::grind_patterns::supports(descriptor)
        || fln_elab::eliminator_tags::supports(
            fln_elab::eliminator_tags::TagKind::ElabAsElim,
            descriptor,
        )
        || fln_elab::eliminator_tags::supports(
            fln_elab::eliminator_tags::TagKind::SparseCasesOn,
            descriptor,
        )
        || fln_elab::delaborator_tags::supports_source(descriptor)
        || fln_elab::source::scope::simp::export::supports(descriptor)
        || fln_elab::source::scope::simp::named::supports(descriptor)
        || fln_elab::source::scope::simp::defeq::supports(descriptor)
        || fln_elab::source::scope::simp::equations::supports(descriptor)
        || fln_elab::reducibility::export::supports(descriptor)
        || fln_elab::csimp::supports(descriptor)
        || fln_elab::csimp::supports_imported(descriptor)
        || fln_elab::macro_inline::supports(descriptor)
        || fln_elab::deprecations::supports(descriptor)
        || *descriptor == fln_elab::deprecations::syntax_descriptor()
        || fln_elab::implemented_by::supports(descriptor)
        || fln_elab::externs::supports(descriptor)
        || fln_elab::records::imported::export::supports(descriptor)
        || fln_elab::source::equation_theorems::journal::supports(descriptor)
        || fln_elab::source::matcher::journal::supports(descriptor)
}

impl Export {
    /// A module-system file has two independently checked views. Legacy roots
    /// import the private implementation, including its private journals; modern
    /// roots continue to use the exported interface. Both follow normal replay.
    pub(super) fn with_private(mut self, private: Self) -> Self {
        self.private = Some(Box::new(private));
        self
    }

    /// Source-file state and imported state differ for local simp erasures.
    /// Mark only completed source modules, preserving the raw journal for
    /// persisted re-admission and leaving mid-file and foreign replay intact.
    pub(super) fn for_source_imports(mut self) -> Self {
        let mut current = &mut self;
        loop {
            current.source_import = true;
            let Some(private) = &mut current.private else {
                break;
            };
            current = private;
        }
        self
    }

    pub(super) fn for_import(&self, private: bool) -> &Self {
        if private {
            self.private.as_deref().unwrap_or(self)
        } else {
            self
        }
    }

    /// Each journal this module appended to, with the rows it appended, in order.
    pub(super) fn journal_suffixes(
        &self,
    ) -> impl Iterator<Item = (&ExtensionDescriptor, &[Arc<[u8]>])> {
        self.extensions
            .iter()
            .map(|suffix| (&suffix.descriptor, suffix.entries.as_slice()))
    }

    /// Each journal this module's private world appended to, when separate from its public view.
    pub(super) fn private_journal_suffixes(
        &self,
    ) -> Option<impl Iterator<Item = (&ExtensionDescriptor, &[Arc<[u8]>])>> {
        self.private.as_deref().map(Self::journal_suffixes)
    }

    pub(super) fn require_artifact_support(
        &self,
        module: &Name,
    ) -> Result<(), SourceModuleCheckError> {
        for suffix in &self.extensions {
            if supports_artifact_extension(&suffix.descriptor) {
                continue;
            }
            let parsers = grammar::supports_artifact_journal(
                &suffix.descriptor,
                suffix.entries.iter().map(AsRef::as_ref),
            )
            .map_err(|error| SourceModuleCheckError::Source {
                module: module.clone(),
                error: SourceCheckError::Command {
                    file: 0,
                    command: 0,
                    offset: 0,
                    error: Box::new(error),
                },
            })?;
            if !parsers {
                return Err(extension_error(
                    module,
                    &suffix.descriptor.name,
                    "the pinned .olean writer cannot yet serialize this module's environment extension",
                ));
            }
        }
        if let Some(private) = &self.private {
            private.require_artifact_support(module)?;
        }
        Ok(())
    }

    pub(super) fn capture(
        module: &Name,
        base: &Environment,
        result: &Environment,
        declarations: Vec<Declaration>,
        meter: &mut Meter,
    ) -> Result<Self, SourceModuleCheckError> {
        meter.work(declarations.len())?;
        for (name, _) in base.extensions() {
            meter.work(1)?;
            if result.extension(name).is_none() {
                return Err(extension_error(
                    module,
                    name,
                    "source checking removed an imported extension",
                ));
            }
        }
        let mut extensions = Vec::new();
        for (name, state) in result.extensions() {
            meter.work(1)?;
            let prior = base.extension(name);
            let base_len = prior.map_or(0, |state| state.len());
            if let Some(prior) = prior {
                if std::ptr::eq(prior, state) {
                    continue;
                }
                if state.descriptor != prior.descriptor || state.len() < base_len {
                    return Err(extension_error(
                        module,
                        name,
                        "source checking replaced an imported extension",
                    ));
                }
                // Equality is the exact payload prefix, never a digest-only claim.
                // One allocation is one payload, and none of its bytes are read:
                // an imported entry the module left alone is checked by identity
                // and charged nothing, so a module over a large closure (`import
                // Init`) is not charged for metadata the import already admitted.
                if !state.shares_structural_prefix(prior) {
                    for (old, new) in prior.entries().zip(state.entries()) {
                        if Arc::ptr_eq(&old.payload, &new.payload) {
                            continue;
                        }
                        meter.work(1)?;
                        meter.bytes(old.payload.len())?;
                        meter.bytes(new.payload.len())?;
                        if old != new {
                            return Err(extension_error(
                                module,
                                name,
                                "source checking rewrote imported metadata",
                            ));
                        }
                    }
                }
            }
            if prior.is_some() && state.len() == base_len {
                continue;
            }
            if state.descriptor.merge != MergeSemantics::AppendOrdered
                || state.descriptor.provenance != PayloadProvenance::Understood
            {
                return Err(extension_error(
                    module,
                    name,
                    "extension is not native append-ordered import data",
                ));
            }
            let mut entries = Vec::new();
            for entry in state.entries_from(base_len) {
                meter.work(1)?;
                meter.bytes(entry.payload.len())?;
                entries.push(Arc::clone(&entry.payload));
            }
            extensions.push(ExtensionSuffix {
                descriptor: state.descriptor.clone(),
                entries,
            });
        }
        Ok(Self {
            declarations,
            extensions,
            private: None,
            source_import: false,
        })
    }

    pub(super) fn replay(
        &self,
        engine: Engine,
        module: &Name,
        options: &KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<Engine>, SourceModuleCheckError> {
        let engine = match self.replay_declarations(engine, module, options, meter, cancellation)? {
            Outcome::Complete(engine) => engine,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        self.replay_metadata(engine, module, meter, cancellation)
    }

    pub(super) fn replay_declarations(
        &self,
        engine: Engine,
        module: &Name,
        options: &KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<Engine>, SourceModuleCheckError> {
        if self.declarations.is_empty() {
            return Ok(Outcome::Complete(engine));
        }
        let mut admitted = engine.admitted();
        let is_draft = crate::look_ahead::draft::is_draft();
        for declaration in &self.declarations {
            if let Some(reason) = declaration_checkpoint(meter, cancellation)? {
                return Ok(Outcome::Inconclusive(reason));
            }
            // As for every other declaration of a draft ([`Engine::admit_declaration`]).
            if is_draft && let Some(assumed) = admitted.assume(declaration, options) {
                admitted = assumed.engine;
                continue;
            }
            admitted = match admitted
                .replay_declaration(declaration.clone(), options, meter.limits.source.admission)
                .map_err(|error| SourceModuleCheckError::Replay {
                    module: module.clone(),
                    error: Box::new(error.into()),
                })? {
                Outcome::Complete(successor) => successor,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
        }
        Ok(Outcome::Complete(engine.with_admitted(admitted)))
    }

    pub(super) fn replay_metadata(
        &self,
        mut engine: Engine,
        module: &Name,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<Engine>, SourceModuleCheckError> {
        for suffix in &self.extensions {
            meter.work(1)?;
            let name = &suffix.descriptor.name;
            match engine.environment.extension(name) {
                Some(existing) if existing.descriptor != suffix.descriptor => {
                    return Err(extension_error(
                        module,
                        name,
                        "import extension descriptor conflict",
                    ));
                }
                Some(_) => {}
                None => {
                    engine.environment = engine
                        .environment
                        .register_extension(suffix.descriptor.clone())
                        .map_err(|_| {
                            extension_error(module, name, "could not register imported extension")
                        })?;
                }
            }
            for entry in &suffix.entries {
                meter.work(1)?;
                meter.bytes(entry.len())?;
                if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                    return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                        "source-modules/replay-extension",
                    )));
                }
                if self.source_import
                    && fln_elab::source::scope::simp::export::supports(&suffix.descriptor)
                    && !fln_elab::source::scope::simp::export::persistent_source_entry(
                        &engine.environment,
                        entry,
                    )
                    .map_err(|_| {
                        extension_error(module, name, "invalid source simp export entry")
                    })?
                {
                    continue;
                }
                engine.environment = engine
                    .environment
                    .push_extension_entry(name, Arc::clone(entry))
                    .map_err(|_| {
                        extension_error(module, name, "could not replay imported extension")
                    })?;
            }
        }
        Ok(Outcome::Complete(engine))
    }
}
