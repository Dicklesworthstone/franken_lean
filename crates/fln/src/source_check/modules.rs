//! Source libraries checked module-by-module, without compiling or executing code.
//!
//! Imports replay already elaborated declarations through both checking engines.
//! `SourceModuleSession` additionally retains exact, checked module snapshots and
//! invalidates their transitive consumers when source or import identities change.
use super::*;
use crate::SourceModuleInput;
use std::collections::BTreeMap;

pub(crate) mod artifacts;
mod base_image_cache;
mod cache;
mod contexts;
pub mod document;
pub mod execution;
mod graph;
pub mod imported;
mod imported_macros;
pub mod persisted;
pub(crate) mod phase;
mod replay;
pub mod reuse;
pub(crate) mod visibility;
pub use artifacts::{
    SourceModuleArtifact, SourceModuleBuild, SourceModuleBuildError, SourceModuleCompanions,
    SourceModuleIrError, SourceModuleIrLimits, empty_ir_sig_bytes,
};
pub(in crate::source_check) use cache::OriginPrefix;
pub use cache::{SourceModuleCacheLimits, SourceModuleSession, SourceModuleSessionCheck};
pub use fln_parse::command_scope::imports::{SourceHeader, parse_source_header};
pub use imported_macros::{
    SourceMacroModuleBuild, SourceMacroModuleCheck, SourceMacroProgramExecution,
    SourceModuleDeferredMacroInputs, SourceModuleMacroInputs,
};

/// Actual imported meta annotations, with their bounded receipt-reading cost.
/// Compiler declMeta closure is not a source-phase authority.
pub(crate) struct ImportedMetaAnnotations {
    pub names: std::collections::BTreeSet<Name>,
    pub work: usize,
    pub bytes: usize,
}

pub(crate) fn has_meta_annotations(environment: &Environment) -> bool {
    environment.extension(&phase::journal_name()).is_some()
}

pub(crate) fn imported_meta_annotations(
    environment: &Environment,
    max_work: usize,
    max_bytes: usize,
) -> Result<ImportedMetaAnnotations, EngineExecutionError> {
    let annotations = phase::read_metered(environment, max_work, max_bytes)?;
    Ok(ImportedMetaAnnotations {
        names: annotations.names,
        work: annotations.work,
        bytes: annotations.bytes,
    })
}

/// Keep import identities bound to their parsed visibility and phase modifiers.
/// Planning may prepend the implicit Init dependency, but never alter explicit
/// rows. The pin gives meta imports the same logical visibility as ordinary
/// imports; their separate IR phase is retained by `contexts::source_imports`.
pub fn validate_source_header(
    module: &Name,
    header: &SourceHeader,
) -> Result<(), SourceModuleCheckError> {
    let implicit = header.imports.len().checked_sub(header.import_specs.len());
    let explicit = match implicit {
        Some(0) => Some(header.imports.as_slice()),
        Some(1)
            if !header.prelude
                && header.imports.first() == Some(&Name::from_components(["Init"])) =>
        {
            Some(&header.imports[1..])
        }
        _ => None,
    };
    if !explicit.is_some_and(|imports| {
        imports
            .iter()
            .zip(&header.import_specs)
            .all(|(name, spec)| *name == spec.module)
    }) {
        return Err(SourceModuleCheckError::ImportContext {
            module: module.clone(),
            reason: "source import identities differ from their parsed modifier metadata",
        });
    }
    Ok(())
}

#[derive(Debug, Clone, Copy)]
pub struct SourceModuleCheckLimits {
    pub source: SourceCheckLimits,
    pub max_modules: usize,
    pub max_imports: usize,
    pub max_name_depth: usize,
    /// Work the checked modules cause: graph visits, their own declarations and journal
    /// entries, and the replay of their checked records. Building each module's import
    /// world is not charged: its import order, the projection and the declaration and
    /// metadata replay of the modules it imports (including modules checked earlier in the
    /// same invocation), and, when artifacts are captured, the imported `meta` annotations
    /// and the base and checked journals diffed to find the module's own rows. Import
    /// admission already bounded that data, as it bounds an imported journal entry a module
    /// leaves alone.
    pub max_work: usize,
    /// Aggregate bytes of the metadata the checked modules write, examined or copied while
    /// exporting and replaying it. Imported bytes are not charged, as for `max_work`.
    pub max_extension_bytes: usize,
}
impl SourceModuleCheckLimits {
    pub fn new(source: SourceCheckLimits) -> Self {
        Self {
            source,
            max_modules: 256,
            max_imports: 4096,
            max_name_depth: 128,
            max_work: 1_000_000,
            max_extension_bytes: 64 * 1024 * 1024,
        }
    }
}

/// Checked simp/instance attribute facts for a module's own admitted constants.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SourceModuleDeclarationFacts {
    pub simp_names: std::collections::BTreeSet<Name>,
    pub instance_names: std::collections::BTreeSet<Name>,
}

/// Extract simp and typeclass-instance flags for `entry_declarations` from a
/// checked environment without scanning unrelated imports into caller inventories.
pub fn entry_declaration_facts(
    environment: &Environment,
    entry_declarations: &[Name],
) -> SourceModuleDeclarationFacts {
    let mut facts = SourceModuleDeclarationFacts::default();
    if entry_declarations.is_empty() {
        return facts;
    }
    let owned: std::collections::BTreeSet<&Name> = entry_declarations.iter().collect();
    if let Ok(registry) = fln_elab::instances::InstanceRegistry::read_arc(environment) {
        for name in entry_declarations {
            if registry.is_instance(name) {
                facts.instance_names.insert(name.clone());
            }
        }
    }
    if let Ok(entries) = fln_elab::source::scope::simp::read(environment) {
        for entry in entries {
            if owned.contains(&entry.declaration) {
                facts.simp_names.insert(entry.declaration);
            }
        }
    }
    facts
}

/// Whether `name` carries Lean's module-private `_private.<module>.0` prefix.
pub fn is_private_declaration_name(name: &Name) -> bool {
    fln_elab::source::scope::SourceScope::is_private_name(name)
}

#[derive(Debug)]
pub struct SourceModuleCheck {
    pub checked: SourceFileCheck,
    pub module_order: Vec<Name>,
    /// Declarations actually replayed in this invocation, not cache-hit work.
    pub replayed_declarations: usize,
    /// Logical root of the entry module's imported environment immediately
    /// before checking the entry module itself (combining external `.olean`
    /// and local source imports).
    pub entry_imported_logical_root: LogicalRoot,
    /// Constant names admitted by the entry module itself (excluding all
    /// imported constants), in deterministic environment delta order.
    pub entry_declarations: Vec<Name>,
    /// For `module`-system files, the constant names exported by the entry
    /// module in its public interface; `None` for legacy files.
    pub entry_exported_declarations: Option<Vec<Name>>,
    /// The exact checked exported prefix for semantic observations inside a
    /// public declaration. Kept only by native module checking; callers cannot
    /// supply or replace this provenance with a filtered environment.
    pub(crate) public_environment: Option<Environment>,
    /// Lexical activation positions from that same exported journal, including
    /// namespace/open events before later registrations and restored sections.
    pub(crate) public_scope: Option<fln_elab::source::scope::SourceScope>,
}

#[derive(Debug)]
pub enum SourceModuleCheckError {
    EmptyInput,
    InvalidName(Name),
    DuplicateModule(Name),
    MissingModule {
        importer: Name,
        module: Name,
    },
    AmbientImport {
        module: Name,
        import: Name,
    },
    /// A `module` file directly imports a file that is not one.
    NonModuleImport {
        module: Name,
        import: Name,
        /// The start of the file's header, where the pin reports import errors.
        at: fln_parse::BytePos,
    },
    ImportContext {
        module: Name,
        reason: &'static str,
    },
    ImportDeclarations {
        module: Name,
        error: Box<OleanCheckError>,
    },
    Cycle(Name),
    UnreachableModule(Name),
    Limit {
        resource: &'static str,
        limit: usize,
    },
    Header {
        module: Name,
        error: DefinitionParseError,
    },
    Source {
        module: Name,
        error: SourceCheckError,
    },
    Replay {
        module: Name,
        error: Box<EngineExecutionError>,
    },
    Extension {
        module: Name,
        extension: Name,
        reason: &'static str,
    },
}
impl std::fmt::Display for SourceModuleCheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EmptyInput => write!(f, "source module checking requires an entry module"),
            Self::InvalidName(name) => write!(
                f,
                "invalid source module name `{}`",
                name.to_display_string()
            ),
            Self::DuplicateModule(name) => {
                write!(f, "duplicate source module `{}`", name.to_display_string())
            }
            Self::MissingModule { importer, module } => write!(
                f,
                "module `{}` requires missing module `{}`",
                importer.to_display_string(),
                module.to_display_string()
            ),
            Self::AmbientImport { module, import } => write!(
                f,
                "module `{}` does not import ambient module `{}`; artifact checking requires the exact declared import closure",
                module.to_display_string(),
                import.to_display_string()
            ),
            Self::NonModuleImport { import, .. } => write!(
                f,
                "cannot import non-`module` {} from `module`",
                import.to_display_string()
            ),
            Self::ImportContext { module, reason } => write!(
                f,
                "module `{}` import context: {reason}",
                module.to_display_string()
            ),
            Self::Cycle(name) => write!(
                f,
                "source import cycle through `{}`",
                name.to_display_string()
            ),
            Self::UnreachableModule(name) => write!(
                f,
                "source module `{}` is outside the entry import closure",
                name.to_display_string()
            ),
            Self::Limit { resource, limit } => {
                write!(f, "source module check exceeds {resource} limit {limit}")
            }
            Self::Header { module, error } => {
                write!(f, "module `{}` header: {error}", module.to_display_string())
            }
            Self::Source { module, error } => {
                write!(f, "module `{}`: {error}", module.to_display_string())
            }
            Self::ImportDeclarations { module, error } => write!(
                f,
                "checking exported import `{}`: {error}",
                module.to_display_string()
            ),
            Self::Replay { module, error } => write!(
                f,
                "importing checked module `{}`: {error}",
                module.to_display_string()
            ),
            Self::Extension {
                module,
                extension,
                reason,
            } => write!(
                f,
                "module `{}` extension `{}`: {reason}",
                module.to_display_string(),
                extension.to_display_string()
            ),
        }
    }
}
impl std::error::Error for SourceModuleCheckError {}
impl SourceModuleCheckError {
    pub fn disposition(&self) -> (&'static str, bool, u8) {
        match self {
            Self::Source { error, .. } => error.disposition(),
            Self::Replay { error, .. } => super::classify(error),
            Self::Header { error, .. } => super::classify_parse_error(error),
            Self::Limit { .. } => ("resource", false, 3),
            Self::Extension { .. } | Self::ImportContext { .. } => ("inconclusive", false, 3),
            _ => ("input", false, 1),
        }
    }
}

struct Meter {
    work: usize,
    bytes: usize,
    limits: SourceModuleCheckLimits,
}
impl Meter {
    /// A meter for reading the import world, which `limits` does not charge (see
    /// `SourceModuleCheckLimits::max_work`). It keeps every other limit; its counts are
    /// observations only.
    fn for_imports(limits: SourceModuleCheckLimits) -> Self {
        Self {
            work: 0,
            bytes: 0,
            limits: SourceModuleCheckLimits {
                max_work: usize::MAX,
                max_extension_bytes: usize::MAX,
                ..limits
            },
        }
    }
    fn work(&mut self, amount: usize) -> Result<(), SourceModuleCheckError> {
        self.work = self
            .work
            .checked_add(amount)
            .filter(|n| *n <= self.limits.max_work)
            .ok_or(SourceModuleCheckError::Limit {
                resource: "module work",
                limit: self.limits.max_work,
            })?;
        Ok(())
    }
    fn bytes(&mut self, amount: usize) -> Result<(), SourceModuleCheckError> {
        self.bytes = self
            .bytes
            .checked_add(amount)
            .filter(|n| *n <= self.limits.max_extension_bytes)
            .ok_or(SourceModuleCheckError::Limit {
                resource: "extension bytes",
                limit: self.limits.max_extension_bytes,
            })?;
        Ok(())
    }
}

impl Engine {
    /// Check a closed source graph against this explicit initial environment.
    /// No Reference Init loader, filesystem access or runtime execution is hidden here.
    pub fn check_source_modules(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceModuleCheckLimits,
    ) -> Result<Outcome<SourceModuleCheck>, SourceModuleCheckError> {
        self.check_source_modules_with_cancel(modules, entry, options, limits, None)
    }

    /// Cancellation is sampled at module, replay and publication boundaries.
    pub fn check_source_modules_with_cancel(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceModuleCheckLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceModuleCheck>, SourceModuleCheckError> {
        cache::run(self, modules, entry, options, limits, cancellation, None)
            .map(|outcome| outcome.map_complete(|run| run.result.checked))
    }
}
