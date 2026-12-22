//! Resolve a closed native source library under the entry file's directory.
//! Files are read once, bounded as a closure, and handed to the admission-only
//! module checker. Import text never becomes an arbitrary filesystem path.
//!
//! An import with no source file under the root is looked up as an `.olean`
//! on the search path (`LEAN_PATH`, then the installation's `lib/lean`).
//! Its closure is read as data and admitted through K1 and the independent
//! checker before any source is checked: the `recheck` trust level. Under the
//! `reuse-verified` posture (bead `fln-uyuz`) an earlier admission of the
//! identical bytes by this binary is rebuilt and re-proved by logical root
//! instead ([`fln::source_check::modules::reuse`]); every output names which.
use super::*;
pub(super) mod editor;
pub(super) mod execution;
pub(super) mod macros;
pub(super) mod metadata;
pub(crate) mod reuse;
use fln::source_check::modules::imported::SourceOleanImport;
use fln::source_check::modules::reuse::{ImportPosture, ImportPostureReport};
use fln::source_check::modules::{SourceModuleCheckLimits, parse_source_header};
use fln::{LeafView, Name, Outcome, SourceFileCheck, SourceModuleInput};
pub(crate) use reuse::ModuleRecords;
use std::collections::BTreeMap;

pub(super) const MAX_MODULES: usize = 256;
pub(super) const MAX_IMPORTS: usize = 4096;
const MAX_NAME_DEPTH: usize = 128;
const MAX_OLEAN_MODULES: usize = 4096;
const MAX_OLEAN_BYTES: usize = 1 << 30;

/// Zero-copy kernel-sealed (`PROT_READ`) or heap-backed bytes for one `.olean`
/// part, avoiding 150+ MB `malloc`/`memcpy`/`free` churn across 601 `Init` files.
#[derive(Default)]
pub(super) enum OleanPartBytes {
    #[default]
    Empty,
    Mapped(fln_olean::region::SealedFileBytes),
    Owned(Vec<u8>),
}

impl OleanPartBytes {
    #[inline]
    pub(super) fn as_slice(&self) -> &[u8] {
        match self {
            Self::Empty => &[],
            Self::Mapped(mapped) => mapped.as_slice(),
            Self::Owned(bytes) => bytes.as_slice(),
        }
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }
}

impl std::ops::Deref for OleanPartBytes {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

fn load_olean_part_bounded(
    path: &Path,
    total_bytes: &mut usize,
    max_bytes: usize,
) -> Result<OleanPartBytes, BoundedReadFailure> {
    let remaining = max_bytes.saturating_sub(*total_bytes);
    match fln_olean::region::SealedFileBytes::open_bounded(path, remaining) {
        Ok(mapped) => {
            *total_bytes = total_bytes.saturating_add(mapped.len());
            if mapped.is_empty() {
                Ok(OleanPartBytes::Empty)
            } else {
                Ok(OleanPartBytes::Mapped(mapped))
            }
        }
        Err(fln_olean::region::SealedFileBytesError::TooLarge { observed, .. }) => {
            Err(BoundedReadFailure::TooLarge {
                subject: ".olean import",
                observed: total_bytes.saturating_add(observed),
                limit: max_bytes,
            })
        }
        Err(fln_olean::region::SealedFileBytesError::Io(error)) => Err(BoundedReadFailure::Input {
            subject: ".olean import",
            detail: format!("cannot open {}: {error}", path.display()),
        }),
        Err(
            fln_olean::region::SealedFileBytesError::NotRegularFile
            | fln_olean::region::SealedFileBytesError::Map(_),
        ) => {
            let bytes = read_bounded_cumulative(path, total_bytes, max_bytes, ".olean import")?;
            Ok(OleanPartBytes::Owned(bytes))
        }
    }
}

/// One `.olean` module of the import closure: exported, server and private parts.
pub(super) struct OleanImport {
    name: Name,
    parts: [OleanPartBytes; 3],
    // The selected artifact's companion code must come from this same path.
    artifact_path: PathBuf,
}

/// What the council admitted from `.olean` imports, for the report.
pub(super) struct OleanBase {
    pub(super) modules: usize,
    pub(super) declarations: usize,
    declaration_root: fln::LogicalRoot,
    metadata: Vec<fln::source_check::modules::imported::SourceMetadataReport>,
    receipt: SourceOleanImport,
    /// The posture this closure was obtained under, and what it did.
    pub(super) report: ImportPostureReport,
}

#[derive(Debug)]
pub(super) struct Failure {
    pub(super) class: &'static str,
    pub(super) detail: String,
    pub(super) authority: bool,
    pub(super) exit: u8,
    pub(super) lean_diagnostic: Option<(usize, &'static str, String)>,
}
impl Failure {
    pub(super) fn new(class: &'static str, detail: &str, authority: bool, exit: u8) -> Self {
        Self {
            class,
            detail: detail.to_owned(),
            authority,
            exit,
            lean_diagnostic: None,
        }
    }
    pub(super) fn with_lean_diagnostic(
        mut self,
        at: usize,
        tag: &'static str,
        message: String,
    ) -> Self {
        self.lean_diagnostic = Some((at, tag, message));
        self
    }
    pub(super) fn input(detail: impl Into<String>) -> Self {
        Self {
            class: "input",
            detail: detail.into(),
            authority: false,
            exit: 1,
            lean_diagnostic: None,
        }
    }
    pub(super) fn parse(
        detail: impl Into<String>,
        error: &fln_parse::NatDefinitionParseError,
    ) -> Self {
        let (class, authority, exit) = fln::source_check::classify_parse_error(error);
        Self {
            class,
            detail: detail.into(),
            authority,
            exit,
            lean_diagnostic: None,
        }
    }
    pub(super) fn resource(detail: impl Into<String>) -> Self {
        Self {
            class: "resource",
            detail: detail.into(),
            authority: false,
            exit: 3,
            lean_diagnostic: None,
        }
    }
    pub(super) fn io(path: &Path, error: std::io::Error) -> Self {
        Self {
            class: "io",
            detail: format!("{}: {error}", path.display()),
            authority: false,
            exit: 2,
            lean_diagnostic: None,
        }
    }
}

enum Inputs {
    Files(Vec<Vec<u8>>),
    Modules {
        names: Vec<Name>,
        sources: Vec<Vec<u8>>,
    },
}
pub(super) struct Loaded {
    inputs: Inputs,
    pub(super) total_bytes: usize,
    source_root: PathBuf,
    oleans: std::sync::OnceLock<Vec<OleanImport>>,
    olean_roots: Vec<Name>,
    consumer: Consumer,
}

/// What will be checked over an admitted `.olean` closure. A sealed `fln.baseimg/1`
/// image holds the complete closure only, with no per-module declarations or exported
/// parts. A consumer must establish that every requested view is complete.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Consumer {
    /// Exactly one local source, and it is not a `module` file.
    OnePlainFile,
    /// Lake established the same ordered external prefix for every plain file.
    CompleteLibrary,
    /// Partial views, a `module` file, imported macros or syntax (their parsers and
    /// expanders are read from each module's own declarations), or a caller that
    /// cannot tell.
    Modules,
}

impl Consumer {
    pub(super) fn of_sources(sources: &[Vec<u8>]) -> Self {
        match sources {
            [only] if parse_source_header(only).is_ok_and(|header| !header.module_system) => {
                Self::OnePlainFile
            }
            _ => Self::Modules,
        }
    }

    /// A complete world may come from a sealed image. Never retain it for
    /// a later request that could select a different subset or ordering.
    pub(super) fn needs_module_views(self) -> bool {
        self == Self::Modules
    }
}

impl Loaded {
    pub(super) fn has_external_imports(&self) -> bool {
        !self.olean_roots.is_empty()
    }

    /// Whether this source reads its imports module by module ([`Consumer`]).
    pub(super) fn needs_module_views(&self) -> bool {
        self.consumer.needs_module_views()
    }

    pub(super) fn oleans(&self) -> Result<&[OleanImport], Failure> {
        if let Some(oleans) = self.oleans.get() {
            return Ok(oleans);
        }
        let loaded = if self.olean_roots.is_empty() {
            Vec::new()
        } else {
            load_olean_closure(&self.olean_roots, &self.source_root)?
        };
        let _ = self.oleans.set(loaded);
        Ok(self.oleans.get().map_or(&[], Vec::as_slice))
    }

    /// Whether the `.olean` closure holds `module`. Every module here is reached from the
    /// entry, so this is the entry's world.
    pub(super) fn reaches(&self, module: &Name) -> bool {
        self.oleans
            .get()
            .is_some_and(|oleans| oleans.iter().any(|olean| &olean.name == module))
    }

    /// Process-local content digest over every `.olean` byte and import root in
    /// this closure. Used by `LeanImportBaseCache` so repeated read-only `lean`
    /// captures over identical `.olean` bytes share the council-admitted receipt
    /// in memory without weakening admission authority.
    pub(super) fn closure_cache_key(&self) -> Result<Option<fln_hash::domain::Digest>, Failure> {
        if !self.has_external_imports() {
            return Ok(None);
        }
        let oleans = self.oleans()?;
        if oleans.is_empty() {
            return Ok(None);
        }
        let inputs: Vec<fln::OleanModuleInput<'_>> = oleans
            .iter()
            .map(|import| {
                let [exported, server, private] = &import.parts;
                fln::OleanModuleInput {
                    name: &import.name,
                    artifact: exported,
                    server_artifact: (!server.is_empty()).then_some(server.as_slice()),
                    private_artifact: (!private.is_empty()).then_some(private.as_slice()),
                }
            })
            .collect();
        let digest = fln::source_check::modules::reuse::ImportClosureKey::compute(
            &inputs,
            &self.olean_roots,
            &fln::KVMap::new(),
            fln::source_check::modules::reuse::CheckerIdentity::of_executable(
                b"fln.lean-capture-import-world/1",
            ),
        )
        .digest();
        Ok(Some(digest))
    }

    /// The base engine source is checked against: the council-admitted
    /// `.olean` closure when the source imports one, else `seed()`. `jobs`
    /// closure modules are checked at once, each worker on a stack of the
    /// `.olean` kernel depth budget; the result does not depend on it.
    /// `macros` says whether imported macros will be prepared from the receipt.
    pub(super) fn base_engine(
        &self,
        seed: impl FnOnce() -> Result<fln::Engine, Failure>,
        jobs: std::num::NonZeroUsize,
        posture: ImportPosture,
        macros: Option<&macros::Prepared>,
    ) -> Result<(fln::Engine, Option<OleanBase>), Failure> {
        let consumer = if macros.is_some() {
            Consumer::Modules
        } else {
            self.consumer
        };
        self.base_engine_with_cancel(seed, jobs, posture, consumer, None)
    }

    fn base_engine_with_cancel(
        &self,
        seed: impl FnOnce() -> Result<fln::Engine, Failure>,
        jobs: std::num::NonZeroUsize,
        posture: ImportPosture,
        consumer: Consumer,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<(fln::Engine, Option<OleanBase>), Failure> {
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Err(Failure::new(
                "cancelled",
                "importing .olean modules was cancelled",
                false,
                3,
            ));
        }
        let oleans = self.oleans()?;
        if oleans.is_empty() {
            if matches!(&self.inputs, Inputs::Modules { sources, .. }
                if sources.iter().any(|source| parse_source_header(source).is_ok_and(|header| header.module_system))
                    || (!sources.is_empty()
                        && sources
                            .iter()
                            .all(|source| parse_source_header(source).is_ok_and(|header| header.prelude))))
            {
                return Ok((fln::Engine::builder().build_empty(), None));
            }
            return seed().map(|engine| (engine, None));
        }
        let inputs: Vec<fln::OleanModuleInput<'_>> = oleans
            .iter()
            .map(|import| {
                let [exported, server, private] = &import.parts;
                fln::OleanModuleInput {
                    name: &import.name,
                    artifact: exported,
                    server_artifact: (!server.is_empty()).then_some(server.as_slice()),
                    private_artifact: (!private.is_empty()).then_some(private.as_slice()),
                }
            })
            .collect();
        let limits = fln::OleanCheckLimits::new(
            MAX_OLEAN_BYTES,
            fln::Budget::for_stack_bytes(OLEAN_CHECK_KERNEL_STACK_BYTES),
        );
        let resolved =
            reuse::Resolved::new_with_base_image(posture, !consumer.needs_module_views());
        let checked = fln::Engine::from_environment(fln::Environment::new())
            .import_olean_modules_with_posture(
                &inputs,
                &self.olean_roots,
                &fln::KVMap::new(),
                fln::source_check::modules::imported::SourceOleanImportLimits {
                    max_roots: MAX_IMPORTS,
                    jobs: fln::OleanFrontierJobs {
                        threads: jobs,
                        worker_stack_bytes: OLEAN_CHECK_KERNEL_STACK_BYTES,
                    },
                    // Work that is no council (re-proving a record, capturing each
                    // module's extension payloads) is not held to the council's
                    // worker count: the `lean` door keeps one council worker for a
                    // cold Init, and a warm one decodes, measures and captures Init's
                    // 601 modules in parallel.
                    read_jobs: fln::OleanFrontierJobs {
                        threads: jobs.max(crate::default_import_jobs()),
                        worker_stack_bytes: OLEAN_CHECK_KERNEL_STACK_BYTES,
                    },
                    ..fln::source_check::modules::imported::SourceOleanImportLimits::new(limits)
                },
                resolved.request(),
                cancellation,
            )
            .map_err(metadata::failure)?;
        match checked {
            Outcome::Complete((checked, report)) => {
                let modules = checked.imported_module_count();
                let declarations = checked.imported_declaration_count();
                Ok((
                    checked.engine.clone(),
                    Some(OleanBase {
                        modules,
                        declarations,
                        declaration_root: checked.checked.result_logical_root,
                        metadata: checked.modules.clone(),
                        receipt: checked,
                        report,
                    }),
                ))
            }
            Outcome::Inconclusive(reason) => {
                let class = if matches!(
                    reason.cause,
                    fln_core::outcome::InconclusiveCause::Cancelled { .. }
                ) {
                    "cancelled"
                } else {
                    "inconclusive"
                };
                Err(Failure::new(
                    class,
                    &format!("importing .olean modules did not finish: {reason:?}"),
                    false,
                    3,
                ))
            }
            Outcome::InternalFault(fault) => Err(Failure::new(
                "internal-fault",
                &format!("importing .olean modules faulted: {fault:?}"),
                false,
                4,
            )),
        }
    }

    /// Refuse unparseable source before admitting imports. Native source modules
    /// replay their dependency grammars before parsing consumers, just as the
    /// actual checker does; independent files keep their separate grammars.
    pub(super) fn preflight(&self, limits: SourceModuleCheckLimits) -> Result<(), Failure> {
        match &self.inputs {
            Inputs::Files(sources) => {
                let inputs: Vec<_> = sources.iter().map(Vec::as_slice).collect();
                fln::source_check::preflight_source_files(&inputs).map_err(|error| {
                    let (class, authority, exit) = error.disposition();
                    Failure::new(class, &error.to_string(), authority, exit)
                })
            }
            Inputs::Modules { names, sources } => {
                let inputs: Vec<_> = names
                    .iter()
                    .zip(sources)
                    .map(|(name, source)| SourceModuleInput { name, source })
                    .collect();
                fln::source_check::modules::execution::preflight_source_program(&inputs, limits)
                    .map_err(|error| {
                        let (class, authority, exit) = error.disposition();
                        Failure::new(class, &error.to_string(), authority, exit)
                    })
            }
        }
    }

    pub(super) fn check(
        &self,
        engine: &fln::Engine,
        olean_base: Option<&OleanBase>,
        limits: SourceModuleCheckLimits,
    ) -> Result<Outcome<SourceFileCheck>, Failure> {
        match &self.inputs {
            Inputs::Files(sources) => {
                let inputs: Vec<_> = sources.iter().map(Vec::as_slice).collect();
                engine
                    .check_source_files(&inputs, &fln::KVMap::new(), limits.source)
                    .map_err(|error| {
                        let (class, authority, exit) = error.disposition();
                        Failure::new(class, &error.to_string(), authority, exit)
                    })
            }
            Inputs::Modules { names, sources } => {
                let inputs: Vec<_> = names
                    .iter()
                    .zip(sources)
                    .map(|(name, source)| SourceModuleInput { name, source })
                    .collect();
                // The receipt projects each module's exact external world and
                // interleaves external journals with local source exports.
                // A shared ambient engine cannot preserve these semantics.
                let checked = if let Some(base) = olean_base {
                    base.receipt.check_source_modules(
                        &inputs,
                        &names[0],
                        &fln::KVMap::new(),
                        limits,
                        None,
                    )
                } else {
                    engine.check_source_modules(&inputs, &names[0], &fln::KVMap::new(), limits)
                };
                checked
                    .map(|outcome| outcome.map_complete(|result| result.checked))
                    .map_err(|error| {
                        let (class, authority, exit) = error.disposition();
                        Failure::new(class, &error.to_string(), authority, exit)
                    })
            }
        }
    }
}

pub(super) fn load(
    paths: &[PathBuf],
    sources: Vec<Vec<u8>>,
    total_bytes: usize,
    budget: SourceBudget,
) -> Result<Loaded, Failure> {
    load_with_implicit_init(
        paths,
        sources,
        total_bytes,
        budget,
        false,
        EntryOrigin::File,
        false,
    )
}

#[derive(Clone, Copy)]
enum EntryOrigin {
    File,
    StandardInput,
}

/// Ordinary Lean execution gives every non-prelude source module an implicit
/// Init edge. Keep the actual bytes intact for budgets and diagnostic offsets.
pub(super) fn load_lean(
    paths: &[PathBuf],
    sources: Vec<Vec<u8>>,
    total_bytes: usize,
    max_bytes: usize,
) -> Result<Loaded, Failure> {
    load_with_implicit_init(
        paths,
        sources,
        total_bytes,
        SourceBudget::with_bytes(max_bytes),
        true,
        EntryOrigin::File,
        false,
    )
}

/// Artifact output requires the input's real module identity. The pin only
/// permits the `_stdin` fallback when no compiled output was requested.
fn load_lean_output(
    paths: &[PathBuf],
    sources: Vec<Vec<u8>>,
    total_bytes: usize,
    max_bytes: usize,
) -> Result<Loaded, Failure> {
    load_with_implicit_init(
        paths,
        sources,
        total_bytes,
        SourceBudget::with_bytes(max_bytes),
        true,
        EntryOrigin::File,
        true,
    )
}

/// Standard input is a retained virtual module rooted at the current directory.
/// The pin names this module `_stdin`; a real `stdin.lean` remains importable.
/// Its source bytes never come from, or replace, a file on disk.
fn load_lean_stdin(source: Vec<u8>, max_bytes: usize) -> Result<Loaded, Failure> {
    let total_bytes = source.len();
    load_with_implicit_init(
        &[PathBuf::from("_stdin.lean")],
        vec![source],
        total_bytes,
        SourceBudget::with_bytes(max_bytes),
        true,
        EntryOrigin::StandardInput,
        false,
    )
}

/// `Lean/Shell.lean:546-553` + `Lean/Util/Path.lean:146-160`: without `-o`/`-c` or a package
/// setup, `moduleNameOfFileName` derives the module name relative to the canonical current
/// directory and falls back to `_stdin` when the file lies outside it.
fn lean_entry_module_name(entry_path: &Path, canonical_cwd: Option<&Path>) -> Name {
    required_lean_entry_module_name(entry_path, canonical_cwd)
        .unwrap_or_else(|_| Name::from_components(["_stdin"]))
}

fn required_lean_entry_module_name(
    entry_path: &Path,
    canonical_cwd: Option<&Path>,
) -> Result<Name, Failure> {
    let cwd = canonical_cwd
        .ok_or_else(|| Failure::input("could not resolve the current module root directory"))?;
    let relative = entry_path.strip_prefix(cwd).map_err(|_| {
        Failure::input(format!(
            "input file '{}' must be contained in root directory ({})",
            entry_path.display(),
            cwd.display(),
        ))
    })?;
    let without_ext = relative.with_extension("");
    let mut components = Vec::new();
    for part in without_ext.components() {
        let std::path::Component::Normal(text) = part else {
            return Err(Failure::input(
                "source module path has an invalid component",
            ));
        };
        let text = text
            .to_str()
            .ok_or_else(|| Failure::input("source module path requires UTF-8 components"))?;
        validate_component(text)?;
        components.push(text.to_owned());
    }
    if components.is_empty() || components.len() > MAX_NAME_DEPTH {
        return Err(Failure::input("source module path has an invalid depth"));
    }
    Ok(Name::from_components(components.iter().map(String::as_str)))
}

/// The budget includes the entry file and every previously loaded module.
/// Keep the configured limit and observed count in the same units on failure.
pub(super) fn read_source_import(
    path: &Path,
    total: &mut usize,
    limit: usize,
) -> Result<Vec<u8>, Failure> {
    if *total > limit {
        return Err(Failure::resource(
            "source import closure exceeds its byte limit",
        ));
    }
    read_bounded_cumulative(path, total, limit, "imported Lean source")
        .map_err(|error| Failure::new(error.class(), &error.to_string(), false, error.exit_code()))
}

fn load_with_implicit_init(
    paths: &[PathBuf],
    mut sources: Vec<Vec<u8>>,
    mut total_bytes: usize,
    budget: SourceBudget,
    implicit_init: bool,
    origin: EntryOrigin,
    require_module_identity: bool,
) -> Result<Loaded, Failure> {
    let mut has_headers = implicit_init;
    for (path, source) in paths.iter().zip(&sources) {
        let header = parse_source_header(source)
            .map_err(|error| Failure::parse(format!("{}: {error}", path.display()), &error))?;
        has_headers |= !header.imports.is_empty() || header.prelude || header.module_system;
    }
    if !has_headers {
        return Ok(Loaded {
            inputs: Inputs::Files(sources),
            total_bytes,
            source_root: PathBuf::new(),
            oleans: std::sync::OnceLock::from(Vec::new()),
            olean_roots: Vec::new(),
            consumer: Consumer::Modules,
        });
    }
    if paths.len() != 1 {
        return Err(Failure::input(
            "source imports require one entry file; pass that file alone to resolve its dependency closure",
        ));
    }
    let entry = &paths[0];
    if entry.extension().and_then(|s| s.to_str()) != Some("lean") {
        return Err(Failure::input(
            "a source module entry must have a .lean extension",
        ));
    }
    // An empty parent denotes the current directory for a relative entry name.
    let parent = entry
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let root = std::fs::canonicalize(parent).map_err(|e| Failure::io(parent, e))?;
    let entry_path = match origin {
        EntryOrigin::File => std::fs::canonicalize(entry).map_err(|e| Failure::io(entry, e))?,
        EntryOrigin::StandardInput => root.join("_stdin.lean"),
    };
    if !entry_path.starts_with(&root) {
        return Err(Failure::input("source entry escaped its module root"));
    }
    let entry_name = if implicit_init && matches!(origin, EntryOrigin::File) {
        let canonical_cwd = std::env::current_dir().and_then(std::fs::canonicalize).ok();
        if require_module_identity {
            required_lean_entry_module_name(&entry_path, canonical_cwd.as_deref())?
        } else {
            lean_entry_module_name(&entry_path, canonical_cwd.as_deref())
        }
    } else {
        let stem = entry
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| Failure::input("the source module entry needs a UTF-8 file name"))?;
        validate_component(stem)?;
        Name::from_components([stem])
    };
    let mut names = vec![entry_name.clone()];
    let mut by_name = BTreeMap::from([(entry_name.clone(), 0usize)]);
    let mut by_path = BTreeMap::from([(entry_path, entry_name)]);
    let mut cursor = 0usize;
    let mut import_rows = 0usize;
    let mut olean_roots: Vec<Name> = Vec::new();
    let mut source_imports = BTreeMap::new();
    while cursor < sources.len() {
        let mut header = parse_source_header(&sources[cursor]).map_err(|error| {
            Failure::parse(
                format!("module `{}`: {error}", names[cursor].to_display_string()),
                &error,
            )
        })?;
        fln::source_check::modules::validate_source_header(&names[cursor], &header).map_err(
            |error| {
                let (class, authority, exit) = error.disposition();
                Failure::new(class, &error.to_string(), authority, exit)
            },
        )?;
        if (implicit_init || header.module_system) && !header.prelude {
            header.imports.insert(0, Name::from_components(["Init"]));
        }
        import_rows = import_rows
            .checked_add(header.imports.len())
            .filter(|n| *n <= MAX_IMPORTS)
            .ok_or_else(|| Failure::resource("source import count exceeds 4096"))?;
        source_imports.insert(names[cursor].clone(), header.imports.clone());
        for name in header.imports {
            if by_name.contains_key(&name) || olean_roots.contains(&name) {
                continue;
            }
            if !local_source_exists(&root, &name)? {
                olean_roots.push(name);
                continue;
            }
            if sources.len() >= budget.max_modules() {
                return Err(Failure::resource(format!(
                    "source module count exceeds {}",
                    budget.max_modules()
                )));
            }
            let path = module_path(&root, &name)?;
            let canonical = std::fs::canonicalize(&path).map_err(|e| Failure::io(&path, e))?;
            if !canonical.starts_with(&root) {
                return Err(Failure::input(
                    "resolved source import escaped the module root",
                ));
            }
            if let Some(previous) = by_path.get(&canonical) {
                return Err(Failure::input(format!(
                    "source modules `{}` and `{}` resolve to the same file",
                    previous.to_display_string(),
                    name.to_display_string(),
                )));
            }
            let bytes = read_source_import(&path, &mut total_bytes, budget.max_bytes())?;
            by_name.insert(name.clone(), sources.len());
            by_path.insert(canonical, name.clone());
            names.push(name);
            sources.push(bytes);
        }
        cursor += 1;
    }
    // Discovery order is breadth-first filesystem work, not Lean import order.
    // Resolve external roots by walking the source headers left-to-right first;
    // reading `.olean` bytes waits until preflight or user-macro discovery needs them.
    let olean_roots = metadata::ordered_roots(&source_imports, &names[..1]);
    require_olean_roots_present(&olean_roots, &root)?;
    Ok(Loaded {
        consumer: Consumer::of_sources(&sources),
        inputs: Inputs::Modules { names, sources },
        total_bytes,
        source_root: root,
        oleans: std::sync::OnceLock::new(),
        olean_roots,
    })
}

/// Retain the package planner's exact module names and captured source bytes.
/// This is the same ordinary Lean import world as `load_lean`; only filesystem
/// discovery has already happened under the package's declared source roots.
fn load_package(
    names: Vec<Name>,
    sources: Vec<Vec<u8>>,
    root: &Path,
    max_bytes: usize,
) -> Result<Loaded, Failure> {
    if names.is_empty() || names.len() != sources.len() {
        return Err(Failure::input(
            "a package program needs one source per module",
        ));
    }
    if names.len() > MAX_MODULES {
        return Err(Failure::resource("source module count exceeds 256"));
    }
    let mut total_bytes = 0usize;
    let mut import_rows = 0usize;
    let mut source_imports = BTreeMap::new();
    for (name, source) in names.iter().zip(&sources) {
        total_bytes = total_bytes
            .checked_add(source.len())
            .filter(|bytes| *bytes <= max_bytes)
            .ok_or_else(|| Failure::resource("source import closure exceeds its byte limit"))?;
        let mut header = parse_source_header(source).map_err(|error| {
            Failure::parse(
                format!("module `{}`: {error}", name.to_display_string()),
                &error,
            )
        })?;
        fln::source_check::modules::validate_source_header(name, &header).map_err(|error| {
            let (class, authority, exit) = error.disposition();
            Failure::new(class, &error.to_string(), authority, exit)
        })?;
        if !header.prelude {
            header.imports.insert(0, Name::from_components(["Init"]));
        }
        import_rows = import_rows
            .checked_add(header.imports.len())
            .filter(|rows| *rows <= MAX_IMPORTS)
            .ok_or_else(|| Failure::resource("source import count exceeds 4096"))?;
        if source_imports
            .insert(name.clone(), header.imports)
            .is_some()
        {
            return Err(Failure::input(
                "a package program contains a duplicate module",
            ));
        }
    }
    let olean_roots = metadata::ordered_roots(&source_imports, &names[..1]);
    Ok(Loaded {
        consumer: Consumer::of_sources(&sources),
        inputs: Inputs::Modules { names, sources },
        total_bytes,
        source_root: root.to_path_buf(),
        oleans: std::sync::OnceLock::new(),
        olean_roots,
    })
}

/// Whether `name` resolves to a source file under `root`. A missing component
/// anywhere means "not a local module"; a present one must pass the same
/// symlink and file-kind checks as any source import.
pub(super) fn local_source_exists(root: &Path, name: &Name) -> Result<bool, Failure> {
    let (path, present) = module_file(root, name, "lean")?;
    if !present {
        return Ok(false);
    }
    module_path(root, name)?;
    Ok(path.is_file())
}

/// `root/A/B.<extension>` for module `A.B`, and whether it exists. Components
/// are validated exactly as source import names are.
fn module_file(root: &Path, name: &Name, extension: &str) -> Result<(PathBuf, bool), Failure> {
    let mut cursor = name.clone();
    let mut components = Vec::new();
    while !cursor.is_anonymous() {
        if components.len() >= MAX_NAME_DEPTH {
            return Err(Failure::resource("source module name depth exceeds 128"));
        }
        let LeafView::Str(component) = cursor.leaf_view() else {
            return Err(Failure::input(
                "source module names require textual components",
            ));
        };
        validate_component(component)?;
        components.push(component.to_owned());
        cursor = cursor.parent();
    }
    let Some(last) = components.first().cloned() else {
        return Err(Failure::input("source module name must not be anonymous"));
    };
    components.reverse();
    let mut path = root.to_path_buf();
    for component in &components[..components.len() - 1] {
        path.push(component);
    }
    path.push(format!("{last}.{extension}"));
    match std::fs::symlink_metadata(&path) {
        Ok(_) => Ok((path, true)),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok((path, false)),
        Err(error) => Err(Failure::io(&path, error)),
    }
}

fn default_toolchain_olean_dir() -> Option<PathBuf> {
    std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|home| PathBuf::from(home).join(".elan")))
        .map(|elan| {
            elan.join("toolchains")
                .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                .join("lib")
                .join("lean")
        })
}

/// Keep --print-libdir, build planning and admission on the same installation.
/// A development executable outside a toolchain can still use the pinned data.
/// An explicit development LEAN_PATH remains a closed search for admission,
/// whereas --deps includes the pin's default directory when planning outputs.
fn library_search_path(dependencies: bool) -> Vec<PathBuf> {
    let mut search = Vec::new();
    if let Some(value) = std::env::var_os("LEAN_PATH") {
        search.extend(std::env::split_paths(&value).filter(|entry| !entry.as_os_str().is_empty()));
    }
    let installed = std::env::current_exe()
        .ok()
        .and_then(|exe| crate::derive_lean_installation_paths(&exe).ok())
        .map(|paths| paths.libdir)
        .filter(|dir| dir.is_dir());
    if let Some(dir) = installed {
        if !search.contains(&dir) {
            search.push(dir);
        }
    } else if search.is_empty() || dependencies {
        search.extend(default_toolchain_olean_dir());
    }
    search
}

pub(crate) fn olean_search_path() -> Vec<PathBuf> {
    library_search_path(false)
}

/// Dependency generation assigns the first matching *prefix* to a build
/// directory. The final artifact may not exist yet. Admission instead looks
/// up a complete file with find_olean and checks its contents independently.
pub(crate) fn object_dependencies(source: &[u8], max_output: usize) -> MultiplexerOutput {
    let header = match parse_source_header(source) {
        Ok(header) => header,
        Err(error) => {
            let (_, _, exit) = fln::source_check::classify_parse_error(&error);
            return MultiplexerOutput::failure(format!("lean: {error}\n"), exit);
        }
    };
    let implicit = if header.prelude { 0 } else { 2 };
    if header.imports.len() + implicit > MAX_IMPORTS {
        return MultiplexerOutput::failure("lean: too many module dependencies\n".into(), 3);
    }
    let search = library_search_path(true);
    let init = Name::from_components(["Init"]);
    let mut stdout = String::new();
    for name in std::iter::repeat_n(&init, implicit).chain(&header.imports) {
        let Some(components) = source_module_components(name) else {
            return MultiplexerOutput::failure("lean: invalid dependency name\n".into(), 1);
        };
        if components.len() > MAX_NAME_DEPTH {
            return MultiplexerOutput::failure("lean: dependency name too deep\n".into(), 3);
        }
        for component in &components {
            if let Err(error) = validate_component(component) {
                return MultiplexerOutput::failure(format!("lean: {}\n", error.detail), error.exit);
            }
        }
        let prefix = &components[0];
        let file = format!("{prefix}.olean");
        let Some(root) = search
            .iter()
            .find(|root| root.join(prefix).is_dir() || root.join(&file).is_file())
        else {
            let entries = search
                .iter()
                .map(|p| p.display().to_string())
                .collect::<Vec<_>>();
            return MultiplexerOutput {
                stdout,
                stderr: format!(
                    "unknown module prefix '{prefix}'\n\nNo directory '{prefix}' or file '{file}' in the search path entries:\n{}\n",
                    entries.join("\n")
                ),
                exit_code: 1,
            };
        };
        let mut path = root.clone();
        path.extend(components);
        path.add_extension("olean");
        let path = path.to_string_lossy();
        if stdout.len().saturating_add(path.len() + 1) > max_output {
            return MultiplexerOutput::failure("lean: dependency output too large\n".into(), 3);
        }
        stdout.push_str(&path);
        stdout.push('\n');
    }
    MultiplexerOutput::success(stdout)
}

pub(super) fn search_has_non_toolchain_olean(search: &[PathBuf]) -> bool {
    const MAX_SCAN_ENTRIES: usize = 4096;
    let toolchain = default_toolchain_olean_dir();
    let toolchain_canon = toolchain
        .as_ref()
        .and_then(|dir| std::fs::canonicalize(dir).ok());
    let mut budget = MAX_SCAN_ENTRIES;
    for root in search {
        if toolchain.as_ref() == Some(root) {
            continue;
        }
        let Ok(canon) = std::fs::canonicalize(root) else {
            continue;
        };
        if toolchain_canon.as_ref() == Some(&canon) {
            continue;
        }
        let mut stack = vec![canon];
        let mut seen = std::collections::BTreeSet::new();
        while let Some(dir) = stack.pop() {
            if !seen.insert(dir.clone()) {
                continue;
            }
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries {
                if budget == 0 {
                    return true;
                }
                budget -= 1;
                let Ok(entry) = entry else {
                    return true;
                };
                let path = entry.path();
                if path.extension().is_some_and(|ext| ext == "olean") && path.is_file() {
                    return true;
                }
                if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                    stack.push(path);
                }
            }
        }
    }
    false
}

pub(super) fn find_olean(search: &[PathBuf], name: &Name) -> Result<Option<PathBuf>, Failure> {
    for root in search {
        let (path, present) = module_file(root, name, "olean")?;
        if present && path.is_file() {
            return Ok(Some(path));
        }
    }
    Ok(None)
}

fn missing_import(name: &Name, source_root: &Path, search: &[PathBuf]) -> Result<Failure, Failure> {
    let searched: Vec<String> = search.iter().map(|p| p.display().to_string()).collect();
    let (expected, _) = module_file(source_root, name, "lean")?;
    Ok(Failure::input(format!(
        "import `{}` is neither a source file ({}) nor an .olean on the search path [{}]",
        name.to_display_string(),
        expected.display(),
        searched.join(", ")
    )))
}

/// The pin processes the header before any command and stops when it fails
/// (`Lean/Language/Lean.lean:505-506`: `result? := none` once the header's message
/// log has errors), so a missing import is the error even when the body cannot
/// parse. Finding each root is a path probe that reads no `.olean` bytes, which
/// keeps the parse-before-imports preflight's cost bound (`fln-parse-before-imports-j8p6`).
pub(super) fn require_olean_roots_present(
    roots: &[Name],
    source_root: &Path,
) -> Result<(), Failure> {
    if roots.is_empty() {
        return Ok(());
    }
    let search = olean_search_path();
    for name in roots {
        if find_olean(&search, name)?.is_none() {
            return Err(missing_import(name, source_root, &search)?);
        }
    }
    Ok(())
}

fn load_olean_closure(roots: &[Name], source_root: &Path) -> Result<Vec<OleanImport>, Failure> {
    read_olean_closure(roots, source_root, |module, _| module)
}

/// Project each module while its immutable parts and decoded header are
/// available. Only the ordered merge may advance the graph or charge bytes.
fn read_olean_closure<T: Send>(
    roots: &[Name],
    source_root: &Path,
    project: impl Fn(OleanImport, &[Name]) -> T + Sync,
) -> Result<Vec<T>, Failure> {
    type Read<T> = Result<(T, Vec<Name>, usize), Failure>;
    let search = olean_search_path();
    let decode = fln::OleanCheckLimits::new(
        MAX_OLEAN_BYTES,
        fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES),
    )
    .decode;
    let mut pending: Vec<Name> = roots.to_vec();
    let mut seen = std::collections::BTreeSet::new();
    let mut loaded = Vec::new();
    let mut total = 0usize;
    let max_threads = crate::default_import_jobs().get();
    while !pending.is_empty() {
        let mut wave = Vec::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            if loaded.len() + wave.len() >= MAX_OLEAN_MODULES {
                return Err(Failure::resource(format!(
                    ".olean import closure exceeds {MAX_OLEAN_MODULES} modules"
                )));
            }
            wave.push(name);
        }
        if wave.is_empty() {
            break;
        }
        let remaining_budget = MAX_OLEAN_BYTES.saturating_sub(total);
        let load_one = |name: &Name| -> Read<T> {
            let Some(base) = find_olean(&search, name)? else {
                return Err(missing_import(name, source_root, &search)?);
            };
            let mut parts: [OleanPartBytes; 3] = Default::default();
            let mut local_bytes = 0usize;
            for (slot, path) in parts.iter_mut().zip([
                base.clone(),
                base.with_extension("olean.server"),
                base.with_extension("olean.private"),
            ]) {
                if !path.is_file() && path != base {
                    continue;
                }
                *slot = load_olean_part_bounded(&path, &mut local_bytes, remaining_budget)
                    .map_err(|error| {
                        Failure::new(error.class(), &error.to_string(), false, error.exit_code())
                    })?;
            }
            let imports = fln::olean_module_imports(&parts[0], decode).map_err(|error| {
                let reason = match &error {
                    fln::OleanDecodeError::Region(
                        fln::OleanRegionError::BadMagic
                        | fln::OleanRegionError::Truncated { .. }
                        | fln::OleanRegionError::UnsupportedVersion(_)
                        | fln::OleanRegionError::MisalignedBase { .. },
                    ) => "invalid header".to_owned(),
                    fln::OleanDecodeError::HeaderNotPinned { .. } => {
                        "incompatible header".to_owned()
                    }
                    _ => error.to_string(),
                };
                Failure::input(format!(
                    "{}: cannot read its imports: {error}",
                    base.display()
                ))
                .with_lean_diagnostic(
                    0,
                    "error",
                    format!("failed to read file '{}', {reason}", base.display()),
                )
            })?;
            let module = OleanImport {
                name: name.clone(),
                parts,
                artifact_path: base,
            };
            Ok((project(module, &imports), imports, local_bytes))
        };
        let results: Vec<Read<T>> = if wave.len() <= 1 || max_threads <= 1 {
            wave.iter().map(load_one).collect()
        } else {
            let workers = max_threads.min(wave.len());
            let chunk_len = wave.len().div_ceil(workers);
            let mut chunks: Vec<Vec<Read<T>>> = std::thread::scope(|scope| {
                let handles: Vec<_> = wave
                    .chunks(chunk_len)
                    .map(|slice| {
                        scope.spawn(move || slice.iter().map(load_one).collect::<Vec<_>>())
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|h| {
                        h.join().unwrap_or_else(|_| {
                            vec![Err(Failure::new(
                                "internal-fault",
                                "parallel .olean reader worker panicked",
                                false,
                                4,
                            ))]
                        })
                    })
                    .collect()
            });
            chunks.drain(..).flatten().collect()
        };
        for item in results {
            let (imported, imports, bytes) = item?;
            total = total
                .checked_add(bytes)
                .ok_or_else(|| Failure::resource(".olean import closure exceeds its byte limit"))?;
            if total > MAX_OLEAN_BYTES {
                return Err(Failure::resource(
                    ".olean import closure exceeds its byte limit",
                ));
            }
            pending.extend(imports);
            loaded.push(imported);
        }
    }
    Ok(loaded)
}

/// Admitted external `.olean` base with its posture report and closure content
/// digest (over every byte of every imported part and root, independent of posture).
pub(super) struct AdmittedBuildBase {
    pub(super) receipt: SourceOleanImport,
    pub(super) report: ImportPostureReport,
    pub(super) closure_digest: fln_hash::domain::Digest,
}

/// Builds use the same bounded import loader, posture and dual-checker admission
/// as source checking, but never substitute a synthetic seed for missing imports.
pub(super) fn load_build_base(
    roots: &[Name],
    source_root: &Path,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
) -> Result<Option<(SourceOleanImport, ImportPostureReport)>, Failure> {
    load_build_base_with_cancel(roots, source_root, jobs, posture, Consumer::Modules, None)
        .map(|opt| opt.map(|base| (base.receipt, base.report)))
}

pub(super) fn load_build_base_with_cancel(
    roots: &[Name],
    source_root: &Path,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    consumer: Consumer,
    cancellation: Option<&dyn fln::CancellationProbe>,
) -> Result<Option<AdmittedBuildBase>, Failure> {
    if roots.is_empty() {
        return Ok(None);
    }
    if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
        return Err(Failure::new(
            "cancelled",
            "importing .olean modules was cancelled",
            false,
            3,
        ));
    }
    let loaded = Loaded {
        inputs: Inputs::Files(Vec::new()),
        total_bytes: 0,
        source_root: source_root.to_path_buf(),
        oleans: std::sync::OnceLock::from(load_olean_closure(roots, source_root)?),
        olean_roots: roots.to_vec(),
        consumer,
    };
    let closure_digest = loaded
        .closure_cache_key()?
        .unwrap_or(fln_hash::domain::Digest([0u8; 32]));
    loaded
        .base_engine_with_cancel(
            || Ok(fln::Engine::from_environment(fln::Environment::new())),
            jobs,
            posture,
            loaded.consumer,
            cancellation,
        )
        .map(|(_, base)| {
            base.map(|base| AdmittedBuildBase {
                receipt: base.receipt,
                report: base.report,
                closure_digest,
            })
        })
}

/// Immutable macro compilation inputs captured from the same artifacts as the
/// checked receipt. Source module records do not include these executable
/// inputs and therefore cannot be consulted by this build path.
pub(super) struct MacroBuildBase {
    pub(super) receipt: SourceOleanImport,
    pub(super) input: fln::source_check::modules::SourceModuleDeferredMacroInputs,
    pub(super) ir_bytes: usize,
}

pub(super) enum ModuleBuildBase {
    Ordinary(Option<Box<(SourceOleanImport, ImportPostureReport)>>),
    ImportedMacros(Box<(MacroBuildBase, ImportPostureReport)>),
}

/// Only discovery over the captured, complete closure can populate this slot.
pub(super) struct CompleteLibrary {
    posture: ImportPosture,
    image: Option<Box<(SourceOleanImport, ImportPostureReport)>>,
}

/// Capture exactly once. A resident comparison and a fresh admission must
/// observe the same parts even if another process replaces an import.
pub(super) struct CapturedBuildBase {
    loaded: Loaded,
    prepared: Option<macros::Prepared>,
    same_world: bool,
    image: Option<Box<(SourceOleanImport, ImportPostureReport)>>,
}

#[derive(Default)]
pub(super) struct BuildWorld {
    identity: Option<fln_hash::domain::Digest>,
    builtin_only: bool,
}

pub(super) fn capture_module_build_base(
    roots: &[Name],
    source_root: &Path,
    config: Option<&macros::Config>,
    world: Option<&mut BuildWorld>,
    complete_library: Option<ImportPosture>,
    preflight_native: impl FnOnce() -> Result<(), Failure>,
) -> Result<CapturedBuildBase, Failure> {
    let mut preflight_native = Some(preflight_native);
    if config.is_none()
        && !macros::roots_may_provide_user_extensions(roots)?
        && let Some(preflight) = preflight_native.take()
    {
        preflight()?;
    }
    let mut loaded = Loaded {
        inputs: Inputs::Files(Vec::new()),
        total_bytes: 0,
        source_root: source_root.to_path_buf(),
        oleans: std::sync::OnceLock::from(load_olean_closure(roots, source_root)?),
        olean_roots: roots.to_vec(),
        consumer: Consumer::Modules,
    };
    // Capture code beside the selected artifacts before admission. No later
    // search-path lookup can substitute a different module's executable bytes.
    let mut same_world = false;
    let builtin_only = if let Some(world) = world {
        let identity = loaded.closure_cache_key()?;
        same_world = identity == world.identity;
        if !same_world {
            world.identity = identity;
            world.builtin_only = false;
        }
        Some(&mut world.builtin_only)
    } else {
        None
    };
    let mut library = complete_library.map(|posture| CompleteLibrary {
        posture,
        image: None,
    });
    let prepared =
        loaded.resolve_artifact_macros(config, false, None, builtin_only, library.as_mut())?;
    // An automatic policy can still select executable imports. Drop the
    // speculative complete view before loading their per-module provenance.
    let image = if prepared.is_none()
        && let Some(library) = library
    {
        loaded.consumer = Consumer::CompleteLibrary;
        library.image
    } else {
        None
    };
    if prepared.is_none()
        && let Some(preflight) = preflight_native.take()
    {
        preflight()?;
    }
    Ok(CapturedBuildBase {
        loaded,
        prepared,
        same_world,
        image,
    })
}

impl CapturedBuildBase {
    pub(super) fn same_ordinary_world(&self) -> bool {
        self.same_world && self.prepared.is_none()
    }

    pub(super) fn admit(
        self,
        jobs: std::num::NonZeroUsize,
        posture: ImportPosture,
    ) -> Result<ModuleBuildBase, Failure> {
        if let Some(image) = self.image {
            return Ok(ModuleBuildBase::Ordinary(Some(image)));
        }
        let (_, base) = self.loaded.base_engine(
            || Ok(fln::Engine::from_environment(fln::Environment::new())),
            jobs,
            posture,
            self.prepared.as_ref(),
        )?;
        let Some(prepared) = self.prepared else {
            return Ok(ModuleBuildBase::Ordinary(
                base.map(|base| Box::new((base.receipt, base.report))),
            ));
        };
        let mut base = base.ok_or_else(|| {
            Failure::input("imported macros require an admitted artifact receipt")
        })?;
        prepared.enable_syntax(&mut base.receipt)?;
        let (input, ir_bytes) = prepared.into_inputs(&base.receipt, None)?;
        Ok(ModuleBuildBase::ImportedMacros(Box::new((
            MacroBuildBase {
                receipt: base.receipt,
                input,
                ir_bytes,
            },
            base.report,
        ))))
    }
}

/// An editor session's `.olean` import world (bead `fln-uyuz`): the closure as
/// `check-source` resolves it, with an identity over every byte that was read.
pub(in crate::source_check) struct EditorWorld {
    /// Process-local: the closure's bytes and roots, under a fixed label in place of
    /// a checker identity. It decides only whether the session's world is the same
    /// world; the record store keys and checks admissions separately.
    pub(in crate::source_check) identity: fln_hash::domain::Digest,
    /// Lets a later check see that the files did not change. `None` when they may have.
    pub(in crate::source_check) stamp: Option<editor::ClosureStamp>,
    loaded: Loaded,
}

impl EditorWorld {
    /// Resolve code against the paths captured for this request, even on a
    /// retained admission. The closure digest only covers the object parts.
    pub(in crate::source_check) fn macros(
        &self,
        cache: &mut macros::PartitionCache,
    ) -> Result<Option<macros::Prepared>, Failure> {
        let config = macros::Config::from_environment()?;
        self.loaded
            .resolve_artifact_macros(config.as_ref(), false, Some(cache), None, None)
    }

    /// Encoded bytes retained by this closure, including server/private parts.
    /// The loader has already checked their total against `MAX_OLEAN_BYTES`.
    pub(in crate::source_check) fn artifact_bytes(&self) -> usize {
        self.loaded
            .oleans
            .get()
            .into_iter()
            .flatten()
            .flat_map(|module| &module.parts)
            .map(OleanPartBytes::len)
            .sum()
    }

    pub(in crate::source_check) fn read(
        roots: &[Name],
        root: &Path,
        sources: &[Vec<u8>],
    ) -> Result<Self, Failure> {
        let started = std::time::SystemTime::now();
        let oleans = load_olean_closure(roots, root)?;
        let stamp = editor::ClosureStamp::take(roots, &oleans, started);
        let inputs: Vec<fln::OleanModuleInput<'_>> = oleans
            .iter()
            .map(|import| {
                let [exported, server, private] = &import.parts;
                fln::OleanModuleInput {
                    name: &import.name,
                    artifact: exported,
                    server_artifact: (!server.is_empty()).then_some(server.as_slice()),
                    private_artifact: (!private.is_empty()).then_some(private.as_slice()),
                }
            })
            .collect();
        let identity = fln::source_check::modules::reuse::ImportClosureKey::compute(
            &inputs,
            roots,
            &fln::KVMap::new(),
            fln::source_check::modules::reuse::CheckerIdentity::of_executable(
                b"fln.editor-import-world/1",
            ),
        )
        .digest();
        drop(inputs);
        Ok(Self {
            identity,
            stamp,
            loaded: Loaded {
                inputs: Inputs::Files(Vec::new()),
                total_bytes: 0,
                source_root: root.to_path_buf(),
                oleans: std::sync::OnceLock::from(oleans),
                olean_roots: roots.to_vec(),
                consumer: Consumer::of_sources(sources),
            },
        })
    }

    /// Admit the world, or re-prove an earlier admission's record, under `posture`.
    pub(in crate::source_check) fn admit(
        &self,
        jobs: std::num::NonZeroUsize,
        posture: ImportPosture,
        macros: Option<&macros::Prepared>,
    ) -> Result<(SourceOleanImport, ImportPostureReport), Failure> {
        let (_, base) = self.loaded.base_engine(
            || Err(Failure::input("an .olean world has no seed")),
            jobs,
            posture,
            macros,
        )?;
        let base = base.ok_or_else(|| Failure::input("an .olean world has no modules"))?;
        Ok((base.receipt, base.report))
    }
}

/// One external `.olean` module as a build input (bead `franken_lean-z8j.1.2`).
pub(crate) struct ExternalInput {
    pub(crate) name: Name,
    /// `Domain::ArtifactClosureComponent` over every part, each length-prefixed and
    /// marked present or absent.
    pub(crate) digest: fln_hash::domain::Digest,
    pub(crate) imports: Vec<Name>,
}

/// The external `.olean` closure of `roots`, as `lake build` resolves it: read and
/// digested, never admitted. Build provenance and `fln build explain` compare these.
pub(crate) fn external_inputs(
    roots: &[Name],
    source_root: &Path,
) -> Result<Vec<ExternalInput>, String> {
    read_olean_closure(roots, source_root, |module, imports| {
        let mut hasher =
            fln_hash::domain::DomainHasher::new(fln_hash::domain::Domain::ArtifactClosureComponent);
        hasher.update(b"fln.lake-external-olean/1\0");
        for (index, part) in module.parts.iter().enumerate() {
            // The base part is always read. Companions are absent when empty.
            let present = index == 0 || !part.is_empty();
            hasher.update(&[u8::from(present)]);
            hasher.update(&u64::try_from(part.len()).unwrap_or(u64::MAX).to_le_bytes());
            hasher.update(part);
        }
        ExternalInput {
            name: module.name,
            digest: hasher.finalize(),
            imports: imports.to_vec(),
        }
    })
    .map_err(|failure| failure.detail)
}

/// The posture fields of an import report, for the Lake build report.
pub(crate) fn posture_json(report: &ImportPostureReport) -> String {
    reuse::json_fields(report)
}

/// One human sentence naming the posture an import was obtained under.
pub(crate) fn posture_sentence(report: &ImportPostureReport) -> String {
    reuse::sentence(report)
}

pub(super) fn validate_component(component: &str) -> Result<(), Failure> {
    if component.is_empty()
        || matches!(component, "." | "..")
        || component.ends_with(['.', ' '])
        || component.chars().any(|c| {
            c.is_control() || matches!(c, '/' | '\\' | ':' | '<' | '>' | '"' | '|' | '?' | '*')
        })
    {
        return Err(Failure::input(
            "source module name contains an unsafe filesystem component",
        ));
    }
    let mut parts = Path::new(component).components();
    if !matches!(parts.next(), Some(std::path::Component::Normal(_))) || parts.next().is_some() {
        return Err(Failure::input(
            "source module name is not a single filesystem component",
        ));
    }
    Ok(())
}

pub(super) fn module_path(root: &Path, name: &Name) -> Result<PathBuf, Failure> {
    checked_module_path(root, name, false)
}

fn checked_module_path(
    root: &Path,
    name: &Name,
    allow_missing_final: bool,
) -> Result<PathBuf, Failure> {
    let mut cursor = name.clone();
    let mut components = Vec::new();
    while !cursor.is_anonymous() {
        if components.len() >= MAX_NAME_DEPTH {
            return Err(Failure::resource("source module name depth exceeds 128"));
        }
        let LeafView::Str(component) = cursor.leaf_view() else {
            return Err(Failure::input(
                "source module names require textual components",
            ));
        };
        validate_component(component)?;
        components.push(component.to_owned());
        cursor = cursor.parent();
    }
    if components.is_empty() {
        return Err(Failure::input("source module name must not be anonymous"));
    }
    components.reverse();
    let last = components.len() - 1;
    let mut path = root.to_path_buf();
    for (index, component) in components.into_iter().enumerate() {
        // Append, do not replace an extension: «A.B» names the literal A.B.lean.
        path.push(if index == last {
            format!("{component}.lean")
        } else {
            component
        });
        let metadata = match std::fs::symlink_metadata(&path) {
            Ok(metadata) => metadata,
            Err(error)
                if allow_missing_final
                    && index == last
                    && error.kind() == std::io::ErrorKind::NotFound =>
            {
                return Ok(path);
            }
            Err(error) => return Err(Failure::io(&path, error)),
        };
        if metadata.file_type().is_symlink() {
            return Err(Failure::input(format!(
                "refusing symlink in source import {}",
                path.display()
            )));
        }
        if (index == last && !metadata.is_file()) || (index != last && !metadata.is_dir()) {
            return Err(Failure::input(format!(
                "source import has the wrong file kind: {}",
                path.display()
            )));
        }
    }
    Ok(path)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_olean::region::OleanView;

    struct Directory(PathBuf);

    impl Directory {
        fn create(path: PathBuf) -> std::io::Result<Self> {
            std::fs::create_dir(&path)?;
            Ok(Self(path))
        }

        fn fresh() -> std::io::Result<Self> {
            use std::sync::atomic::{AtomicUsize, Ordering};
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            loop {
                let path = std::env::temp_dir().join(format!(
                    "fln-main-import-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed)
                ));
                match Self::create(path) {
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    result => return result,
                }
            }
        }
    }

    impl Drop for Directory {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn failed_fixture_creation_preserves_an_existing_directory() {
        let directory = Directory::fresh().unwrap();
        let marker = directory.0.join("retained");
        std::fs::write(&marker, b"original owner").unwrap();
        let error = Directory::create(directory.0.clone())
            .err()
            .expect("an existing directory cannot become a new fixture's property");
        assert_eq!(error.kind(), std::io::ErrorKind::AlreadyExists);
        assert_eq!(std::fs::read(&marker).unwrap(), b"original owner");
    }

    #[test]
    fn main_loader_keeps_original_sources_and_implicit_init_edges_per_module() {
        // This checks filesystem discovery only. The empty local Init module
        // supplies no declarations and is never used as a native IO fixture.
        let directory = Directory::fresh().unwrap();
        let path = directory.0.join("Main.lean");
        let init = b"prelude\n".to_vec();
        let local = b"-- ordinary dependency\n".to_vec();
        std::fs::write(directory.0.join("Init.lean"), &init).unwrap();
        std::fs::write(directory.0.join("Local.lean"), &local).unwrap();

        let source = b"-- original UTF-8: \xce\xbb\n".to_vec();
        std::fs::write(&path, &source).unwrap();
        let loaded = load_lean(
            std::slice::from_ref(&path),
            vec![source.clone()],
            source.len(),
            4096,
        )
        .unwrap_or_else(|error| panic!("{}: {}", error.class, error.detail));
        let Inputs::Modules {
            ref names,
            ref sources,
        } = loaded.inputs
        else {
            panic!("main needs a module graph");
        };
        assert_eq!(
            *names,
            [
                Name::from_components(["_stdin"]),
                Name::from_components(["Init"])
            ]
        );
        let canonical_dir = std::fs::canonicalize(&directory.0).unwrap();
        let canonical_entry = std::fs::canonicalize(&path).unwrap();
        assert_eq!(
            lean_entry_module_name(&canonical_entry, Some(&canonical_dir)),
            Name::from_components(["Main"])
        );
        assert_eq!(
            lean_entry_module_name(&canonical_entry, None),
            Name::from_components(["_stdin"])
        );
        assert!(required_lean_entry_module_name(&canonical_entry, None).is_err());
        assert_eq!(
            required_lean_entry_module_name(
                &canonical_dir.join("_stdin.lean"),
                Some(&canonical_dir)
            )
            .unwrap(),
            Name::from_components(["_stdin"])
        );
        assert_eq!(*sources, [source.clone(), init.clone()]);
        assert_eq!(loaded.total_bytes, source.len() + init.len());
        assert!(loaded.oleans().unwrap().is_empty());
        assert!(matches!(
            load(
                std::slice::from_ref(&path),
                vec![source.clone()],
                source.len(),
                SourceBudget::with_bytes(4096)
            )
            .unwrap_or_else(|error| panic!("{}: {}", error.class, error.detail))
            .inputs,
            Inputs::Files(_)
        ));

        // Prelude applies to this file; its ordinary dependency still imports
        // Init. No prefix is inserted into either file's byte stream.
        let source = b"prelude\nimport Local\n".to_vec();
        std::fs::write(&path, &source).unwrap();
        let loaded = load_lean(
            std::slice::from_ref(&path),
            vec![source.clone()],
            source.len(),
            4096,
        )
        .unwrap_or_else(|error| panic!("{}: {}", error.class, error.detail));
        let Inputs::Modules { names, sources } = loaded.inputs else {
            panic!("expected graph");
        };
        assert_eq!(
            names,
            [
                Name::from_components(["_stdin"]),
                Name::from_components(["Local"]),
                Name::from_components(["Init"])
            ]
        );
        assert_eq!(sources, [source.clone(), local.clone(), init.clone()]);
        let error = load_lean(
            &[path],
            vec![source.clone()],
            source.len(),
            source.len() + local.len() + init.len() - 1,
        )
        .err()
        .unwrap();
        assert_eq!(error.class, "resource");
        assert_eq!(error.exit, 3);
    }

    /// The capture ceiling check-source gives the importer must hold the
    /// pinned `Init` closure's extension payloads, or `import Init` is a
    /// resource refusal that no flag can lift.
    #[test]
    fn the_source_import_capture_ceiling_holds_the_pinned_init_closure() {
        let Some(lib) = std::env::var_os("FLN_REFERENCE_LIB")
            .map(std::path::PathBuf::from)
            .or_else(|| {
                std::env::var_os("HOME").map(|home| {
                    std::path::PathBuf::from(home)
                        .join(".elan/toolchains")
                        .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                        .join("lib/lean")
                })
            })
            .filter(|lib| lib.join("Init/Prelude.olean").is_file())
        else {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "FLN_REQUIRE_REFERENCE is set but the pinned Reference Init is absent"
            );
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        let limits = fln::source_check::modules::imported::SourceOleanImportLimits::new(
            fln::OleanCheckLimits::new(
                MAX_OLEAN_BYTES,
                fln::Budget::for_stack_bytes(OLEAN_CHECK_KERNEL_STACK_BYTES),
            ),
        );
        let mut modules = vec![lib.join("Init.olean")];
        let mut directories = vec![lib.join("Init")];
        while let Some(directory) = directories.pop() {
            for entry in std::fs::read_dir(&directory).expect("pinned Init directory") {
                let path = entry.expect("pinned Init entry").path();
                if path.is_dir() {
                    directories.push(path);
                } else if path
                    .extension()
                    .is_some_and(|extension| extension == "olean")
                {
                    modules.push(path);
                }
            }
        }
        let mut captured = 0usize;
        for module in &modules {
            let exported = std::fs::read(module).expect("pinned .olean");
            let parts = (
                std::fs::read(module.with_extension("olean.server")),
                std::fs::read(module.with_extension("olean.private")),
            );
            let blocks = match parts {
                (Ok(server), Ok(private)) => {
                    OleanView::parse_with_dependencies(&private, &[&exported, &server])
                        .and_then(|view| view.extension_payloads(limits.capture, usize::MAX))
                }
                _ => OleanView::parse(&exported)
                    .and_then(|view| view.extension_payloads(limits.capture, usize::MAX)),
            }
            .unwrap_or_else(|error| panic!("{}: {error}", module.display()));
            captured += blocks
                .iter()
                .flat_map(|block| &block.entries)
                .map(Vec::len)
                .sum::<usize>();
        }
        assert!(modules.len() > 500, "found {} Init modules", modules.len());
        assert!(
            captured > 64 * 1024 * 1024,
            "Init captures {captured} bytes; the former fixed 64 MiB ceiling held more"
        );
        assert!(
            captured <= limits.max_capture_bytes,
            "Init captures {captured} bytes but the ceiling is {}",
            limits.max_capture_bytes
        );
    }
}
