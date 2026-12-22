//! Single checked-module declaration view shared by `fln docs`, `fln search`,
//! `fln diff --source`, `fln diff --merge`, and Envoy MCP (`fln serve-mcp`).
//!
//! Every consumer enters through this admission-only module pipeline rather than
//! raw command execution (`execute_source_commands_with_checks`):
//! - Module headers (`prelude`, `import`, `module`) are parsed and checked intact
//!   — never stripped and never silently seeded with `Init` or a synthetic prelude.
//! - Local source imports and `.olean` imports on `LEAN_PATH` (or the pinned
//!   toolchain) are resolved under the requested [`ImportPosture`] and bounded
//!   closure limits.
//! - User `#eval` commands are never executed during inspection.
//! - Only the target entry module's own admitted declarations are exposed,
//!   preserving authored source spans, doc comments, local privacy, simp/instance
//!   attributes, per-module logical roots, and import-closure invalidation digests.

use super::imports::{
    self, Failure, MAX_IMPORTS, MAX_MODULES, editor::project::Project, local_source_exists,
    metadata::ordered_roots, module_path, require_olean_roots_present, validate_component,
};
use crate::{
    CAPABILITY_NOT_IMPLEMENTED_EXIT, SOURCE_RUN_KERNEL_STACK_BYTES, read_bounded,
    source_position_at,
};
use fln::source_check::inspect::{DocumentSymbolLimits, SourceCheckedDeclarationOrigin};
use fln::source_check::modules::reuse::{ImportPosture, ImportPostureReport};
use fln::source_check::modules::{
    SourceModuleCacheLimits, SourceModuleCheckError, SourceModuleCheckLimits, SourceModuleSession,
    entry_declaration_facts, is_private_declaration_name, parse_source_header,
    validate_source_header,
};
use fln::{
    CancellationProbe, ConstantInfo, Engine, Environment, KVMap, LogicalRoot, Name, Outcome,
    SourceCheckLimits, SourceModuleInput,
};
use fln_core::pos::Position;
use fln_hash::domain::{Domain, DomainHasher};
use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;
use std::ops::Range;
use std::path::{Path, PathBuf};

/// Options controlling bounded, cancellable, posture-aware checked-module inspection.
#[derive(Clone, Copy)]
pub(crate) struct CheckedModuleOptions<'a> {
    pub(crate) max_bytes: usize,
    pub(crate) jobs: NonZeroUsize,
    pub(crate) posture: ImportPosture,
    pub(crate) cancellation: Option<&'a dyn CancellationProbe>,
}

/// Initial environment seed on which a checked module is elaborated.
///
/// Checked modules always start from [`BaseSeed::Empty`] (plus their explicit
/// declared imports); legacy headerless `check-source` runs may use
/// [`BaseSeed::CoercionSeed`]. Roots across differing seeds are never comparable
/// or reusable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BaseSeed {
    Empty,
    #[allow(dead_code)] // Constructed in cross-context root-reuse tests and legacy comparisons.
    CoercionSeed,
}

impl BaseSeed {
    pub(crate) const fn label(self) -> &'static str {
        match self {
            Self::Empty => "empty",
            Self::CoercionSeed => "coercion-seed",
        }
    }
}

/// Canonical identity of a checked module view. Logical roots across two views
/// are comparable and reusable ONLY when `seed`, `module_name`, and `posture`
/// all match.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ModuleIdentity {
    pub(crate) seed: BaseSeed,
    pub(crate) module_name: Name,
    pub(crate) posture: ImportPosture,
}

impl ModuleIdentity {
    /// Returns `true` iff a logical root computed under `other` is eligible for
    /// comparison or reuse under `self` (identical seed, module name, and posture).
    pub(crate) fn can_reuse_root_from(&self, other: &Self) -> bool {
        self.seed == other.seed
            && self.module_name == other.module_name
            && self.posture == other.posture
    }
}

/// Authored UTF-8 source extent and identifier span of an admitted declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CheckedDeclarationOrigin {
    pub(crate) range: Range<usize>,
    pub(crate) selection_range: Range<usize>,
    pub(crate) start_pos: Position,
    pub(crate) end_pos: Position,
}

/// One declaration admitted by the entry module itself (never an imported constant).
#[derive(Debug, Clone)]
pub(crate) struct CheckedModuleDeclaration {
    /// Exact admitted constant name in the kernel environment (including
    /// `_private.<module>.0.<name>` for private declarations).
    pub(crate) admitted_name: Name,
    /// User-facing display name (with this module's private prefix stripped).
    pub(crate) display_name: Name,
    /// Admitted kernel constant info.
    pub(crate) info: ConstantInfo,
    /// Explicit authored span when this declaration has a direct source origin;
    /// `None` for generated auxiliaries such as `T.rec` or `T.casesOn`.
    pub(crate) origin: Option<CheckedDeclarationOrigin>,
    /// Optional Lean doc comment (`/-- ... -/` or `add_decl_doc`).
    pub(crate) docstring: Option<String>,
    /// True if private to this module (`private` or unexported in `module`).
    pub(crate) is_private: bool,
    /// True if registered in `@[simp]` in the checked environment.
    pub(crate) is_simp: bool,
    /// True if registered as a typeclass instance in the checked environment.
    pub(crate) is_instance: bool,
}

/// Single authoritative view of a checked Lean module and its own declarations.
#[derive(Debug)]
pub(crate) struct CheckedModuleView {
    pub(crate) identity: ModuleIdentity,
    pub(crate) origin_label: String,
    pub(crate) source: String,
    pub(crate) prelude: bool,
    /// Direct imports declared in the entry module's header (in declared order).
    pub(crate) declared_imports: Vec<Name>,
    /// Local source modules checked as dependencies (in topological order, excluding entry).
    pub(crate) local_dependencies: Vec<Name>,
    /// External `.olean` import roots admitted for this module.
    pub(crate) external_import_roots: Vec<Name>,
    /// Import posture report when any external `.olean` closure was admitted.
    pub(crate) import_posture_report: Option<ImportPostureReport>,
    /// Module-level `/-! ... -/` docstrings extracted from `source`.
    pub(crate) module_docstrings: Vec<String>,
    /// Logical root of the imported environment immediately before checking the entry.
    pub(crate) imported_logical_root: LogicalRoot,
    /// Per-module logical root after admitting the entry module.
    pub(crate) logical_root: LogicalRoot,
    /// Digest binding `(module_name, posture, header flags, declared_imports,
    /// imported_logical_root, external_closure_digest)` for import-only invalidation.
    pub(crate) import_closure_digest: [u8; 32],
    /// Checked final environment (retained for reading referenced imported
    /// constants during diff/merge without ever leaking them into `declarations`).
    pub(crate) environment: Environment,
    /// ONLY the entry module's own admitted declarations (authored in source order,
    /// followed by entry-owned generated auxiliaries in deterministic kernel order).
    pub(crate) declarations: Vec<CheckedModuleDeclaration>,
    pub(crate) total_source_bytes: usize,
}

impl CheckedModuleView {
    /// Logical roots may only be compared when seed, module identity, and posture match.
    pub(crate) fn can_compare_logical_root_with(&self, other: &Self) -> bool {
        self.identity.can_reuse_root_from(&other.identity)
    }

    pub(crate) fn seed_label(&self) -> &'static str {
        self.identity.seed.label()
    }

    pub(crate) fn posture_label(&self) -> &'static str {
        posture_label(self.identity.posture)
    }

    /// Exact logical root bytes of this checked module.
    pub(crate) fn logical_root_bytes(&self) -> [u8; 32] {
        self.logical_root.0.0
    }
}

/// Typed failure returned by [`check_file`] / [`check_inline`].
///
/// Resource exhaustion (`resource`), cancellation (`cancelled`), inconclusive
/// checks (`inconclusive`), internal faults (`internal-fault`), capability gaps
/// (`capability`), and unavailable/IO inputs (`io`) remain distinct and are
/// never collapsed into a proof rejection or silent success.
#[derive(Debug, Clone)]
pub(crate) struct CheckedModuleError {
    /// Exact underlying diagnostic class (`elaboration`, `kernel-rejection`,
    /// `input`, `io`, `resource`, `inconclusive`, `cancelled`, `internal-fault`, `capability`).
    pub(crate) diagnostic_class: &'static str,
    /// Consumer-facing class: maps exit-1 check/parse/import rejections to
    /// `"check-rejected"` for CLI contract consistency while keeping non-rejection
    /// classes (`io`, `resource`, `inconclusive`, `cancelled`, `internal-fault`, `capability`)
    /// verbatim.
    pub(crate) consumer_class: &'static str,
    pub(crate) detail: String,
    pub(crate) authoritative: bool,
    pub(crate) exit_code: u8,
}

impl CheckedModuleError {
    fn from_parts(
        origin: &str,
        diagnostic_class: &'static str,
        detail: String,
        authoritative: bool,
        exit_code: u8,
    ) -> Self {
        let consumer_class = match exit_code {
            1 => "check-rejected",
            _ => diagnostic_class,
        };
        let detail = if detail.starts_with(origin) {
            detail
        } else {
            format!("{origin}: {detail}")
        };
        Self {
            diagnostic_class,
            consumer_class,
            detail,
            authoritative,
            exit_code,
        }
    }

    fn from_failure(origin: &str, failure: Failure) -> Self {
        Self::from_parts(
            origin,
            failure.class,
            failure.detail,
            failure.authority,
            failure.exit,
        )
    }

    fn from_module_error(origin: &str, error: SourceModuleCheckError) -> Self {
        let (class, authority, exit) = error.disposition();
        Self::from_parts(origin, class, error.to_string(), authority, exit)
    }

    fn cancelled(origin: &str, stage: &str) -> Self {
        Self::from_parts(
            origin,
            "cancelled",
            format!("source module check cancelled ({stage})"),
            false,
            3,
        )
    }

    pub(crate) fn is_cancelled(&self) -> bool {
        self.diagnostic_class == "cancelled"
    }

    pub(crate) fn is_incomplete(&self) -> bool {
        matches!(
            self.diagnostic_class,
            "resource" | "inconclusive" | "cancelled" | "io"
        )
    }
}

pub(crate) const fn posture_label(posture: ImportPosture) -> &'static str {
    match posture {
        ImportPosture::Recheck => "recheck",
        ImportPosture::ReuseVerified => "reuse-verified",
    }
}

/// Closure of an entry source module plus its local source imports and external
/// `.olean` import roots, prior to admission.
struct LoadedModuleClosure {
    entry_name: Name,
    origin_label: String,
    source_root: PathBuf,
    names: Vec<Name>,
    sources: Vec<Vec<u8>>,
    total_bytes: usize,
    prelude: bool,
    module_system: bool,
    declared_imports: Vec<Name>,
    olean_roots: Vec<Name>,
}

/// Check a `.lean` file on disk through the admission-only module and import path.
pub(crate) fn check_file(
    path: &Path,
    options: CheckedModuleOptions<'_>,
) -> Result<CheckedModuleView, CheckedModuleError> {
    check_file_with_trace(path, options, None)
}

/// Check a `.lean` file on disk while optionally attaching an observer-only
/// Palimpsest [`fln_core::trace_port::TraceSinkHandle`] (plan §15).
pub(crate) fn check_file_with_trace(
    path: &Path,
    options: CheckedModuleOptions<'_>,
    trace_sink: Option<fln_core::trace_port::TraceSinkHandle>,
) -> Result<CheckedModuleView, CheckedModuleError> {
    let origin = path.display().to_string();
    if options
        .cancellation
        .is_some_and(CancellationProbe::is_cancelled)
    {
        return Err(CheckedModuleError::cancelled(&origin, "before-read"));
    }
    let bytes = read_bounded(path, options.max_bytes, "Lean source").map_err(|error| {
        let class = error.class();
        let exit = error.exit_code();
        // Missing/unreadable filesystem inputs stay distinct from proof rejections.
        let (diag, consumer, code) = if class == "input" {
            ("io", "io", 2)
        } else {
            (class, class, exit)
        };
        CheckedModuleError {
            diagnostic_class: diag,
            consumer_class: consumer,
            detail: format!("{origin}: {error}"),
            authoritative: false,
            exit_code: code,
        }
    })?;
    if std::str::from_utf8(&bytes).is_err() {
        return Err(CheckedModuleError::from_parts(
            &origin,
            "capability",
            "source is not valid UTF-8".to_owned(),
            false,
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        ));
    }
    let loaded = load_file_closure(path, bytes, options.max_bytes)
        .map_err(|failure| CheckedModuleError::from_failure(&origin, failure))?;
    check_loaded_closure(loaded, options, trace_sink)
}

/// Check inline Lean source text (used by Envoy MCP `fln_check_source` and unit
/// tests) through the exact same admission-only module path.
///
/// Headers (`prelude`, `import ...`, `module`) are parsed intact — never
/// stripped and never silently seeded with `Init`. External `.olean` imports
/// resolve from `LEAN_PATH` (or the pinned toolchain) under `options.posture`;
/// local filesystem source imports are not loaded for inline buffers.
pub(crate) fn check_inline(
    source: &str,
    module_name: Name,
    options: CheckedModuleOptions<'_>,
) -> Result<CheckedModuleView, CheckedModuleError> {
    check_inline_with_trace(source, module_name, options, None)
}

/// Check inline Lean source text while optionally attaching an observer-only
/// Palimpsest [`fln_core::trace_port::TraceSinkHandle`] (plan §15).
pub(crate) fn check_inline_with_trace(
    source: &str,
    module_name: Name,
    options: CheckedModuleOptions<'_>,
    trace_sink: Option<fln_core::trace_port::TraceSinkHandle>,
) -> Result<CheckedModuleView, CheckedModuleError> {
    let origin = module_name.to_display_string();
    if options
        .cancellation
        .is_some_and(CancellationProbe::is_cancelled)
    {
        return Err(CheckedModuleError::cancelled(&origin, "before-inline"));
    }
    if source.len() > options.max_bytes {
        return Err(CheckedModuleError::from_parts(
            &origin,
            "resource",
            format!(
                "inline Lean source exceeded the {}-byte input limit ({} bytes)",
                options.max_bytes,
                source.len()
            ),
            false,
            3,
        ));
    }
    let bytes = source.as_bytes().to_vec();
    let mut header = parse_source_header(&bytes).map_err(|error| {
        let (class, authority, exit) = fln::source_check::classify_parse_error(&error);
        CheckedModuleError::from_parts(&origin, class, error.to_string(), authority, exit)
    })?;
    validate_source_header(&module_name, &header)
        .map_err(|error| CheckedModuleError::from_module_error(&origin, error))?;
    let declared_imports = header.imports.clone();
    if !header.prelude {
        header.imports.insert(0, Name::from_components(["Init"]));
    }
    if header.imports.len() > MAX_IMPORTS {
        return Err(CheckedModuleError::from_parts(
            &origin,
            "resource",
            "source import count exceeds 4096".to_owned(),
            false,
            3,
        ));
    }
    let mut source_imports = BTreeMap::new();
    source_imports.insert(module_name.clone(), header.imports);
    let olean_roots = ordered_roots(&source_imports, std::slice::from_ref(&module_name));
    let source_root = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    require_olean_roots_present(&olean_roots, &source_root)
        .map_err(|failure| CheckedModuleError::from_failure(&origin, failure))?;
    let loaded = LoadedModuleClosure {
        entry_name: module_name.clone(),
        origin_label: origin,
        source_root,
        names: vec![module_name],
        sources: vec![bytes],
        total_bytes: source.len(),
        prelude: header.prelude,
        module_system: header.module_system,
        declared_imports,
        olean_roots,
    };
    check_loaded_closure(loaded, options, trace_sink)
}

fn load_file_closure(
    entry: &Path,
    entry_bytes: Vec<u8>,
    max_bytes: usize,
) -> Result<LoadedModuleClosure, Failure> {
    let entry_header = parse_source_header(&entry_bytes)
        .map_err(|error| Failure::parse(format!("{}: {error}", entry.display()), &error))?;
    let parent = entry
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let canonical_parent = std::fs::canonicalize(parent).map_err(|e| Failure::io(parent, e))?;
    let entry_path = std::fs::canonicalize(entry).map_err(|e| Failure::io(entry, e))?;
    let discovered = Project::discover(&entry_path)?;
    let requires_lean_module =
        !entry_header.imports.is_empty() || entry_header.module_system || discovered.is_some();
    if requires_lean_module && entry.extension().and_then(|s| s.to_str()) != Some("lean") {
        return Err(Failure::input(
            "a source module entry must have a .lean extension",
        ));
    }
    let (project, entry_name, root) = match discovered {
        Some((project, name)) => {
            let root = project.root.clone();
            (Some(project), name, root)
        }
        None => {
            if !entry_path.starts_with(&canonical_parent) {
                return Err(Failure::input("source entry escaped its module root"));
            }
            let stem = entry
                .file_stem()
                .and_then(|s| s.to_str())
                .filter(|s| !s.is_empty());
            let name = match stem {
                Some(stem) if validate_component(stem).is_ok() => Name::from_components([stem]),
                Some(stem) if requires_lean_module => {
                    validate_component(stem)?;
                    unreachable!()
                }
                None if requires_lean_module => {
                    return Err(Failure::input(
                        "the source module entry needs a UTF-8 file name",
                    ));
                }
                _ => Name::from_components(["__document"]),
            };
            (None, name, canonical_parent)
        }
    };

    let mut total_bytes = entry_bytes.len();
    let mut names = vec![entry_name.clone()];
    let mut sources = vec![entry_bytes];
    let mut by_name = BTreeMap::from([(entry_name.clone(), 0usize)]);
    let mut by_path = BTreeMap::from([(entry_path.clone(), entry_name.clone())]);
    let mut olean_roots: Vec<Name> = Vec::new();
    let mut source_imports: BTreeMap<Name, Vec<Name>> = BTreeMap::new();
    let mut import_rows = 0usize;
    let mut entry_declared_imports = Vec::new();
    let mut cursor = 0usize;

    while cursor < sources.len() {
        let mut header = parse_source_header(&sources[cursor]).map_err(|error| {
            Failure::parse(
                format!("module `{}`: {error}", names[cursor].to_display_string()),
                &error,
            )
        })?;
        validate_source_header(&names[cursor], &header).map_err(|error| {
            let (class, authority, exit) = error.disposition();
            Failure::new(class, &error.to_string(), authority, exit)
        })?;
        if cursor == 0 {
            entry_declared_imports = header.imports.clone();
        }
        // Every module without `prelude` imports `Init`, exactly as the `lean` door reads it.
        if !header.prelude {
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
            let owner_root = project
                .as_ref()
                .map(|proj| proj.source_root(&name))
                .transpose()?
                .flatten();
            let lookup_root = owner_root.unwrap_or(&root);
            let is_local = if project.is_some() && owner_root.is_none() {
                false
            } else {
                local_source_exists(lookup_root, &name)?
            };
            if !is_local {
                olean_roots.push(name);
                continue;
            }
            if sources.len() >= MAX_MODULES {
                return Err(Failure::resource("source module count exceeds 256"));
            }
            let path = module_path(lookup_root, &name)?;
            let canonical = std::fs::canonicalize(&path).map_err(|e| Failure::io(&path, e))?;
            if !canonical.starts_with(lookup_root) {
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
            let bytes = imports::read_source_import(&path, &mut total_bytes, max_bytes)?;
            by_name.insert(name.clone(), sources.len());
            by_path.insert(canonical, name.clone());
            names.push(name);
            sources.push(bytes);
        }
        cursor += 1;
    }

    let olean_roots = ordered_roots(&source_imports, &names[..1]);
    require_olean_roots_present(&olean_roots, &root)?;

    Ok(LoadedModuleClosure {
        entry_name,
        origin_label: entry.display().to_string(),
        source_root: root,
        names,
        sources,
        total_bytes,
        prelude: entry_header.prelude,
        module_system: entry_header.module_system,
        declared_imports: entry_declared_imports,
        olean_roots,
    })
}

fn check_loaded_closure(
    loaded: LoadedModuleClosure,
    options: CheckedModuleOptions<'_>,
    trace_sink: Option<fln_core::trace_port::TraceSinkHandle>,
) -> Result<CheckedModuleView, CheckedModuleError> {
    let origin = loaded.origin_label.clone();
    if options
        .cancellation
        .is_some_and(CancellationProbe::is_cancelled)
    {
        return Err(CheckedModuleError::cancelled(&origin, "before-preflight"));
    }

    let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(
        SOURCE_RUN_KERNEL_STACK_BYTES,
    ));
    let mut source_limits = SourceCheckLimits::new(admission);
    source_limits.max_bytes = options.max_bytes;
    source_limits.worker_threads = options.jobs.get();
    let module_limits = SourceModuleCheckLimits::new(source_limits);

    let inputs: Vec<SourceModuleInput<'_>> = loaded
        .names
        .iter()
        .zip(&loaded.sources)
        .map(|(name, source)| SourceModuleInput { name, source })
        .collect();

    // Refuse syntax/header failures before spending work admitting `.olean` imports.
    fln::source_check::modules::execution::preflight_lean_source_program(&inputs, module_limits)
        .map_err(|error| CheckedModuleError::from_module_error(&origin, error))?;

    if options
        .cancellation
        .is_some_and(CancellationProbe::is_cancelled)
    {
        return Err(CheckedModuleError::cancelled(&origin, "before-imports"));
    }

    let admitted_base = imports::load_build_base_with_cancel(
        &loaded.olean_roots,
        &loaded.source_root,
        options.jobs,
        options.posture,
        imports::Consumer::of_sources(&loaded.sources),
        options.cancellation,
    )
    .map_err(|failure| CheckedModuleError::from_failure(&origin, failure))?;

    let (mut session, posture_report, external_closure_digest) = match admitted_base {
        Some(base) => (
            SourceModuleSession::from_lean_imports(
                base.receipt,
                KVMap::new(),
                module_limits,
                SourceModuleCacheLimits {
                    max_modules: MAX_MODULES,
                    max_source_bytes: options.max_bytes.max(4 * 1024 * 1024),
                },
            ),
            Some(base.report),
            base.closure_digest.0,
        ),
        None => (
            SourceModuleSession::new(
                Engine::from_environment(Environment::new()),
                KVMap::new(),
                module_limits,
                SourceModuleCacheLimits {
                    max_modules: MAX_MODULES,
                    max_source_bytes: options.max_bytes.max(4 * 1024 * 1024),
                },
            ),
            None,
            [0u8; 32],
        ),
    };

    if trace_sink.is_some() {
        session.set_trace_sink(trace_sink);
    }

    let session_check = match session
        .check_with_cancel(&inputs, &loaded.entry_name, options.cancellation)
        .map_err(|error| CheckedModuleError::from_module_error(&origin, error))?
    {
        Outcome::Complete(checked) => checked,
        Outcome::Inconclusive(reason) => {
            if matches!(
                reason.cause,
                fln_core::outcome::InconclusiveCause::Cancelled { .. }
            ) || options
                .cancellation
                .is_some_and(CancellationProbe::is_cancelled)
            {
                return Err(CheckedModuleError::cancelled(&origin, "during-check"));
            }
            let class = match reason.cause {
                fln_core::outcome::InconclusiveCause::ResourceExhausted { .. } => "resource",
                fln_core::outcome::InconclusiveCause::Unsupported { .. } => "capability",
                _ => "inconclusive",
            };
            let exit = if class == "capability" { 5 } else { 3 };
            return Err(CheckedModuleError::from_parts(
                &origin,
                class,
                format!("source check did not finish: {reason:?}"),
                false,
                exit,
            ));
        }
        Outcome::InternalFault(fault) => {
            return Err(CheckedModuleError::from_parts(
                &origin,
                "internal-fault",
                format!("source check faulted: {fault:?}"),
                false,
                4,
            ));
        }
    };

    if options
        .cancellation
        .is_some_and(CancellationProbe::is_cancelled)
    {
        return Err(CheckedModuleError::cancelled(&origin, "before-origins"));
    }

    let checked = session_check.checked;
    let doc_limits = DocumentSymbolLimits {
        max_source_bytes: options
            .max_bytes
            .max(DocumentSymbolLimits::default().max_source_bytes),
        max_modules: MAX_MODULES,
        ..DocumentSymbolLimits::default()
    };
    let raw_origins = match session
        .checked_declaration_origins_with_limits(&inputs, &loaded.entry_name, &checked, doc_limits)
        .map_err(|error| CheckedModuleError::from_module_error(&origin, error))?
    {
        Outcome::Complete(origins) => origins,
        Outcome::Inconclusive(reason) => {
            let class = match reason.cause {
                fln_core::outcome::InconclusiveCause::Cancelled { .. } => "cancelled",
                fln_core::outcome::InconclusiveCause::ResourceExhausted { .. } => "resource",
                fln_core::outcome::InconclusiveCause::Unsupported { .. } => "capability",
                _ => "inconclusive",
            };
            let exit = if class == "capability" { 5 } else { 3 };
            return Err(CheckedModuleError::from_parts(
                &origin,
                class,
                format!("locating declaration origins did not finish: {reason:?}"),
                false,
                exit,
            ));
        }
        Outcome::InternalFault(fault) => {
            return Err(CheckedModuleError::from_parts(
                &origin,
                "internal-fault",
                format!("locating declaration origins faulted: {fault:?}"),
                false,
                4,
            ));
        }
    };

    if options
        .cancellation
        .is_some_and(CancellationProbe::is_cancelled)
    {
        return Err(CheckedModuleError::cancelled(&origin, "before-publish"));
    }

    let entry_bytes = &loaded.sources[0];
    let source = String::from_utf8(entry_bytes.clone()).map_err(|_| {
        CheckedModuleError::from_parts(
            &origin,
            "capability",
            "source is not valid UTF-8".to_owned(),
            false,
            CAPABILITY_NOT_IMPLEMENTED_EXIT,
        )
    })?;
    let module_docstrings = extract_module_docstrings(&source);

    let env = checked.checked.engine.environment().clone();
    let facts = entry_declaration_facts(&env, &checked.entry_declarations);
    let owned_set: BTreeSet<&Name> = checked.entry_declarations.iter().collect();
    let exported_set: Option<BTreeSet<&Name>> = checked
        .entry_exported_declarations
        .as_ref()
        .map(|names| names.iter().collect());

    let mut origins_by_name: BTreeMap<Name, SourceCheckedDeclarationOrigin> = BTreeMap::new();
    let mut ordered_authored_names: Vec<Name> = Vec::new();
    for origin_item in raw_origins {
        if !owned_set.contains(&origin_item.admitted_name) {
            continue;
        }
        if !origins_by_name.contains_key(&origin_item.admitted_name) {
            ordered_authored_names.push(origin_item.admitted_name.clone());
        }
        origins_by_name.insert(origin_item.admitted_name.clone(), origin_item);
    }

    let mut emitted: BTreeSet<Name> = BTreeSet::new();
    let mut declarations: Vec<CheckedModuleDeclaration> =
        Vec::with_capacity(checked.entry_declarations.len());

    // 1. Authored declarations in exact source order, retaining spans & docstrings.
    for admitted_name in ordered_authored_names {
        if !emitted.insert(admitted_name.clone()) {
            continue;
        }
        let Some(info) = env.find(&admitted_name) else {
            continue;
        };
        let Some(origin_item) = origins_by_name.remove(&admitted_name) else {
            continue;
        };
        let start_pos = source_position_at(entry_bytes, origin_item.range.start)
            .unwrap_or(Position { line: 1, column: 0 });
        let end_pos = source_position_at(entry_bytes, origin_item.range.end).unwrap_or(start_pos);
        let is_private = origin_item.is_private
            || is_private_declaration_name(&admitted_name)
            || exported_set
                .as_ref()
                .is_some_and(|set| !set.contains(&admitted_name));
        declarations.push(CheckedModuleDeclaration {
            display_name: origin_item.display_name,
            info: info.clone(),
            origin: Some(CheckedDeclarationOrigin {
                range: origin_item.range,
                selection_range: origin_item.selection_range,
                start_pos,
                end_pos,
            }),
            docstring: origin_item.docstring,
            is_private,
            is_simp: facts.simp_names.contains(&admitted_name),
            is_instance: facts.instance_names.contains(&admitted_name),
            admitted_name,
        });
    }

    // 2. Remaining entry-owned constants (generated recursors, auxiliaries, macro
    //    products) in deterministic kernel order — still strictly owned by `entry`.
    for admitted_name in &checked.entry_declarations {
        if !emitted.insert(admitted_name.clone()) {
            continue;
        }
        let Some(info) = env.find(admitted_name) else {
            continue;
        };
        let is_private = is_private_declaration_name(admitted_name)
            || exported_set
                .as_ref()
                .is_some_and(|set| !set.contains(admitted_name));
        let display_name = checked.checked.scope.user_name(admitted_name);
        declarations.push(CheckedModuleDeclaration {
            admitted_name: admitted_name.clone(),
            display_name,
            info: info.clone(),
            origin: None,
            docstring: None,
            is_private,
            is_simp: facts.simp_names.contains(admitted_name),
            is_instance: facts.instance_names.contains(admitted_name),
        });
    }

    let local_dependencies: Vec<Name> = checked
        .module_order
        .into_iter()
        .filter(|name| name != &loaded.entry_name)
        .collect();

    let import_closure_digest = compute_import_closure_digest(
        &loaded.entry_name,
        options.posture,
        loaded.prelude,
        loaded.module_system,
        &loaded.declared_imports,
        checked.entry_imported_logical_root,
        external_closure_digest,
    );

    Ok(CheckedModuleView {
        identity: ModuleIdentity {
            seed: BaseSeed::Empty,
            module_name: loaded.entry_name,
            posture: options.posture,
        },
        origin_label: loaded.origin_label,
        source,
        prelude: loaded.prelude,
        declared_imports: loaded.declared_imports,
        local_dependencies,
        external_import_roots: loaded.olean_roots,
        import_posture_report: posture_report,
        module_docstrings,
        imported_logical_root: checked.entry_imported_logical_root,
        logical_root: checked.checked.result_logical_root,
        import_closure_digest,
        environment: env,
        declarations,
        total_source_bytes: loaded.total_bytes,
    })
}

fn compute_import_closure_digest(
    module_name: &Name,
    posture: ImportPosture,
    prelude: bool,
    module_system: bool,
    declared_imports: &[Name],
    imported_logical_root: LogicalRoot,
    external_closure_digest: [u8; 32],
) -> [u8; 32] {
    let mut hasher = DomainHasher::new(Domain::LogicalRoot);
    hasher.update(b"fln.checked-module.imports/1\0");
    let mod_str = module_name.to_display_string();
    hasher.update(&(mod_str.len() as u64).to_le_bytes());
    hasher.update(mod_str.as_bytes());
    hasher.update(&[match posture {
        ImportPosture::Recheck => 1,
        ImportPosture::ReuseVerified => 2,
    }]);
    hasher.update(&[u8::from(prelude), u8::from(module_system)]);
    hasher.update(&(declared_imports.len() as u64).to_le_bytes());
    for imp in declared_imports {
        let s = imp.to_display_string();
        hasher.update(&(s.len() as u64).to_le_bytes());
        hasher.update(s.as_bytes());
    }
    hasher.update(&imported_logical_root.0.0);
    hasher.update(&external_closure_digest);
    hasher.finalize().0
}

/// Extract top-level Lean module docstrings (`/-! ... -/`) while ignoring string
/// literals, raw string literals, char literals, line comments, and ordinary block
/// comments (including nested block comments).
pub(crate) fn extract_module_docstrings(source: &str) -> Vec<String> {
    let mut docs = Vec::new();
    let bytes = source.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        // Skip Lean raw string literals (`r"..."`, `r#"..."#`, ...) where backslashes are literal.
        if bytes[i] == b'r' {
            let prev_is_ident = i > 0 && {
                let p = bytes[i - 1];
                p.is_ascii_alphanumeric() || p == b'_' || p == b'\'' || p >= 0x80
            };
            if !prev_is_ident {
                let mut hashes = 0usize;
                while i + 1 + hashes < bytes.len() && bytes[i + 1 + hashes] == b'#' {
                    hashes += 1;
                }
                if i + 1 + hashes < bytes.len() && bytes[i + 1 + hashes] == b'"' {
                    i += 2 + hashes;
                    while i < bytes.len() {
                        if bytes[i] == b'"'
                            && i + hashes < bytes.len()
                            && bytes[i + 1..i + 1 + hashes].iter().all(|&b| b == b'#')
                        {
                            i += 1 + hashes;
                            break;
                        }
                        i += 1;
                    }
                    continue;
                }
            }
        }
        // Skip Lean string literals so `"/-! ... -/"` inside code is never extracted.
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(bytes.len());
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Skip standalone character literals like `'"'` without confusing identifier prime suffixes.
        if bytes[i] == b'\'' {
            let prev_is_ident = i > 0 && {
                let p = bytes[i - 1];
                p.is_ascii_alphanumeric() || p == b'_' || p == b'\'' || p >= 0x80
            };
            if !prev_is_ident {
                if i + 3 < bytes.len() && bytes[i + 1] == b'\\' && bytes[i + 3] == b'\'' {
                    i += 4;
                    continue;
                }
                if i + 2 < bytes.len()
                    && bytes[i + 1] != b'\n'
                    && bytes[i + 1] != b'\''
                    && bytes[i + 2] == b'\''
                {
                    i += 3;
                    continue;
                }
            }
        }
        // Skip Lean `-- ...` line comments.
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Handle nested Lean block comments (`/- ... -/`), capturing only top-level `/-! ... -/`.
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            let is_module_doc = i + 2 < bytes.len() && bytes[i + 2] == b'!';
            let body_start = if is_module_doc { i + 3 } else { i + 2 };
            i = body_start;
            let mut depth = 1usize;
            while i + 1 < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    if depth == 0 && is_module_doc {
                        let body = source[body_start..i].trim();
                        if !body.is_empty() {
                            docs.push(body.to_owned());
                        }
                    }
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if depth > 0 {
                break;
            }
            continue;
        }
        i += 1;
    }
    docs
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

    struct ScratchDir(PathBuf);

    impl ScratchDir {
        fn new(tag: &str) -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "fln-checked-module-{tag}-{}-{id}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).expect("create scratch dir");
            Self(dir)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for ScratchDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    struct FlagCancel(AtomicBool);

    impl CancellationProbe for FlagCancel {
        fn is_cancelled(&self) -> bool {
            self.0.load(Ordering::Relaxed)
        }
    }

    fn default_opts<'a>(cancel: Option<&'a dyn CancellationProbe>) -> CheckedModuleOptions<'a> {
        CheckedModuleOptions {
            max_bytes: 1024 * 1024,
            jobs: NonZeroUsize::new(1).expect("nonzero"),
            posture: ImportPosture::Recheck,
            cancellation: cancel,
        }
    }

    #[test]
    fn literal_native_lake_base_and_dependent_module_preserve_spans_and_own_declarations_only() {
        let scratch = ScratchDir::new("native-lake-example");
        std::fs::create_dir_all(scratch.path().join("Proofs")).expect("mkdir Proofs");
        std::fs::write(
            scratch.path().join("lakefile.toml"),
            "name = \"checked_proofs\"\ndefaultTargets = [\"Proofs\"]\n\n[[lean_lib]]\nname = \"Proofs\"\n",
        )
        .expect("write lakefile.toml");
        let base_src = concat!(
            "prelude\n",
            "def Proofs.identity (A : Type) (a : A) : A := a\n",
            "theorem Proofs.keep (P : Prop) (h : P) : P := h\n",
        );
        let base_path = scratch.path().join("Proofs/Base.lean");
        std::fs::write(&base_path, base_src).expect("write Base.lean");
        let proofs_src = concat!(
            "prelude\n",
            "import Proofs.Base\n",
            "def Proofs.again (A : Type) (a : A) : A := Proofs.identity A a\n",
        );
        let proofs_path = scratch.path().join("Proofs.lean");
        std::fs::write(&proofs_path, proofs_src).expect("write Proofs.lean");

        // Negative control: the old raw route fails the unchanged `prelude` fixture at byte 0.
        let raw_limits = fln::EngineExecutionLimits::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES);
        let raw_err = Engine::from_environment(Environment::new())
            .execute_source_commands_with_checks(base_src.as_bytes(), &KVMap::new(), raw_limits)
            .expect_err("old raw route must reject prelude header");
        assert!(
            raw_err.to_string().contains("byte 0"),
            "expected command 0 byte 0 rejection, got: {raw_err}"
        );

        // Checked module view accepts `Proofs/Base.lean` intact with exact module identity and spans.
        let base_view = check_file(&base_path, default_opts(None)).expect("check Proofs/Base.lean");
        assert_eq!(
            base_view.identity.module_name.to_display_string(),
            "Proofs.Base"
        );
        assert!(base_view.prelude);
        assert!(base_view.declared_imports.is_empty());
        let base_names: Vec<String> = base_view
            .declarations
            .iter()
            .map(|d| d.admitted_name.to_display_string())
            .collect();
        assert_eq!(base_names, vec!["Proofs.identity", "Proofs.keep"]);
        let id_origin = base_view.declarations[0]
            .origin
            .as_ref()
            .expect("Proofs.identity origin");
        assert_eq!(
            &base_src[id_origin.selection_range.clone()],
            "Proofs.identity"
        );
        assert_eq!(
            &base_src[id_origin.range.clone()],
            "def Proofs.identity (A : Type) (a : A) : A := a"
        );
        let keep_origin = base_view.declarations[1]
            .origin
            .as_ref()
            .expect("Proofs.keep origin");
        assert_eq!(
            &base_src[keep_origin.selection_range.clone()],
            "Proofs.keep"
        );
        assert_eq!(
            &base_src[keep_origin.range.clone()],
            "theorem Proofs.keep (P : Prop) (h : P) : P := h"
        );

        // Dependent `Proofs.lean` checks `Proofs.Base` and exposes ONLY its own `Proofs.again`.
        let proofs_view = check_file(&proofs_path, default_opts(None)).expect("check Proofs.lean");
        assert_eq!(
            proofs_view.identity.module_name.to_display_string(),
            "Proofs"
        );
        assert_eq!(
            proofs_view
                .declared_imports
                .iter()
                .map(Name::to_display_string)
                .collect::<Vec<_>>(),
            vec!["Proofs.Base"]
        );
        let own_names: Vec<String> = proofs_view
            .declarations
            .iter()
            .map(|d| d.admitted_name.to_display_string())
            .collect();
        assert_eq!(own_names, vec!["Proofs.again"]);
        assert_eq!(proofs_view.imported_logical_root, base_view.logical_root);
        assert!(!proofs_view.can_compare_logical_root_with(&base_view));

        // Changing ONLY the imported `Proofs/Base.lean` invalidates `Proofs.lean`'s import digest and root.
        let modified_base = format!("{base_src}theorem Proofs.extra (P : Prop) (h : P) : P := h\n");
        std::fs::write(&base_path, modified_base).expect("update Base.lean");
        let proofs_after =
            check_file(&proofs_path, default_opts(None)).expect("re-check Proofs.lean");
        assert!(proofs_view.can_compare_logical_root_with(&proofs_after));
        assert_ne!(
            proofs_view.imported_logical_root,
            proofs_after.imported_logical_root
        );
        assert_ne!(
            proofs_view.import_closure_digest,
            proofs_after.import_closure_digest
        );
        assert_ne!(proofs_view.logical_root, proofs_after.logical_root);
    }

    #[test]
    fn preserves_doc_comments_private_visibility_cancellation_and_no_silent_init_or_eval() {
        let src = concat!(
            "prelude\n",
            "/-! Module banner. -/\n",
            "/-- Public identity doc. -/\n",
            "def pubId (P : Prop) (h : P) : P := h\n",
            "/-- Private helper doc. -/\n",
            "private def privHelper (P : Prop) (h : P) : P := pubId P h\n",
        );
        let view = check_inline(src, Name::from_components(["DocMod"]), default_opts(None))
            .expect("check doc + private");
        assert_eq!(view.module_docstrings, vec!["Module banner."]);
        assert_eq!(view.declarations.len(), 2);
        assert_eq!(
            view.declarations[0].display_name.to_display_string(),
            "pubId"
        );
        assert!(!view.declarations[0].is_private);
        assert_eq!(
            view.declarations[0].docstring.as_deref(),
            Some("Public identity doc.")
        );
        assert_eq!(
            view.declarations[1].display_name.to_display_string(),
            "privHelper"
        );
        assert!(view.declarations[1].is_private);
        assert!(
            view.declarations[1]
                .admitted_name
                .to_display_string()
                .starts_with("_private.DocMod.0.")
        );
        assert_eq!(
            view.declarations[1].docstring.as_deref(),
            Some("Private helper doc.")
        );

        // `prelude` means no `Init`: nothing supplies `Nat`.
        let no_seed = check_inline(
            "prelude\ndef needsInit : Nat := 0\n",
            Name::from_components(["NoSeed"]),
            default_opts(None),
        )
        .expect_err("must not silently seed Init");
        assert_eq!(no_seed.exit_code, 1);

        // Non-executing `#eval` sentinel: refused without executing user code.
        let eval_sentinel = check_inline(
            "prelude\ndef ok (P : Prop) (h : P) : P := h\n#eval ok\n",
            Name::from_components(["EvalSentinel"]),
            default_opts(None),
        )
        .expect_err("#eval must be refused in admission-only inspection");
        assert_eq!(eval_sentinel.exit_code, 1);

        // Cancellation returns typed `cancelled` (exit 3), never rejection.
        let cancel = FlagCancel(AtomicBool::new(true));
        let cancelled = check_inline(
            src,
            Name::from_components(["DocMod"]),
            default_opts(Some(&cancel)),
        )
        .expect_err("cancelled check must fail closed");
        assert!(cancelled.is_cancelled());
        assert_eq!(cancelled.exit_code, 3);

        // Posture, module name, and seed mismatches all refuse logical root comparison/reuse.
        let recheck_view = check_inline(
            src,
            Name::from_components(["DocMod"]),
            CheckedModuleOptions {
                posture: ImportPosture::Recheck,
                ..default_opts(None)
            },
        )
        .expect("recheck");
        let reuse_view = check_inline(
            src,
            Name::from_components(["DocMod"]),
            CheckedModuleOptions {
                posture: ImportPosture::ReuseVerified,
                ..default_opts(None)
            },
        )
        .expect("reuse-verified");
        assert!(!recheck_view.can_compare_logical_root_with(&reuse_view));
        assert!(reuse_view.identity.can_reuse_root_from(&ModuleIdentity {
            seed: BaseSeed::Empty,
            module_name: Name::from_components(["DocMod"]),
            posture: ImportPosture::ReuseVerified,
        }));
        // Seed mismatch (empty vs coercion-seed) is refused.
        assert!(!reuse_view.identity.can_reuse_root_from(&ModuleIdentity {
            seed: BaseSeed::CoercionSeed,
            module_name: Name::from_components(["DocMod"]),
            posture: ImportPosture::ReuseVerified,
        }));
        // Module identity mismatch (e.g. Proofs.Base vs __mcp) is refused.
        assert!(!reuse_view.identity.can_reuse_root_from(&ModuleIdentity {
            seed: BaseSeed::Empty,
            module_name: Name::from_components(["__mcp"]),
            posture: ImportPosture::ReuseVerified,
        }));
        // Posture mismatch is refused.
        assert!(!reuse_view.identity.can_reuse_root_from(&ModuleIdentity {
            seed: BaseSeed::Empty,
            module_name: Name::from_components(["DocMod"]),
            posture: ImportPosture::Recheck,
        }));
    }
}
