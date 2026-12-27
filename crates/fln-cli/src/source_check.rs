//! Source proof checking and explicit import resolution for source front doors.
use super::*;
use fln::source_check::modules::imported::SourceOleanImport;
use fln::source_check::modules::persisted::{
    ModuleDecision, ModuleProvenance, ModuleRecordLookup, PersistedModules, SourceModuleKey,
    SourceModuleStore,
};
use fln::source_check::modules::reuse::{ImportPosture, ImportPostureReport, SourceProgram};
pub(crate) mod checked_module;
pub(crate) mod imports;
pub(super) mod lsp;
pub use imports::execution::LeanImportBaseCache;
pub(super) use imports::macros::Config as ImportedMacroConfig;
pub(super) use imports::object_dependencies;

/// An admitted or reused external import closure, with the posture report that says which.
pub(super) type BuildBase = Option<(SourceOleanImport, ImportPostureReport)>;
/// A refused build base: failure class, detail, and whether the refusal is authoritative.
pub(super) type BuildBaseFailure = (&'static str, String, bool);

pub(super) fn load_build_base(
    roots: &[fln::Name],
    source_root: &Path,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
) -> Result<BuildBase, BuildBaseFailure> {
    imports::load_build_base(roots, source_root, jobs, posture)
        .map_err(|error| (error.class, error.detail, error.authority))
}

pub(super) use imports::ModuleRecords;
pub(crate) use imports::{external_inputs, posture_json, posture_sentence};

/// These workers only fill immutable OnceLocks from embedded data. Dropping
/// either guard joins its worker, including on a failed source read.
pub(super) struct HeaderWarmup {
    _extensions: PendingWorker,
    _builtins: Option<PendingWorker>,
}

impl HeaderWarmup {
    pub(super) fn start(jobs: usize) -> Self {
        Self {
            _extensions: PendingWorker::parser(fln_parse::extensions::extension_census),
            // Four jobs let this worker continue through discovery and
            // overlap executable identification. At three jobs the caller
            // joins after the first header, so keep that job table-only.
            _builtins: match jobs {
                0..=2 => None,
                3 => Some(Self::builtin_table()),
                _ => Some(PendingWorker {
                    worker: std::thread::Builder::new()
                        .name("fln-parser-warmup".to_owned())
                        .stack_size(8 * 1024 * 1024)
                        .spawn(Self::parsers)
                        .ok(),
                }),
            },
        }
    }

    fn builtin_table() -> PendingWorker {
        PendingWorker::parser(fln_parse::builtin_table::reference_builtin_parser_table)
    }

    /// The builtin parsers, and beside them the grammar that `Init` gives a file. Only then can
    /// the parsers of that grammar be made: they extend the builtin ones.
    fn parsers() {
        use fln_parse::extensions::{FileGrammar, with_grammar, with_own_syntax_warmup};
        let grammar = || {
            let file = FileGrammar::new(false, &[], None).ok()?;
            Some(file.own_syntax_only().grammar())
        };
        let grammar = std::thread::scope(|scope| {
            let beside = std::thread::Builder::new()
                .name("fln-grammar-warmup".to_owned())
                .stack_size(8 * 1024 * 1024)
                .spawn_scoped(scope, grammar);
            let _ = fln_parse::builtin_interpreter::reference_builtin_interpreter();
            match beside {
                Ok(beside) => beside.join().unwrap_or_default(),
                Err(_) => grammar(),
            }
        });
        if let Some(grammar) = grammar {
            with_grammar(&grammar, || with_own_syntax_warmup(|| {}));
        }
    }
}

pub(super) fn build_macro_config() -> Result<Option<ImportedMacroConfig>, BuildBaseFailure> {
    ImportedMacroConfig::from_environment()
        .map_err(|error| (error.class, error.detail, error.authority))
}

/// A single external world retained across requested Lake targets. Ordinary
/// builds keep their checked source cache; macro builds retain only the admitted
/// import receipt and captured executable inputs, never source cache authority.
pub(super) struct ModuleBuildContext {
    kind: ModuleBuildKind,
}

/// One artifact loop. Borrowing its context binds every editor miss to the
/// same admitted imports and prevents retaining the extra cache across builds.
pub(super) struct MetadataBatch<'a> {
    kind: &'a mut ModuleBuildKind,
    editor: Option<Box<fln::source_check::modules::SourceModuleSession>>,
    first: Option<FirstIlean<'a>>,
    // Only computation on captured inputs can overlap this write. No second
    // record operation may observe it unfinished or compete for descriptors.
    pending: PendingWorker,
}

/// Bind a speculative observation to the exact inputs and editor batch that
/// will consume it. Neither the editor nor its result survives an IR error.
pub(super) struct MetadataRequest<'a, 'batch> {
    batch: &'a mut MetadataBatch<'batch>,
    modules: Vec<fln::SourceModuleInput<'a>>,
    entry: fln::Name,
    row: Option<&'a ModuleProvenance>,
    prepared: Option<Box<PreparedIlean>>,
}

struct PreparedIlean {
    editor: Box<fln::source_check::modules::SourceModuleSession>,
    result: Result<fln::Outcome<fln::Ilean>, fln::source_check::modules::SourceModuleCheckError>,
}

impl PreparedIlean {
    fn check(
        mut editor: Box<fln::source_check::modules::SourceModuleSession>,
        modules: &[fln::SourceModuleInput<'_>],
        entry: &fln::Name,
    ) -> Box<Self> {
        let result = editor.ilean(
            modules,
            entry,
            fln::source_check::inspect::SourceIleanLimits::default(),
        );
        Box::new(Self { editor, result })
    }
}

struct FirstIlean<'a> {
    input: fln::SourceModuleInput<'a>,
    key: SourceModuleKey,
    prepared: Box<PreparedIlean>,
}

/// Observe the compiler's first real lookup. A hit, an unreadable record or
/// a failed spawn also consumes the opportunity. Never probe a second time.
struct FirstLookup<'a, F> {
    store: &'a dyn SourceModuleStore,
    on_miss: std::cell::Cell<Option<F>>,
    defer_to_save: bool,
    on_save: std::cell::Cell<Option<(SourceModuleKey, F)>>,
}

impl<F: FnOnce(SourceModuleKey)> SourceModuleStore for FirstLookup<'_, F> {
    fn load(&self, key: SourceModuleKey) -> Result<Option<Vec<u8>>, String> {
        let result = self.store.load(key);
        if let Some(start) = self.on_miss.take()
            && matches!(result, Ok(None))
        {
            if self.defer_to_save {
                self.on_save.set(Some((key, start)));
            } else {
                start(key);
            }
        }
        result
    }

    fn save(&self, key: SourceModuleKey, bytes: &[u8]) -> Result<(), String> {
        // Only the matching first save can start a deferred observation.
        // All source checks and logical encodings have succeeded by now.
        if let Some((miss, start)) = self.on_save.take()
            && miss == key
        {
            start(key);
        }
        self.store.save(key, bytes)
    }
}

#[derive(Default)]
struct PendingWorker {
    worker: Option<std::thread::JoinHandle<()>>,
}

impl PendingWorker {
    // Keep recursive validation on the builtin interpreter's stack size.
    // A refused spawn leaves initialization to the ordinary parser.
    fn parser<T: 'static>(initialize: fn() -> &'static T) -> Self {
        Self {
            worker: std::thread::Builder::new()
                .stack_size(8 * 1024 * 1024)
                .spawn(move || {
                    initialize();
                })
                .ok(),
        }
    }

    fn drain(&mut self) {
        if let Some(worker) = self.worker.take()
            && let Err(payload) = worker.join()
            && !std::thread::panicking()
        {
            std::panic::resume_unwind(payload);
        }
    }
}

impl Drop for PendingWorker {
    fn drop(&mut self) {
        // Includes cancellation and errors during discovery or compilation.
        self.drain();
    }
}

/// Private to one sequence of builds with fixed options and worker limits.
/// An empty import world has no digest. It can match only another empty one.
#[derive(Default)]
pub(super) struct BuildSession {
    world: imports::BuildWorld,
    previous: Option<Box<OrdinaryBuild>>,
    pub(super) reused: bool,
}

pub(super) struct BuildOptions<'a> {
    pub(super) budget: SourceBudget,
    pub(super) jobs: std::num::NonZeroUsize,
    pub(super) posture: ImportPosture,
    pub(super) commands: bool,
    pub(super) complete_library: bool,
    pub(super) records: Option<&'a ModuleRecords>,
    pub(super) header_warmup: Option<HeaderWarmup>,
    pub(super) macros: Option<&'a ImportedMacroConfig>,
    pub(super) session: Option<&'a mut BuildSession>,
    /// Every source file that will be built in this context, and which of them were asked for.
    /// `None` if others may come.
    pub(super) program: Option<(&'a [fln::SourceModuleInput<'a>], &'a [fln::Name])>,
}

enum ModuleBuildKind {
    Ordinary(Box<OrdinaryBuild>),
    ImportedMacros(Box<ImportedMacroBuildContext>),
    Commands(Box<imports::execution::CommandBuild>),
}

struct OrdinaryBuild {
    checked: fln::source_check::modules::SourceModuleSession,
    metadata: Option<BTreeMap<fln_hash::domain::Digest, Vec<u8>>>,
    record_world: Option<fln_hash::domain::Digest>,
    trace_sink: Option<std::sync::Arc<fln_core::trace_port::BoundedRingTraceSink>>,
    trace_dir: Option<PathBuf>,
}

impl Drop for OrdinaryBuild {
    fn drop(&mut self) {
        if let (Some(sink), Some(dir)) = (&self.trace_sink, &self.trace_dir) {
            let records = sink.snapshot();
            crate::doctor_sql_cli::persist_trace_records(dir, &records);
        }
    }
}

// A resident map already lives inside one immutable checking context. A disk
// record also needs the variable limits and the ordered roots and exact bytes
// of every imported part, as captured by admission. A missing external key
// must never be mistaken for the empty world. Preflight and import admission
// run before lookup. The editor always checks named modules, so it cannot
// enter check_source_files_recording's worker-dependent declaration batching.
fn metadata_world(
    report: Option<&ImportPostureReport>,
    budget: SourceBudget,
) -> Option<fln_hash::domain::Digest> {
    use fln_hash::domain::{Domain, DomainHasher};
    let mut hash = DomainHasher::new(Domain::CacheKey);
    hash.update(b"fln.lake-ilean-world/2\0");
    hash.update(&budget.max_bytes().to_le_bytes());
    hash.update(&budget.max_modules().to_le_bytes());
    hash.update(&[u8::from(report.is_some())]);
    if let Some(report) = report {
        hash.update(&report.key?.digest().0);
    }
    Some(hash.finalize())
}

// Editor positions depend on every source byte, including comments.
fn metadata_key(
    modules: &[fln::SourceModuleInput<'_>],
    entry: &fln::Name,
    max_bytes: usize,
) -> fln_hash::domain::Digest {
    use fln_hash::domain::{Domain, DomainHasher};
    let mut hash = DomainHasher::new(Domain::CacheKey);
    hash.update(b"fln.lake-ilean/1\0");
    hash.update(&max_bytes.to_le_bytes());
    let mut field = |bytes: &[u8]| {
        hash.update(&bytes.len().to_le_bytes());
        hash.update(bytes);
    };
    field(&entry.to_canonical_bytes());
    for module in modules {
        field(&module.name.to_canonical_bytes());
        field(module.source);
    }
    hash.finalize()
}

// Keep the captured inputs and large admission limits in one allocation. The
// ordinary build variant must not carry the macro-only payload inline.
struct ImportedMacroBuildContext {
    base: imports::MacroBuildBase,
    limits: fln::source_check::modules::SourceModuleCheckLimits,
}

pub(super) struct ModuleMacroReport {
    pub(super) json: String,
    pub(super) sentence: String,
}

/// Only the checked products Lake publishes. A declaration session and a
/// command execution retain different, private elaboration evidence.
pub(super) struct ModuleProducts {
    pub(super) artifacts: Vec<fln::source_check::modules::SourceModuleArtifact>,
    pub(super) modules: Vec<ModuleProvenance>,
    pub(super) elaborated_modules: usize,
    pub(super) reused_modules: usize,
    pub(super) persisted_modules: usize,
    pub(super) messages: Vec<(fln::Name, String)>,
}

impl From<fln::source_check::modules::SourceModuleBuild> for ModuleProducts {
    fn from(build: fln::source_check::modules::SourceModuleBuild) -> Self {
        Self {
            artifacts: build.artifacts,
            modules: build.modules,
            elaborated_modules: build.elaborated_modules,
            reused_modules: build.reused_modules,
            persisted_modules: build.persisted_modules,
            messages: Vec::new(),
        }
    }
}

impl ModuleBuildContext {
    pub(super) fn retain(self, session: &mut BuildSession) {
        if let ModuleBuildKind::Ordinary(checked) = self.kind {
            session.previous = Some(checked);
        }
    }

    pub(super) fn load(
        roots: &[fln::Name],
        source_root: &Path,
        options: BuildOptions<'_>,
        modules: &[fln::SourceModuleInput<'_>],
    ) -> Result<(Self, Option<ImportPostureReport>), BuildBaseFailure> {
        use fln::source_check::modules::execution;
        let BuildOptions {
            budget,
            jobs,
            posture,
            commands,
            complete_library,
            records,
            header_warmup,
            macros,
            mut session,
            program,
        } = options;
        let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(
            SOURCE_RUN_KERNEL_STACK_BYTES,
        ));
        let limits = budget.check_limits(admission, jobs);
        let world = session.as_deref_mut().map(|state| &mut state.world);
        // Only a local declaration build is guaranteed to enter native
        // preflight before external capture or automatic macro selection.
        let header_warmup =
            header_warmup.filter(|_| !commands && roots.is_empty() && macros.is_none());
        let captured = imports::capture_module_build_base(
            roots,
            source_root,
            macros,
            world,
            complete_library.then_some(posture),
            || {
                // Parse in dependency order. A prelude module can declare
                // syntax that the implicit Init grammar already contains,
                // and later modules can use their predecessors' notation.
                if commands {
                    execution::preflight_lean_source_program(modules, limits).map(|_| ())
                } else {
                    let parse = |available| {
                        let mut preflight = limits;
                        preflight.source.worker_threads = available;
                        execution::preflight_source_library(modules, preflight)
                    };
                    match records {
                        Some(records) => records.with_preflight(jobs, header_warmup, parse),
                        None => parse(jobs.get()),
                    }
                }
                .map_err(|error| {
                    let (class, authority, exit) = error.disposition();
                    imports::Failure::new(class, &error.to_string(), authority, exit)
                })
            },
        )
        .map_err(|error| (error.class, error.detail, error.authority))?;
        // Resolve automatic macro selection and preflight the new sources
        // before a hit. The object digest does not bind executable macro IR.
        let resident = session.is_some();
        if let Some(session) = session {
            let previous = session.previous.take();
            if !commands
                && captured.same_ordinary_world()
                && posture == ImportPosture::ReuseVerified
                && let Some(checked) = previous
            {
                session.reused = true;
                return Ok((
                    Self {
                        kind: ModuleBuildKind::Ordinary(checked),
                    },
                    None,
                ));
            }
        }
        let program = program.map(|(modules, targets)| SourceProgram {
            modules,
            targets,
            implicit_init: true,
            limits,
        });
        let base = captured
            .admit(jobs, posture, program)
            .map_err(|error| (error.class, error.detail, error.authority))?;
        if commands {
            let (build, report) = imports::execution::CommandBuild::new(base, limits);
            return Ok((
                Self {
                    kind: ModuleBuildKind::Commands(Box::new(build)),
                },
                report,
            ));
        }
        let base = match base {
            imports::ModuleBuildBase::Ordinary(base) => base.map(|base| *base),
            imports::ModuleBuildBase::ImportedMacros(base) => {
                let (base, report) = *base;
                return Ok((
                    Self {
                        kind: ModuleBuildKind::ImportedMacros(Box::new(
                            ImportedMacroBuildContext { base, limits },
                        )),
                    },
                    Some(report),
                ));
            }
        };
        use fln::source_check::modules::{SourceModuleCacheLimits, SourceModuleSession};
        let (mut session, report) = match base {
            Some((receipt, report)) => (
                SourceModuleSession::from_lean_imports(
                    receipt,
                    fln::KVMap::new(),
                    limits,
                    SourceModuleCacheLimits::default(),
                ),
                Some(report),
            ),
            None => (
                SourceModuleSession::from_lean_imports(
                    SourceOleanImport::empty(&fln::KVMap::new()),
                    fln::KVMap::new(),
                    limits,
                    SourceModuleCacheLimits::default(),
                ),
                None,
            ),
        };
        let trace_enabled = std::env::var("FLN_TRACE").as_deref() != Ok("off");
        let (trace_sink, trace_dir) = if trace_enabled {
            let sink =
                std::sync::Arc::new(fln_core::trace_port::BoundedRingTraceSink::with_defaults());
            session.set_trace_sink(Some(fln_core::trace_port::TraceSinkHandle::new(
                sink.clone(),
            )));
            let dir = std::env::var_os("FLN_TRACE_DIR")
                .map(PathBuf::from)
                .or_else(|| {
                    let cwd = std::env::current_dir().ok()?;
                    let lake_build = cwd.join(".lake").join("build");
                    lake_build.is_dir().then(|| lake_build.join("palimpsest"))
                });
            (Some(sink), dir)
        } else {
            (None, None)
        };
        Ok((
            Self {
                kind: ModuleBuildKind::Ordinary(Box::new(OrdinaryBuild {
                    checked: session,
                    metadata: resident.then(BTreeMap::new),
                    record_world: if resident || posture == ImportPosture::Recheck {
                        None
                    } else {
                        metadata_world(report.as_ref(), budget)
                    },
                    trace_sink,
                    trace_dir,
                })),
            },
            report,
        ))
    }

    /// Only an empty ordinary session can observe the first lookup as the
    /// first module. Lake supplies a leaf in an entirely local graph, so no
    /// external declaration projection can change during source checking.
    pub(super) fn compile_with_metadata<'a>(
        &'a mut self,
        modules: &[fln::SourceModuleInput<'a>],
        targets: fln::source_check::modules::execution::SourceArtifactTargets<'_>,
        write_budget: fln::OleanWriteBudget,
        records: Option<PersistedModules<'_>>,
        cancellation: Option<&dyn fln::CancellationProbe>,
        first: Option<fln::SourceModuleInput<'a>>,
    ) -> Result<
        fln::Outcome<(ModuleProducts, Option<ModuleMacroReport>, MetadataBatch<'a>)>,
        BuildBaseFailure,
    > {
        let candidate = match (&self.kind, records, first) {
            (ModuleBuildKind::Ordinary(session), Some(records), Some(input))
                if session.metadata.is_none() && session.checked.retained_modules() == 0 =>
            {
                // Small leaves can fit under the durable write. Wait for
                // that opportunity instead of competing with source checks
                // or starting a second parser on a failed build. When traces
                // are persisted, keep their original position after IR.
                let defer = input.source.len() < 4096;
                (!defer || session.trace_dir.is_none()).then(|| {
                    (
                        records,
                        input,
                        Box::new(session.checked.editor_session()),
                        defer,
                    )
                })
            }
            _ => None,
        };
        let mut compile = |store: Option<PersistedModules<'_>>| {
            self.compile_with_cancel(modules, targets, write_budget, store, cancellation)
        };
        let mut first = None;
        let outcome = if let Some((records, input, editor, defer_to_save)) = candidate {
            std::thread::scope(|scope| {
                let mut worker = None;
                let store = FirstLookup {
                    store: records.store,
                    defer_to_save,
                    on_save: std::cell::Cell::new(None),
                    on_miss: std::cell::Cell::new(Some(|key| {
                        worker = std::thread::Builder::new()
                            .name("fln-lake-ilean".to_owned())
                            .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES)
                            .spawn_scoped(scope, move || {
                                fln_parse::extensions::with_command_history(|| FirstIlean {
                                    input,
                                    key,
                                    prepared: PreparedIlean::check(editor, &[input], input.name),
                                })
                            })
                            .ok();
                    })),
                };
                let built = compile(Some(PersistedModules {
                    checker: records.checker,
                    store: &store,
                }));
                first =
                    worker.map(|job| job.join().unwrap_or_else(|e| std::panic::resume_unwind(e)));
                built
            })
        } else {
            compile(records)
        }?;
        let batch = MetadataBatch {
            kind: &mut self.kind,
            editor: None,
            first,
            pending: PendingWorker::default(),
        };
        Ok(outcome.map_complete(|(products, report)| (products, report, batch)))
    }
}

impl<'batch> MetadataBatch<'batch> {
    pub(super) fn request<'a>(
        &'a mut self,
        modules: Vec<fln::SourceModuleInput<'a>>,
        entry: &fln::Name,
        row: Option<&'a ModuleProvenance>,
    ) -> MetadataRequest<'a, 'batch> {
        // Consume at most once, in the first editor position. Check the
        // compiler's actual miss and the exact captured singleton closure,
        // even if the discovery order ever diverges from the compiler's.
        let prepared = self.first.take().and_then(|first| {
            let [input] = modules.as_slice() else {
                return None;
            };
            let row = row?;
            (row.key == Some(first.key)
                && row.record == ModuleRecordLookup::Absent
                && row.decision == ModuleDecision::Elaborated
                && row.name == *entry
                && input.name == entry
                && input.name == first.input.name
                && input.source == first.input.source)
                .then_some(first.prepared)
        });
        MetadataRequest {
            batch: self,
            modules,
            entry: entry.clone(),
            row,
            prepared,
        }
    }
}

impl MetadataRequest<'_, '_> {
    /// A fresh declaration has no readable disk record. Skip resident builds,
    /// previously populated editors and pending saves. Leave cancellation,
    /// record operations and all decisions to the ordered caller.
    pub(super) fn overlap_ilean<T: Send>(
        &mut self,
        compile: impl FnOnce() -> T + Send,
    ) -> Option<T> {
        let ModuleBuildKind::Ordinary(session) = &*self.batch.kind else {
            return None;
        };
        if self.prepared.is_some()
            || session.metadata.is_some()
            || self.batch.editor.is_some()
            || self.batch.pending.worker.is_some()
            || self.row?.decision != ModuleDecision::Elaborated
        {
            return None;
        }
        std::thread::scope(|scope| {
            let worker = std::thread::Builder::new()
                .name("fln-lake-ir".to_owned())
                .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES)
                .spawn_scoped(scope, compile)
                .ok()?;
            // Keep command history on the calling thread. Only the compiler's
            // private checked snapshot goes to the worker.
            self.prepared = Some(PreparedIlean::check(
                Box::new(session.checked.editor_session()),
                &self.modules,
                &self.entry,
            ));
            Some(
                worker
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e)),
            )
        })
    }

    /// Derive editor metadata from the same admitted imports and captured source
    /// bytes as the artifact build. Unsupported syntax must not become an empty
    /// successful reference index.
    pub(super) fn ilean(
        self,
        max_bytes: usize,
        records: Option<&ModuleRecords>,
        overlap_save: bool,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<fln::Outcome<Vec<u8>>, BuildBaseFailure> {
        let batch = self.batch;
        let modules = &self.modules;
        let entry = &self.entry;
        let cancelled =
            || fln::Outcome::Inconclusive(fln::Inconclusive::cancelled("lake-build/ilean"));
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Ok(cancelled());
        }
        if matches!(batch.kind, ModuleBuildKind::Commands(_)) {
            return Err((
                "unsupported",
                ".ilean references for source command execution are unavailable".to_owned(),
                false,
            ));
        }
        let ModuleBuildKind::Ordinary(session) = &mut *batch.kind else {
            return Err((
                "unsupported",
                ".ilean references for imported macro execution are unavailable".to_owned(),
                false,
            ));
        };
        let key = (session.metadata.is_some() || session.record_world.is_some())
            .then(|| metadata_key(modules, entry, max_bytes));
        if let (Some(cache), Some(key)) = (&session.metadata, key)
            && let Some(bytes) = cache.get(&key)
        {
            return Ok(fln::Outcome::Complete(bytes.clone()));
        }
        let record =
            records.and_then(|store| store.ilean_record(self.row?, session.record_world?, key?));
        if let Some(record) = &record {
            let hit = record.load(entry, max_bytes, &mut batch.pending);
            if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
                return Ok(cancelled());
            }
            if let Some(bytes) = hit {
                return Ok(fln::Outcome::Complete(bytes));
            }
        }
        let metadata = if let Some(prepared) = self.prepared {
            batch.editor = Some(prepared.editor);
            prepared.result
        } else {
            batch
                .editor
                .get_or_insert_with(|| Box::new(session.checked.editor_session()))
                .ilean(
                    modules,
                    entry,
                    fln::source_check::inspect::SourceIleanLimits::default(),
                )
        }
        .map_err(|error| {
            let (class, authority, _) = error.disposition();
            (class, error.to_string(), authority)
        })?;
        if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
            return Ok(cancelled());
        }
        match metadata {
            fln::Outcome::Complete(metadata) => {
                let bytes = fln::encode_ilean(
                    &metadata,
                    fln::IleanBudget {
                        max_bytes,
                        ..Default::default()
                    },
                )
                .map_err(|error| {
                    let class = if matches!(error, fln::IleanError::Budget { .. }) {
                        "resource"
                    } else {
                        "internal-fault"
                    };
                    (class, error.to_string(), false)
                })?;
                if let Some(record) = record {
                    batch.pending.drain();
                    if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
                        return Ok(cancelled());
                    }
                    batch.pending.worker = record.save(&bytes, overlap_save);
                }
                if let (Some(cache), Some(key)) = (&mut session.metadata, key) {
                    let capacity = fln::source_check::modules::SourceModuleCacheLimits::default();
                    if cache.len() >= capacity.max_modules
                        || cache.values().map(Vec::len).sum::<usize>() > max_bytes - bytes.len()
                    {
                        cache.clear();
                    }
                    cache.insert(key, bytes.clone());
                }
                Ok(fln::Outcome::Complete(bytes))
            }
            fln::Outcome::Inconclusive(reason) => Ok(fln::Outcome::Inconclusive(reason)),
            fln::Outcome::InternalFault(fault) => Ok(fln::Outcome::InternalFault(fault)),
        }
    }
}

impl ModuleBuildContext {
    pub(super) fn compile_with_cancel<'a>(
        &mut self,
        modules: &[fln::SourceModuleInput<'_>],
        targets: impl Into<fln::source_check::modules::execution::SourceArtifactTargets<'a>>,
        write_budget: fln::OleanWriteBudget,
        records: Option<fln::source_check::modules::persisted::PersistedModules<'_>>,
        cancellation: Option<&dyn fln::CancellationProbe>,
    ) -> Result<fln::Outcome<(ModuleProducts, Option<ModuleMacroReport>)>, BuildBaseFailure> {
        let targets = targets.into();
        let entry = targets.first;
        if !targets.additional.is_empty() && !matches!(self.kind, ModuleBuildKind::Commands(_)) {
            return Err((
                "internal-fault",
                "multiple roots in a single-target session".to_owned(),
                false,
            ));
        }
        let failure = |error: fln::source_check::modules::SourceModuleBuildError| {
            let (class, authority, _) = error.disposition();
            (class, error.to_string(), authority)
        };
        match &mut self.kind {
            ModuleBuildKind::Commands(build) => {
                build.compile(modules, targets, write_budget, cancellation)
            }
            ModuleBuildKind::Ordinary(session) => session
                .checked
                .compile_with_records(modules, entry, write_budget, records, cancellation)
                .map(|outcome| outcome.map_complete(|built| (built.into(), None)))
                .map_err(failure),
            ModuleBuildKind::ImportedMacros(context) => {
                if cancellation.is_some_and(fln::CancellationProbe::is_cancelled) {
                    return Ok(fln::Outcome::Inconclusive(fln::Inconclusive::cancelled(
                        "lake-build/imported-macros",
                    )));
                }
                let ImportedMacroBuildContext { base, limits } = context.as_mut();
                // The VM and module graph use distinct cancellation traits.
                // Read the live Lake probe at each checkpoint, including while
                // running a macro and before encoding its artifact.
                let vm_cancel = cancellation.map(|probe| move || probe.is_cancelled());
                let result = base
                    .receipt
                    .compile_source_modules_with_deferred_imported_macros(
                        modules,
                        entry,
                        &fln::KVMap::new(),
                        *limits,
                        base.input.clone(),
                        write_budget,
                        vm_cancel.as_ref().map(|poll| poll as &_),
                    );
                let report = imports::macros::Report::from_attempts(
                    base.ir_bytes,
                    &result.attempts,
                    result.completed_vm_usage.steps,
                    result.tree_usage.visits,
                )
                .map_err(|error| (error.class, error.detail, error.authority))?;
                imports::macros::result(result.outcome)
                    .map(|outcome| {
                        outcome.map_complete(|built| {
                            (
                                built.into(),
                                Some(ModuleMacroReport {
                                    json: report.json(),
                                    sentence: report.sentence(),
                                }),
                            )
                        })
                    })
                    .map_err(failure)
            }
        }
    }
}

/// Explicit import programs use their admitted module worlds. `None` keeps the
/// existing headerless and ordinary local-source `fln run` contract.
pub(super) fn run_imported(
    paths: &[PathBuf],
    max_bytes: usize,
    json: bool,
    publication: SourcePublication,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
) -> Option<MultiplexerOutput> {
    imports::execution::run(
        paths,
        max_bytes,
        imports::execution::Presentation::Fln { json },
        publication,
        jobs,
        posture,
        vm_limits,
        None,
    )
}

/// The drop-in `lean` gives every source module its ordinary implicit Init
/// import unless that module declares `prelude`. Imports resolve from
/// `LEAN_PATH` and the installed library under the interactive reuse posture.
/// A missing import never falls back to a synthetic source environment.
pub(super) fn run_imported_lean(
    path: &Path,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run(
        &[path.to_path_buf()],
        max_bytes,
        imports::execution::Presentation::Lean,
        SourcePublication::None,
        import_jobs,
        ImportPosture::ReuseVerified,
        vm_limits,
        None,
    )
    .unwrap_or_else(|| {
        source_failure(
            "internal-fault",
            "the Lean source route did not retain its import context",
            false,
            SourcePresentation::Lean,
            4,
        )
    })
}

/// Capture the exact `lean` front-door output and newly-admitted checked module
/// declarations/attributes without bypassing or duplicating the production
/// pipeline (bead `fln-file-scale-t2-differential-5f1b`).
pub(super) fn capture_imported_lean(
    path: &Path,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
    base_cache: Option<std::sync::Arc<LeanImportBaseCache>>,
) -> (MultiplexerOutput, Vec<crate::CapturedLeanModule>) {
    imports::execution::capture_lean(path, max_bytes, import_jobs, vm_limits, base_cache)
}

/// Emit the checked module family from the same execution as ordinary `lean`.
pub(super) fn compile_imported_lean(
    path: &Path,
    olean: Option<PathBuf>,
    ilean: Option<PathBuf>,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run(
        &[path.to_path_buf()],
        max_bytes,
        imports::execution::Presentation::Lean,
        SourcePublication::LeanArtifacts { olean, ilean },
        import_jobs,
        ImportPosture::ReuseVerified,
        vm_limits,
        None,
    )
    .unwrap_or_else(|| {
        source_failure(
            "internal-fault",
            "the Lean compiler did not retain its import context",
            false,
            SourcePresentation::Lean,
            4,
        )
    })
}

/// Execute a script in its ordinary Lean import world, then invoke its main.
/// This route never falls back to the import-free synthetic source seed.
pub(super) fn run_imported_lean_main(
    path: &Path,
    arguments: Vec<String>,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run(
        &[path.to_path_buf()],
        max_bytes,
        imports::execution::Presentation::Lean,
        SourcePublication::None,
        import_jobs,
        ImportPosture::ReuseVerified,
        vm_limits,
        Some(arguments),
    )
    .unwrap_or_else(|| {
        source_failure(
            "internal-fault",
            "the executable source route did not retain its import context",
            false,
            SourcePresentation::Lean,
            4,
        )
    })
}

/// A package's captured source closure, with its configured module identities.
/// The entry module is first. Paths are used for diagnostics and external-import
/// lookup only; execution never changes the process directory or rereads sources.
pub(super) struct PackageProgram {
    pub(super) entry_path: PathBuf,
    pub(super) root: PathBuf,
    pub(super) modules: Vec<(fln::Name, Vec<u8>)>,
}

/// Check a captured Lake source closure through the ordinary Lean pipeline.
/// Supplying arguments also runs `main`, as for `lean --run`; ordinary
/// `lake lean` checks and evaluates source commands without invoking `main`.
pub(super) fn run_package(
    program: PackageProgram,
    arguments: Option<Vec<String>>,
    max_bytes: usize,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run_package(program, arguments, max_bytes, jobs, posture, vm_limits)
}

/// Check and lower a Lake executable package into validated FLBC bytes for
/// `--backend iron` / `--backend c` native artifact generation.
pub(super) fn compile_package_flbc(
    program: PackageProgram,
    max_bytes: usize,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    vm_limits: fln::VmExecutionLimits,
) -> Result<Vec<u8>, MultiplexerOutput> {
    imports::execution::compile_package_flbc(program, max_bytes, jobs, posture, vm_limits)
}

/// Standard input has the same import and admission semantics as a Lean file.
pub(super) fn run_imported_lean_stdin(
    source: Vec<u8>,
    max_bytes: usize,
    import_jobs: std::num::NonZeroUsize,
    vm_limits: fln::VmExecutionLimits,
) -> MultiplexerOutput {
    imports::execution::run_stdin(source, max_bytes, import_jobs, vm_limits).unwrap_or_else(|| {
        source_failure(
            "internal-fault",
            "the standard input source route did not retain its import context",
            false,
            SourcePresentation::Lean,
            4,
        )
    })
}

/// Remove `--import-posture P` / `--import-posture=P` from an interactive front
/// door's arguments, which otherwise keep their order. Options end at `--`. The
/// interactive doors default to `reuse-verified` (bead `fln-uyuz`); `check-olean`
/// accepts no posture at all, so G1 evidence is always `recheck`.
pub(super) fn take_import_posture_option(
    arguments: Vec<OsString>,
) -> Result<(Vec<OsString>, ImportPosture), UsageError> {
    let mut posture = None;
    let mut kept = Vec::with_capacity(arguments.len());
    let mut options = true;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        if options && argument == "--" {
            options = false;
            kept.push(argument);
            continue;
        }
        let value = if options && argument == "--import-posture" {
            Some(arguments.next().ok_or_else(|| {
                UsageError("--import-posture requires `recheck` or `reuse-verified`".to_owned())
            })?)
        } else if options {
            argument
                .to_str()
                .and_then(|value| value.strip_prefix("--import-posture="))
                .map(OsString::from)
        } else {
            None
        };
        let Some(value) = value else {
            kept.push(argument);
            continue;
        };
        if posture.is_some() {
            return Err(UsageError(
                "--import-posture may be supplied at most once".to_owned(),
            ));
        }
        let text = value
            .to_str()
            .ok_or_else(|| UsageError("--import-posture is not UTF-8".to_owned()))?;
        posture = Some(ImportPosture::parse(text).map_err(UsageError)?);
    }
    Ok((kept, posture.unwrap_or(ImportPosture::ReuseVerified)))
}

pub(super) fn parse(arguments: Vec<OsString>) -> Result<MultiplexerCommand, UsageError> {
    let (arguments, jobs) = take_jobs_option(arguments)?;
    let (arguments, import_posture) = take_import_posture_option(arguments)?;
    let (arguments, imported_macros) = ImportedMacroConfig::take(arguments)?;
    // Keep check-source's existing byte syntax (including zero) and consume
    // each option's value once. Words following `--` are always paths.
    let mut paths = Vec::new();
    let mut budget = SourceBudget::default();
    let mut json = false;
    let mut arguments = arguments.into_iter();
    while let Some(arg) = arguments.next() {
        if arg == "--" {
            paths.extend(arguments.map(PathBuf::from));
            break;
        }
        if arg == "--help" || arg == "-h" {
            return Ok(MultiplexerCommand::Help);
        }
        if arg == "--json" {
            if json {
                return Err(UsageError("duplicate --json".to_owned()));
            }
            json = true;
            continue;
        }
        let attached = arg.to_str().and_then(|s| s.strip_prefix("--max-bytes="));
        if arg == "--max-bytes" || attached.is_some() {
            if budget.bytes.is_some() {
                return Err(UsageError("duplicate --max-bytes".to_owned()));
            }
            let value = attached
                .map(OsString::from)
                .or_else(|| arguments.next())
                .ok_or_else(|| UsageError("--max-bytes requires a following integer".to_owned()))?;
            budget.bytes = Some(parse_byte_limit(&value)?);
            continue;
        }
        let text = arg.to_string_lossy();
        if budget.take(&text, &mut arguments)? {
            continue;
        }
        if text.starts_with('-') {
            return Err(UsageError(format!("unknown check-source option {text:?}")));
        }
        paths.push(PathBuf::from(arg));
    }
    if paths.is_empty() {
        return Err(UsageError("check-source requires PATH".to_owned()));
    }
    if imported_macros.is_some() && paths.len() != 1 {
        return Err(UsageError(
            "--imported-macros requires exactly one source entry".to_owned(),
        ));
    }
    Ok(MultiplexerCommand::SourceCheck {
        paths,
        budget,
        json,
        jobs,
        import_posture,
        imported_macros,
    })
}

/// A nonanswer's cause in the words of the structured projection the editor door
/// shows (`ProjectionSnapshot`, rendered there as `inconclusive (<class>): <detail>`):
/// the cause class, its detail (the stopped resource with its allowance and
/// observation, a cancellation point, a missing dependency), any typed cause, then
/// where the work had got to.
fn inconclusive_detail(reason: fln::Inconclusive) -> String {
    use fln_core::diag::{DiagnosticOrderPolicy, DiagnosticReport, ProjectionSnapshot};
    let stopped: fln::Outcome<Vec<DiagnosticReport>> = fln::Outcome::Inconclusive(reason);
    let cause =
        match ProjectionSnapshot::from_outcome(&stopped, DiagnosticOrderPolicy::SourcePositionV1) {
            ProjectionSnapshot::Inconclusive(cause) => cause,
            // `from_outcome` maps an inconclusive outcome to an inconclusive snapshot.
            other => return format!("{other:?}"),
        };
    let mut detail = format!("({}) {}", cause.cause_class, cause.detail.text());
    if let Some(typed) = &cause.diagnostic {
        detail.push_str(&format!(
            "; typed cause {}: {}",
            typed.class_name,
            typed.body.text()
        ));
    }
    if let Some(at) = &cause.progress {
        detail.push_str(&format!(" (at {})", at.text()));
    }
    detail
}

/// An internal fault's broken invariant, detail and evidence, as the structured
/// projection carries them.
fn fault_detail(fault: fln::InternalFault) -> String {
    match &fault.evidence {
        Some(evidence) => format!(
            "{}: {} (evidence: {})",
            fault.invariant,
            fault.detail.text(),
            evidence.text()
        ),
        None => format!("{}: {}", fault.invariant, fault.detail.text()),
    }
}

fn failed(class: &str, detail: &str, authority: bool, json: bool, exit: u8) -> MultiplexerOutput {
    let detail = BoundedText::new(detail.to_owned());
    let stderr = if json {
        format!(
            "{{\"schema\":\"fln.source-check/1\",\"outcome\":{},\"authority\":{},\"detail\":{},\"detailTruncated\":{}}}\n",
            json_string(class),
            authority,
            json_string(detail.text()),
            detail.truncated()
        )
    } else {
        format!(
            "fln check-source: {class}: {}{}\n",
            detail.text(),
            if detail.truncated() {
                " [detail truncated]"
            } else {
                ""
            }
        )
    };
    MultiplexerOutput::failure(stderr, exit)
}

pub(super) fn run(
    paths: Vec<PathBuf>,
    budget: SourceBudget,
    json: bool,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
    imported_macros: Option<ImportedMacroConfig>,
) -> MultiplexerOutput {
    if paths.len() > 4096 {
        return failed("resource", "source file count exceeds 4096", false, json, 3);
    }
    let _header_warmup = (jobs.get() >= 2).then(|| HeaderWarmup::start(jobs.get()));
    let mut sources = Vec::new();
    let mut total = 0;
    let max_bytes = budget.max_bytes();
    for path in &paths {
        let bytes = match read_bounded_cumulative(path, &mut total, max_bytes, "Lean source") {
            Ok(bytes) => bytes,
            Err(error) => {
                return failed(
                    error.class(),
                    &error.to_string(),
                    false,
                    json,
                    error.exit_code(),
                );
            }
        };
        sources.push(bytes);
    }
    // Header parsing, elaboration and both checkers use the calibrated worker.
    // Imports read bounded local snapshots; no global streams or cwd are changed.
    let cli_overrides = imports::reuse::current_cli_import_overrides();
    let worker = std::thread::Builder::new()
        .name("fln-source-check".to_owned())
        // Imports are admitted on this thread under the `.olean` depth budget.
        .stack_size(OLEAN_CHECK_KERNEL_STACK_BYTES)
        .spawn(move || imports::reuse::with_cli_import_overrides(cli_overrides, move || {
            let loaded = crate::output::CliFastExit::new(match imports::load(&paths, sources, total, budget) {
                Ok(loaded) => loaded,
                Err(error) => return failed(error.class, &error.detail, error.authority, json, error.exit),
            });
            let admission = fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(SOURCE_RUN_KERNEL_STACK_BYTES));
            let seed = || match fln::Engine::with_coercion_seed(admission) {
                Ok(fln::Outcome::Complete(engine)) => Ok(engine),
                Ok(fln::Outcome::Inconclusive(reason)) => Err(imports::Failure::new("inconclusive", &format!("source prelude could not complete: {}", inconclusive_detail(reason)), false, 3)),
                Ok(fln::Outcome::InternalFault(fault)) => Err(imports::Failure::new("internal-fault", &format!("source prelude faulted: {}", fault_detail(fault)), false, 4)),
                Err(error) => {
                    let (class, authority, exit) = admission_error_disposition(&error);
                    Err(imports::Failure::new(class, &error.to_string(), authority, exit))
                }
            };
            let limits = budget.check_limits(admission, jobs);
            if imported_macros.is_none() {
                loaded.foresee(jobs, posture, limits);
            }
            // Headers and bytes were checked by the loader. User syntax needs
            // its receipt-bound grammar before parsing bodies. Ordinary imports
            // retain their native preflight and do not open executable inputs.
            let macro_inputs = match loaded.resolve_macros(imported_macros.as_ref(), false) {
                Ok(inputs) => inputs,
                Err(error) => return failed(error.class, &error.detail, error.authority, json, error.exit),
            };
            if macro_inputs.is_none() {
                // Overlap syntax preflight with parallel `.olean` byte reading when
                // external imports are present; always check preflight errors first
                // so syntax refusal precedence is unchanged.
                let preflight_res = if loaded.has_external_imports() && jobs.get() >= 2 {
                    std::thread::scope(|scope| {
                        let olean_warmup = scope.spawn(|| {
                            let _ = loaded.oleans();
                        });
                        let res = loaded.preflight(limits);
                        let _ = olean_warmup.join();
                        res
                    })
                } else {
                    loaded.preflight(limits)
                };
                if let Err(error) = preflight_res {
                    return failed(error.class, &error.detail, error.authority, json, error.exit);
                }
            }
            let (engine, olean_base) = match loaded.base_engine(seed, jobs, posture, macro_inputs.as_ref(), Some(limits)) {
                Ok(base) => base,
                Err(error) => return failed(error.class, &error.detail, error.authority, json, error.exit),
            };
            let engine = crate::output::CliFastExit::new(engine);
            let mut olean_base = crate::output::CliFastExit::new(olean_base);
            let checked = if let Some(inputs) = macro_inputs {
                inputs.check(&loaded, olean_base.as_mut(), limits)
                    .map(|outcome| outcome.map_complete(|(checked, report)| (checked, Some(report))))
            } else {
                loaded.check(&engine, olean_base.as_ref(), limits)
                    .map(|outcome| outcome.map_complete(|checked| (checked, None)))
            };
            let (result, macro_report) = match checked {
                Ok(fln::Outcome::Complete(result)) => result,
                Ok(fln::Outcome::Inconclusive(reason)) => return failed("inconclusive", &format!("source check did not finish: {}", inconclusive_detail(reason)), false, json, 3),
                Ok(fln::Outcome::InternalFault(fault)) => return failed("internal-fault", &format!("source check encountered an internal fault: {}", fault_detail(fault)), false, json, 4),
                Err(error) => return failed(error.class, &error.detail, error.authority, json, error.exit),
            };
            let result = crate::output::CliFastExit::new(result);
            let olean_json = olean_base.as_ref().map_or_else(String::new, |base| base.json());
            let executed = macro_report.as_ref().is_some_and(|report| report.vm_steps != 0);
            let macro_json = macro_report.as_ref().map_or_else(String::new, |report| report.json());
            // The sources' own `axiom`s and `sorry`-bearing declarations: iterate only
            // declarations added on top of `engine.environment()` so sealed base images
            // never decode untouched imported constants.
            let mut axioms = 0usize;
            let mut sorries = 0usize;
            for (_, info) in result
                .engine
                .environment()
                .constants_added_since(engine.environment())
            {
                if matches!(info, fln::ConstantInfo::Axiom(_)) {
                    axioms += 1;
                }
                if fln::constant_uses_sorry(info) {
                    sorries += 1;
                }
            }
            let stdout = if json {
                format!("{{\"schema\":\"fln.source-check/1\",\"outcome\":\"complete\",\"authority\":true,\"files\":{},\"commands\":{},\"theorems\":{},\"axioms\":{axioms},\"sorryDeclarations\":{sorries},\"sourceBytes\":{},\"baseLogicalRoot\":{},\"resultLogicalRoot\":{},\"executed\":{executed}{macro_json}{}}}\n",
                    result.files, result.commands, result.theorems, loaded.total_bytes,
                    json_string(&result.base_logical_root.to_string()), json_string(&result.result_logical_root.to_string()), olean_json)
            } else {
                let base = olean_base.as_ref().map_or(String::new(), |base| {
                    format!(" against {} imported .olean modules ({} declarations, {})", base.modules, base.declarations, posture_sentence(&base.report))
                });
                let axioms = if axioms == 0 {
                    String::new()
                } else {
                    format!(", {axioms} axioms asserted without proof")
                };
                let sorries = if sorries == 0 {
                    String::new()
                } else {
                    format!(", {sorries} declarations use `sorry`")
                };
                let execution = macro_report.as_ref().map_or_else(
                    || "No code executed.".to_owned(),
                    |report| format!(
                        "Imported macros: {} attempts, {} VM steps. Source evaluation commands were not executed.",
                        report.attempts, report.vm_steps,
                    ),
                );
                format!("Checked {} source commands ({} theorems{axioms}{sorries}) in {} files{base}; K1 and independent checker agreed. {execution}\n", result.commands, result.theorems, result.files)
            };
            // When invoked through the one-shot CLI entry point (`fln`), the
            // `CliFastExit` guards around `engine`, `olean_base`, `result`, and
            // `loaded` skip node-by-node teardown at process exit while library
            // and test callers drop them normally.
            MultiplexerOutput::success(stdout)
        }));
    match worker {
        Err(error) => failed(
            "resource",
            &format!("could not start source-check worker: {error}"),
            false,
            json,
            3,
        ),
        Ok(worker) => match worker.join() {
            Ok(result) => result,
            Err(_) => failed(
                "internal-fault",
                "source-check worker panicked",
                false,
                json,
                4,
            ),
        },
    }
}

fn failed_goals(class: &str, detail: &str, json: bool, exit: u8) -> MultiplexerOutput {
    let detail = BoundedText::new(detail.to_owned());
    let stderr = if json {
        format!(
            "{{\"schema\":\"fln.goals/1\",\"outcome\":{},\"detail\":{},\"detailTruncated\":{}}}\n",
            json_string(class),
            json_string(detail.text()),
            detail.truncated()
        )
    } else {
        format!(
            "fln goals: {class}: {}{}\n",
            detail.text(),
            if detail.truncated() {
                " [detail truncated]"
            } else {
                ""
            }
        )
    };
    MultiplexerOutput::failure(stderr, exit)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum GoalsOutputMode {
    Plain,
    Json,
    Tui {
        mode: fln_tui::RenderMode,
        cols: u16,
        rows: u16,
    },
    RobotNdjson,
}

fn render_goals_via_tui(
    uri: &str,
    path: &Path,
    snapshot: lsp::GoalSnapshot,
    output_mode: GoalsOutputMode,
) -> String {
    let cursor_name = path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .map(|s| fln_core::name::Name::from_components([s]));
    let panel = fln_tui::GoalsPanel {
        cursor_name,
        goals: snapshot.views,
        provisional: true,
        remaining: 0,
    };
    let binding = fln_tui::SnapshotBinding {
        session_id: "fln-goals-cli".to_owned(),
        document_uri: uri.to_owned(),
        document_version: 1,
        publication_generation: 1,
        request_id: 1,
        snapshot_id: 1,
        epoch: 1,
        logical_root: snapshot.prefix_root,
        receipt_digest: None,
    };
    let limits = fln_tui::TuiLimits::default();
    match output_mode {
        GoalsOutputMode::Tui { mode, cols, rows } => {
            let size = fln_tui::TerminalSize { cols, rows };
            let budget = fln_tui::PanelBudget {
                goals_lines: rows,
                ..fln_tui::PanelBudget::default()
            };
            let frame =
                fln_tui::render_goals_panel(&panel, &binding, &[], &[], size, budget, limits, mode);
            if frame.lines.is_empty() {
                String::new()
            } else {
                format!("{}\n", frame.lines.join("\n"))
            }
        }
        GoalsOutputMode::RobotNdjson => {
            format!(
                "{}\n",
                fln_tui::render_goals_robot_ndjson(&panel, &binding, &[], &[], limits)
            )
        }
        GoalsOutputMode::Plain | GoalsOutputMode::Json => unreachable!(),
    }
}

// Coordinates count Unicode scalars, but inspection addresses original UTF-8
// bytes. Clamp past-end columns before the entire LF or CRLF terminator.
fn goal_cursor_offset(text: &str, line: usize, col: usize) -> usize {
    let mut start = 0;
    for (i, raw) in text.split_inclusive('\n').enumerate() {
        if i + 1 == line {
            let content = raw
                .strip_suffix("\r\n")
                .or_else(|| raw.strip_suffix('\n'))
                .unwrap_or(raw);
            let column = content.char_indices().nth(col.saturating_sub(1));
            return start + column.map_or(content.len(), |(offset, _)| offset);
        }
        start += raw.len();
    }
    text.len()
}

pub(super) fn run_goals(
    path: PathBuf,
    line: Option<usize>,
    col: Option<usize>,
    offset: Option<usize>,
    max_bytes: usize,
    output_mode: GoalsOutputMode,
) -> MultiplexerOutput {
    let json = matches!(
        output_mode,
        GoalsOutputMode::Json | GoalsOutputMode::RobotNdjson
    );
    let bytes = match read_bounded(&path, max_bytes, "Lean source") {
        Ok(bytes) => bytes,
        Err(error) => {
            return failed_goals(error.class(), &error.to_string(), json, error.exit_code());
        }
    };
    let text = match std::str::from_utf8(&bytes) {
        Ok(text) => text.to_owned(),
        Err(_) => {
            return failed_goals("input", "source is not valid UTF-8", json, 2);
        }
    };
    let worker = std::thread::Builder::new()
        .name("fln-goals".to_owned())
        .stack_size(SOURCE_RUN_KERNEL_STACK_BYTES)
        .spawn(move || {
            let mut target_offset = if let Some(off) = offset {
                off.min(text.len())
            } else if let Some(target_line) = line {
                goal_cursor_offset(&text, target_line, col.unwrap_or(1))
            } else {
                text.trim_end().len()
            };
            while target_offset > 0 && !text.is_char_boundary(target_offset) {
                target_offset -= 1;
            }

            let canonical = match path.canonicalize() {
                Ok(p) => p,
                Err(e) => {
                    return failed_goals("io", &format!("cannot canonicalize path: {e}"), json, 2);
                }
            };
            let uri = match imports::editor::file_uri(&canonical) {
                Ok(u) => u,
                Err(e) => return failed_goals("input", &e.detail, json, 2),
            };

            let mut checker = lsp::Checker::new();
            // Inspection checks its own prefix. Checking the entire document first
            // also ran unrelated commands after the cursor and discarded the result.
            match checker.goals(&uri, &text, target_offset) {
                Ok(Some(snapshot)) => {
                    let goals = &snapshot.displayed;
                    let stdout = match output_mode {
                        GoalsOutputMode::Tui { .. } | GoalsOutputMode::RobotNdjson => {
                            render_goals_via_tui(&uri, &path, snapshot, output_mode)
                        }
                        GoalsOutputMode::Json => {
                            let rendered = if goals.is_empty() {
                                "no goals".to_owned()
                            } else {
                                goals.join("\n\n")
                            };
                            let items = goals
                                .iter()
                                .map(|g| json_string(g))
                                .collect::<Vec<_>>()
                                .join(",");
                            format!(
                                "{{\"schema\":\"fln.goals/1\",\"outcome\":\"complete\",\"authority\":false,\"file\":{},\"offset\":{},\"rendered\":{},\"goals\":[{}]}}\n",
                                json_string(&path.to_string_lossy()),
                                target_offset,
                                json_string(&rendered),
                                items
                            )
                        }
                        GoalsOutputMode::Plain => {
                            let rendered = if goals.is_empty() {
                                "no goals".to_owned()
                            } else {
                                goals.join("\n\n")
                            };
                            format!("{rendered}\n")
                        }
                    };
                    MultiplexerOutput::success(stdout)
                }
                Ok(None) => {
                    // The editor returns null here. An empty goal list is reserved
                    // for an actual observation with no remaining obligations.
                    let message = "No goal information at cursor";
                    let stdout = match output_mode {
                        GoalsOutputMode::Tui { cols: 0, .. } | GoalsOutputMode::Tui { rows: 0, .. } => String::new(),
                        GoalsOutputMode::Tui { cols, .. } => {
                            let (line, _) = fln_tui::truncate_display_width(message, usize::from(cols));
                            format!("{line}\n")
                        }
                        GoalsOutputMode::Json | GoalsOutputMode::RobotNdjson => {
                            let schema = if output_mode == GoalsOutputMode::Json {
                                "fln.goals/1"
                            } else {
                                "fln.goals.tui/1"
                            };
                            format!(
                                "{{\"schema\":\"{schema}\",\"outcome\":\"unavailable\",\"authority\":false,\"file\":{},\"offset\":{},\"rendered\":\"{message}\",\"goals\":null}}\n",
                                json_string(&path.to_string_lossy()),
                                target_offset
                            )
                        }
                        GoalsOutputMode::Plain => format!("{message}\n"),
                    };
                    MultiplexerOutput::success(stdout)
                }
                Err(err) => failed_goals("engine-error", &err, json, 2),
            }
        });
    match worker {
        Err(error) => failed_goals(
            "resource",
            &format!("could not start goals worker: {error}"),
            json,
            3,
        ),
        Ok(worker) => match worker.join() {
            Ok(result) => result,
            Err(_) => failed_goals("internal-fault", "goals worker panicked", json, 4),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{fault_detail, inconclusive_detail};
    use fln_core::diag::{ErrorValue, ResourceReason};
    use fln_core::outcome::ResourceUsage;

    #[test]
    fn deferred_editor_waits_for_the_matching_first_save_and_preserves_errors() {
        use super::{FirstLookup, PersistedModules, SourceModuleKey, SourceModuleStore};
        use fln::source_check::modules::{
            SourceModuleCacheLimits, SourceModuleSession, persisted::ModuleRecordWrite,
            reuse::CheckerIdentity,
        };
        use std::cell::{Cell, RefCell};

        #[derive(Default)]
        struct Store(RefCell<Vec<(&'static str, SourceModuleKey)>>);
        impl SourceModuleStore for Store {
            fn load(&self, key: SourceModuleKey) -> Result<Option<Vec<u8>>, String> {
                self.0.borrow_mut().push(("lookup", key));
                Ok(None)
            }
            fn save(&self, key: SourceModuleKey, _: &[u8]) -> Result<(), String> {
                self.0.borrow_mut().push(("save", key));
                Err("write failed".to_owned())
            }
        }

        let store = Store::default();
        let observe = || FirstLookup {
            store: &store,
            defer_to_save: true,
            on_miss: Cell::new(Some(|key| store.0.borrow_mut().push(("editor", key)))),
            on_save: Cell::new(None),
        };
        let mut session = SourceModuleSession::new(
            fln::Engine::builder().build_empty(),
            fln::KVMap::new(),
            super::SourceBudget::default().check_limits(
                fln::EngineAdmissionLimits::new(fln::Budget::for_stack_bytes(2 * 1024 * 1024)),
                std::num::NonZeroUsize::MIN,
            ),
            SourceModuleCacheLimits::default(),
        );
        let base = fln::Name::from_components(["Base"]);
        let main = fln::Name::from_components(["Main"]);
        let inputs = [
            fln::SourceModuleInput {
                name: &base,
                source: b"prelude\ndef base (P : Prop) (h : P) : P := h\n",
            },
            fln::SourceModuleInput {
                name: &main,
                source: b"prelude\nimport Base\n",
            },
        ];
        let built = session
            .compile_with_records(
                &inputs,
                &main,
                fln::OleanWriteBudget::default(),
                Some(PersistedModules {
                    checker: CheckerIdentity::of_executable(b"observer"),
                    store: &observe(),
                }),
                None,
            )
            .unwrap()
            .into_complete()
            .unwrap();
        let a = built.modules[0].key.unwrap();
        let b = built.modules[1].key.unwrap();
        assert_eq!(
            store.0.take(),
            [
                ("lookup", a),
                ("lookup", b),
                ("editor", a),
                ("save", a),
                ("save", b),
            ]
        );
        for row in built.modules {
            assert_eq!(
                row.record_write,
                ModuleRecordWrite::Failed("write failed".to_owned())
            );
        }

        // If the first record cannot be encoded, the next save is unrelated.
        let observer = observe();
        assert_eq!(observer.load(a), Ok(None));
        assert!(observer.save(b, &[]).is_err());
        assert_eq!(store.0.take(), [("lookup", a), ("save", b)]);
    }

    #[test]
    fn a_stopped_check_names_its_cause_as_the_editor_door_does() {
        assert_eq!(
            inconclusive_detail(fln::Inconclusive::cancelled("elaborating `answer`")),
            "(cancelled) elaborating `answer`"
        );
        let exhausted = fln::Inconclusive::resource(ResourceUsage {
            reason: ResourceReason::ExecutionSteps,
            allowed: 10,
            observed: 11,
        })
        .with_progress("file 0, command 2");
        assert_eq!(
            inconclusive_detail(exhausted),
            "(execution_steps) execution_steps exhausted: allowed 10, observed 11 (at file 0, command 2)"
        );
        let missing = fln::Inconclusive::dependency_unavailable("module `Foo` has no verdict")
            .with_diagnostic(ErrorValue::ElaborationFailure {
                message: "unknown import".to_owned(),
            });
        assert_eq!(
            inconclusive_detail(missing),
            "(dependency_unavailable) module `Foo` has no verdict; typed cause ElaborationFailure: unknown import"
        );
    }

    #[test]
    fn a_faulted_check_names_the_broken_invariant_and_its_evidence() {
        let fault = fln::InternalFault::new("FL-INV-07", "verdict table disagrees");
        assert_eq!(
            fault_detail(fault.clone()),
            "FL-INV-07: verdict table disagrees"
        );
        assert_eq!(
            fault_detail(fault.with_evidence("run 7")),
            "FL-INV-07: verdict table disagrees (evidence: run 7)"
        );
    }
}
