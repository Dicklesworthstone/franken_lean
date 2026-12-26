//! Process-local reuse of immutable, successfully checked module snapshots.
//! Identity is exact bytes plus private dependency stamps, never a digest match.
use super::persisted::{
    KeyStep, ModuleDecision, ModuleProvenance, ModuleRecordLookup, ModuleRecordWrite,
    PendingRecord, PersistedModules, SourceModuleKey, SourceModuleRecord,
};
use super::*;
use crate::source_check::inspect::OriginSyntax;
use std::sync::Arc;

/// Retention limits, independent of checking limits. These count source bytes and
/// module snapshots, not allocator RSS. Terms remain under native checker budgets.
#[derive(Debug, Clone, Copy)]
pub struct SourceModuleCacheLimits {
    pub max_modules: usize,
    pub max_source_bytes: usize,
}
impl Default for SourceModuleCacheLimits {
    fn default() -> Self {
        Self {
            max_modules: 256,
            max_source_bytes: 4 * 1024 * 1024,
        }
    }
}

struct CachedModule {
    source: Arc<[u8]>,
    /// Stamps own no engine or dependencies, so eviction cannot retain old worlds
    /// transitively or recursively drop a dependency-shaped chain of snapshots.
    stamp: Arc<()>,
    dependencies: Vec<(Name, Arc<()>)>,
    /// Editor-only syntax. Follows this exact snapshot through dependency
    /// hits and disappears with it on a miss, eviction or clear.
    ilean_origins: Vec<Option<OriginSyntax>>,
    engine: Engine,
    public_environment: Option<Environment>,
    public_scope: Option<fln_elab::source::scope::SourceScope>,
    entry_declarations: Arc<[Name]>,
    entry_exported_declarations: Option<Arc<[Name]>>,
    export: Arc<replay::Export>,
    /// Present only after artifact-mode import/extension checks. Checking and
    /// compilation use different header semantics and cannot share cache hits.
    artifact: Option<Arc<artifacts::PendingArtifact>>,
    commands: usize,
    theorems: usize,
    base_root: LogicalRoot,
    result_root: LogicalRoot,
    work: usize,
    bytes: usize,
    scope: fln_elab::source::scope::SourceScope,
}
impl CachedModule {
    fn matches(&self, source: &[u8], dependencies: &[(Name, Arc<()>)]) -> bool {
        self.source.as_ref() == source
            && self.dependencies.len() == dependencies.len()
            && self
                .dependencies
                .iter()
                .zip(dependencies)
                .all(|((old_name, old), (name, new))| old_name == name && Arc::ptr_eq(old, new))
    }
    fn checked(&self) -> SourceFileCheck {
        SourceFileCheck {
            engine: self.engine.clone(),
            files: 1,
            commands: self.commands,
            theorems: self.theorems,
            base_logical_root: self.base_root,
            result_logical_root: self.result_root,
            scope: self.scope.clone(),
        }
    }
}

/// A reusable source-library checker bound to one immutable initial engine,
/// options map and checking budget. Create a new session to change any of them.
/// No API installs unverified cache entries or loads persisted cache bytes.
/// Only a completely successful graph replaces the retained closure. Failures
/// and cancellation leave the prior cache intact, but it is never returned as
/// an answer for different source bytes or dependency identities.
pub struct SourceModuleSession {
    base: Engine,
    contexts: Option<Arc<contexts::ImportContexts>>,
    implicit_init: bool,
    options: KVMap,
    limits: SourceModuleCheckLimits,
    retention: SourceModuleCacheLimits,
    entries: BTreeMap<Name, Arc<CachedModule>>,
    images: artifacts::LogicalImages,
    projection: Option<Arc<contexts::DeclarationProjection>>,
    source_bytes: usize,
    /// Only editor batches reuse a previous artifact's dependency prefix.
    editor_order: Option<Vec<Name>>,
}

#[derive(Debug)]
pub struct SourceModuleSessionCheck {
    pub checked: SourceModuleCheck,
    pub reused_modules: usize,
    pub elaborated_modules: usize,
}
impl SourceModuleSession {
    pub fn new(
        base: Engine,
        options: KVMap,
        limits: SourceModuleCheckLimits,
        retention: SourceModuleCacheLimits,
    ) -> Self {
        Self {
            base,
            contexts: None,
            implicit_init: false,
            options,
            limits,
            retention,
            entries: BTreeMap::new(),
            images: artifacts::LogicalImages::default(),
            projection: None,
            source_bytes: 0,
            editor_order: None,
        }
    }
    /// Bind reuse to a private council-checked import receipt. Every module
    /// is checked in its own declared external context, including on cold
    /// compilation; warm entries still require exact source/dependency identity.
    /// Caller-editable import reports and output bytes never supply authority.
    pub fn from_imports(
        imported: imported::SourceOleanImport,
        options: KVMap,
        limits: SourceModuleCheckLimits,
        retention: SourceModuleCacheLimits,
    ) -> Self {
        let mut contexts = imported.contexts;
        let mut session = Self::new(contexts.complete.clone(), options, limits, retention);
        let seed = contexts.session_seed.take();
        if retention.max_modules != 0 && retention.max_source_bytes != 0 {
            session.projection = seed.and_then(std::sync::OnceLock::into_inner);
        }
        session.contexts = Some(Arc::new(contexts));
        session
    }

    /// Bind source checking to the ordinary Lean frontend's implicit Init edge.
    /// This policy is immutable for the life of the session, so a cached prefix
    /// cannot cross from the explicit-import API into a different import world.
    pub fn from_lean_imports(
        imported: imported::SourceOleanImport,
        options: KVMap,
        limits: SourceModuleCheckLimits,
        retention: SourceModuleCacheLimits,
    ) -> Self {
        let mut session = Self::from_imports(imported, options, limits, retention);
        session.implicit_init = true;
        session
    }

    pub(in crate::source_check) fn uses_implicit_init(&self) -> bool {
        self.implicit_init
    }

    /// Observe an unfinished declaration against the exact checked import and
    /// command prefix. The declaration at the cursor is never admitted.
    pub fn inspect(
        &mut self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        offset: usize,
        kind: super::super::inspect::ObservationKind,
    ) -> Result<Outcome<super::super::inspect::SourceInspection>, SourceModuleCheckError> {
        super::super::inspect::module(self, modules, entry, offset, kind, self.limits)
    }

    /// Header-only editor observations use this session's fixed checking budget.
    pub(in crate::source_check) fn inspection_kernel_budget(&self) -> Budget {
        self.limits.source.admission.kernel
    }

    /// Only a complete, import-free entry can populate this slot. Its graph
    /// contains just this module, so at most one retained snapshot has rows.
    pub(in crate::source_check) fn retain_ilean_origins(
        &mut self,
        entry: &Name,
        source: &[u8],
        rows: Vec<Option<OriginSyntax>>,
    ) {
        if self.editor_order.is_some()
            && self.entries.len() == 1
            && let Some(cached) = self.entries.get_mut(entry).and_then(Arc::get_mut)
            && cached.artifact.is_none()
            && cached.commands == rows.len()
            && cached.matches(source, &[])
        {
            cached.ilean_origins = rows;
        }
    }

    pub(in crate::source_check) fn dependency_origins(
        &self,
        module: &Name,
        source: &[u8],
    ) -> &[Option<OriginSyntax>] {
        match self.entries.get(module) {
            Some(cached) if !cached.ilean_origins.is_empty() && cached.matches(source, &[]) => {
                &cached.ilean_origins
            }
            _ => &[],
        }
    }

    pub(in crate::source_check) fn imported_declaration_owners(
        &self,
        limit: usize,
    ) -> Result<BTreeMap<Name, Name>, SourceModuleCheckError> {
        let mut owners = BTreeMap::new();
        if let Some(contexts) = &self.contexts {
            for (index, (name, module)) in contexts.declaration_owners().enumerate() {
                if index >= limit {
                    return Err(SourceModuleCheckError::Limit {
                        resource: "ilean imported declaration owners",
                        limit,
                    });
                }
                owners.entry(name.clone()).or_insert_with(|| module.clone());
            }
        }
        Ok(owners)
    }

    /// Check a module closure and encode its own checked declarations as real
    /// `.olean` artifacts. Reuse is process-local, bound to this session's exact
    /// base, options, source bytes and dependency identities. No disk cache or
    /// caller-authored artifact can supply an admission result.
    ///
    /// Unlike `check`, this applies Lean's implicit Init imports and refuses
    /// unbound seeds and unsupported extension serialization. A failed check,
    /// encoding, or cancellation preserves the previous successful cache.
    pub fn compile(
        &mut self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        write_budget: OleanWriteBudget,
    ) -> Result<Outcome<SourceModuleBuild>, SourceModuleBuildError> {
        self.compile_with_cancel(modules, entry, write_budget, None)
    }

    /// Cancellation is checked during graph traversal and between artifact
    /// encodings, including immediately before cache/artifact publication.
    pub fn compile_with_cancel(
        &mut self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        write_budget: OleanWriteBudget,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceModuleBuild>, SourceModuleBuildError> {
        self.compile_with_records(modules, entry, write_budget, None, cancellation)
    }

    /// [`Self::compile_with_cancel`], also consulting and writing persisted module
    /// records (bead `franken_lean-z8j.1.1`). A module with a record for its exact key
    /// is re-admitted from it rather than elaborated, and only if the re-admission
    /// reaches every recorded root and the recorded artifact; any other record is
    /// refused and the module elaborated. Each module elaborated by a completely
    /// successful build gets a record. A persisted hit retains no end-of-file source
    /// scope, so `checked.scope` is empty when the entry itself was a hit.
    pub fn compile_with_records(
        &mut self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        write_budget: OleanWriteBudget,
        records: Option<PersistedModules<'_>>,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceModuleBuild>, SourceModuleBuildError> {
        artifacts::validate_base(&self.base, modules)?;
        let run = match run_collecting(
            &self.base,
            modules,
            entry,
            &self.options,
            self.limits,
            cancellation,
            RunOptions {
                cache: Some(CacheView {
                    entries: &self.entries,
                    projection: self.projection.clone(),
                    limits: self.retention,
                    observe_entry: None,
                    editor_order: None,
                    origins: OriginPass::None,
                }),
                collect_artifacts: true,
                implicit_init: true,
                contexts: self.contexts.as_deref(),
                records: records.map(|persisted| RecordOptions {
                    persisted,
                    write_budget,
                }),
                macros: None,
            },
        )
        .map_err(SourceModuleBuildError::Check)?
        {
            Outcome::Complete(run) => run,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut images = run.images;
        let artifacts = match artifacts::encode_pending_with(
            &run.artifacts,
            write_budget,
            cancellation,
            |pending, budget| {
                images.encode(&self.images, pending, budget, |name| {
                    run.entries.contains_key(name)
                })
            },
        )? {
            Outcome::Complete(artifacts) => artifacts,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut modules = run.provenance;
        if let Some(records) = records {
            for pending in &run.pending_records {
                let write = match artifacts
                    .iter()
                    .find(|artifact| artifact.name == pending.name)
                {
                    Some(artifact) => match pending.record(records.checker, artifact) {
                        Ok(record) => match records.store.save(pending.key, &record.to_bytes()) {
                            Ok(()) => ModuleRecordWrite::Stored,
                            Err(reason) => ModuleRecordWrite::Failed(reason),
                        },
                        Err(reason) => ModuleRecordWrite::Failed((*reason).to_owned()),
                    },
                    None => ModuleRecordWrite::Failed(
                        "no artifact was encoded for the module".to_owned(),
                    ),
                };
                if let Some(row) = modules.iter_mut().find(|row| {
                    row.name == pending.name && row.decision == ModuleDecision::Elaborated
                }) {
                    row.record_write = write;
                }
            }
        }
        self.entries = run.entries;
        self.images = images;
        self.projection = run.projection;
        self.source_bytes = run.source_bytes;
        Ok(Outcome::Complete(SourceModuleBuild {
            checked: run.result.checked,
            artifacts,
            reused_modules: run.result.reused_modules,
            elaborated_modules: run.result.elaborated_modules,
            persisted_modules: run.persisted_modules,
            modules,
        }))
    }

    pub fn retained_modules(&self) -> usize {
        self.entries.len()
    }
    pub fn retained_source_bytes(&self) -> usize {
        self.source_bytes
    }

    /// Start a bounded editor batch with this session's immutable checking
    /// inputs. Share the external receipt and its checked declaration projection
    /// only. Neither source snapshots nor compiler images cross this boundary.
    pub fn editor_session(&self) -> Self {
        Self {
            contexts: self.contexts.clone(),
            implicit_init: self.implicit_init,
            projection: self.projection.clone(),
            editor_order: Some(Vec::new()),
            ..Self::new(
                self.base.clone(),
                self.options.clone(),
                self.limits,
                self.retention,
            )
        }
    }

    /// Editor observations replay source without artifact-mode header and
    /// extension checks. Give them their own temporary cache when a compiler
    /// snapshot is live. Neither mode may use the other's entries as hits.
    pub(in crate::source_check) fn observing_metadata<T>(
        &mut self,
        observe: impl FnOnce(&mut Self) -> T,
    ) -> T {
        if !self.entries.values().any(|entry| entry.artifact.is_some()) {
            return observe(self);
        }
        observe(&mut self.editor_session())
    }

    pub fn set_trace_sink(&mut self, sink: Option<fln_core::trace_port::TraceSinkHandle>) {
        self.base = self.base.with_trace_sink(sink);
    }

    pub fn clear(&mut self) {
        self.entries.clear();
        if let Some(order) = &mut self.editor_order {
            order.clear();
        }
        self.images = artifacts::LogicalImages::default();
        self.projection = None;
        self.source_bytes = 0;
    }
    pub fn check(
        &mut self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
    ) -> Result<Outcome<SourceModuleSessionCheck>, SourceModuleCheckError> {
        self.check_with_cancel(modules, entry, None)
    }
    pub fn check_with_cancel(
        &mut self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceModuleSessionCheck>, SourceModuleCheckError> {
        self.check_observing(modules, entry, cancellation, None)
    }

    pub(in crate::source_check) fn check_observing(
        &mut self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        cancellation: Option<&dyn CancellationProbe>,
        observe_entry: Option<&mut dyn FnMut(crate::source_check::CommandPrefix<'_>)>,
    ) -> Result<Outcome<SourceModuleSessionCheck>, SourceModuleCheckError> {
        self.check_and_retain(
            modules,
            entry,
            cancellation,
            observe_entry,
            OriginPass::None,
        )
    }

    /// Lend the entry's imports to the origin walk. Observe a cache miss
    /// opportunistically, without turning an entry hit into a miss.
    pub(in crate::source_check) fn check_for_ilean(
        &mut self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        observe: &mut dyn FnMut(crate::source_check::CommandPrefix<'_>),
    ) -> Result<Outcome<(SourceModuleSessionCheck, OriginPrefix)>, SourceModuleCheckError> {
        let mut prefix = None;
        let run = self.check_and_retain(
            modules,
            entry,
            None,
            Some(observe),
            OriginPass::Capture(&mut prefix),
        )?;
        Ok(run.map_complete(|checked| (checked, OriginPrefix(prefix))))
    }

    fn check_and_retain(
        &mut self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        cancellation: Option<&dyn CancellationProbe>,
        observe_entry: Option<&mut dyn FnMut(crate::source_check::CommandPrefix<'_>)>,
        origins: OriginPass<'_>,
    ) -> Result<Outcome<SourceModuleSessionCheck>, SourceModuleCheckError> {
        let outcome = self.check_run(
            modules,
            entry,
            cancellation,
            observe_entry,
            self.retention,
            origins,
        )?;
        Ok(outcome.map_complete(|run| {
            if let Some(order) = &mut self.editor_order {
                order.clear();
                order.extend(
                    run.result
                        .checked
                        .module_order
                        .iter()
                        .take_while(|name| run.entries.contains_key(*name))
                        .cloned(),
                );
            }
            self.entries = run.entries;
            self.images = run.images;
            self.projection = run.projection;
            self.source_bytes = run.source_bytes;
            run.result
        }))
    }

    /// Origin queries truncate one module to its header to reconstruct the
    /// grammar at file entry. Read and charge exact dependency hits as usual,
    /// but never evict complete modules or retain a synthetic header snapshot.
    pub(in crate::source_check) fn check_import_prefix(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        prefix: Option<&mut OriginPrefix>,
    ) -> Result<Outcome<Engine>, SourceModuleCheckError> {
        let transient = SourceModuleCacheLimits {
            max_modules: 0,
            max_source_bytes: 0,
        };
        let origins = prefix.map_or(OriginPass::None, |prefix| {
            OriginPass::Consume(&mut prefix.0)
        });
        Ok(self
            .check_run(modules, entry, None, None, transient, origins)?
            .map_complete(|run| run.result.checked.checked.engine))
    }

    fn check_run(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        cancellation: Option<&dyn CancellationProbe>,
        mut observe_entry: Option<&mut dyn FnMut(crate::source_check::CommandPrefix<'_>)>,
        retention: SourceModuleCacheLimits,
        origins: OriginPass<'_>,
    ) -> Result<Outcome<Run>, SourceModuleCheckError> {
        let capture = matches!(origins, OriginPass::Capture(_));
        let view = CacheView {
            entries: &self.entries,
            projection: self.projection.clone(),
            limits: retention,
            origins,
            // Only the first complete check can consume another artifact's
            // snapshots. Header queries and observation use that check's closure.
            editor_order: if (capture || observe_entry.is_none()) && retention.max_modules != 0 {
                self.editor_order.as_deref()
            } else {
                None
            },
            observe_entry: observe_entry
                .as_mut()
                .map(|observer| observer as &mut dyn FnMut(crate::source_check::CommandPrefix<'_>)),
        };
        run_collecting(
            &self.base,
            modules,
            entry,
            &self.options,
            self.limits,
            cancellation,
            RunOptions {
                cache: Some(view),
                collect_artifacts: false,
                implicit_init: self.implicit_init,
                contexts: self.contexts.as_deref(),
                records: None,
                macros: None,
            },
        )
    }
}

pub(in crate::source_check) struct OriginPrefix(Option<Box<OriginImports>>);

enum OriginPass<'a> {
    None,
    Capture(&'a mut Option<Box<OriginImports>>),
    Consume(&'a mut Option<Box<OriginImports>>),
}

/// A successful entry's import replay, before its first command. Compare the
/// entire ordered predecessor list, including sources hidden from name lookup
/// that still contribute private implementations. Each nonempty stamp list
/// also pins the session's immutable base, receipt, options and checking limits.
struct OriginImports {
    entry: Name,
    header: SourceHeader,
    predecessors: Vec<Arc<()>>,
    private: Engine,
    public: Option<Engine>,
    work: usize,
    bytes: usize,
    replayed: usize,
}

impl OriginImports {
    fn matches(
        &self,
        module: SourceModuleInput<'_>,
        plan: &graph::Plan,
        stamps: &BTreeMap<usize, Arc<()>>,
        imports: &Meter,
    ) -> bool {
        module.name == &self.entry
            && module.source.len() == self.header.body_start.0
            && plan.headers[plan.entry] == self.header
            && stamps.len() == self.predecessors.len()
            && self
                .predecessors
                .iter()
                .zip(&plan.order)
                .all(|(old, index)| stamps.get(index).is_some_and(|new| Arc::ptr_eq(old, new)))
            && self.work <= imports.limits.max_work.saturating_sub(imports.work)
            && self.bytes
                <= imports
                    .limits
                    .max_extension_bytes
                    .saturating_sub(imports.bytes)
    }
}

pub(super) struct CacheView<'a> {
    entries: &'a BTreeMap<Name, Arc<CachedModule>>,
    projection: Option<Arc<contexts::DeclarationProjection>>,
    limits: SourceModuleCacheLimits,
    editor_order: Option<&'a [Name]>,
    origins: OriginPass<'a>,
    observe_entry: Option<&'a mut dyn FnMut(crate::source_check::CommandPrefix<'_>)>,
}
pub(super) struct RunOptions<'a> {
    pub(super) cache: Option<CacheView<'a>>,
    pub(super) collect_artifacts: bool,
    pub(super) implicit_init: bool,
    pub(super) contexts: Option<&'a contexts::ImportContexts>,
    /// Persisted module records; consulted only when collecting artifacts.
    pub(super) records: Option<RecordOptions<'a>>,
    /// Explicit macro work has no reusable-source or persisted-artifact key.
    pub(super) macros: Option<&'a mut imported_macros::ModuleMacroSession>,
}
pub(super) struct RecordOptions<'a> {
    pub(super) persisted: PersistedModules<'a>,
    /// The budget a hit's re-encoding is compared under.
    pub(super) write_budget: OleanWriteBudget,
}
pub(super) struct Run {
    pub(super) result: SourceModuleSessionCheck,
    pub(super) artifacts: Vec<Arc<artifacts::PendingArtifact>>,
    images: artifacts::LogicalImages,
    entries: BTreeMap<Name, Arc<CachedModule>>,
    projection: Option<Arc<contexts::DeclarationProjection>>,
    source_bytes: usize,
    pub(super) persisted_modules: usize,
    pub(super) provenance: Vec<ModuleProvenance>,
    pending_records: Vec<PendingRecord>,
}

/// Single execution path for stateless checks and reusable sessions. Cache hits
/// reserve the original work/extension charges so warming cannot bypass bounds.
pub(super) fn run(
    base: &Engine,
    modules: &[SourceModuleInput<'_>],
    entry: &Name,
    options: &KVMap,
    limits: SourceModuleCheckLimits,
    cancellation: Option<&dyn CancellationProbe>,
    cache: Option<CacheView<'_>>,
) -> Result<Outcome<Run>, SourceModuleCheckError> {
    run_collecting(
        base,
        modules,
        entry,
        options,
        limits,
        cancellation,
        RunOptions {
            cache,
            collect_artifacts: false,
            implicit_init: false,
            contexts: None,
            records: None,
            macros: None,
        },
    )
}

pub(super) fn run_collecting(
    base: &Engine,
    modules: &[SourceModuleInput<'_>],
    entry: &Name,
    options: &KVMap,
    limits: SourceModuleCheckLimits,
    cancellation: Option<&dyn CancellationProbe>,
    run_options: RunOptions<'_>,
) -> Result<Outcome<Run>, SourceModuleCheckError> {
    let RunOptions {
        mut cache,
        collect_artifacts,
        implicit_init,
        contexts,
        records,
        mut macros,
    } = run_options;
    if macros.is_some() && (cache.is_some() || records.is_some() || contexts.is_none()) {
        return Err(SourceModuleCheckError::ImportContext {
            module: entry.clone(),
            reason: "imported macro processing requires an uncached, receipt-bound run",
        });
    }
    let records = records.filter(|_| collect_artifacts);
    if cancellation.is_some_and(CancellationProbe::is_cancelled) {
        return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
            "source-modules/before-plan",
        )));
    }
    let mut meter = Meter {
        work: 0,
        bytes: 0,
        limits,
    };
    // Building each module's import world reads data import admission already bounded,
    // and is not charged to `meter` (see `SourceModuleCheckLimits::max_work`).
    let mut imports = Meter::for_imports(limits);
    let plan = if collect_artifacts || implicit_init {
        graph::Plan::with_implicit_init(modules, entry, base.imported_modules(), &mut meter, true)?
    } else {
        graph::Plan::new(modules, entry, base.imported_modules(), &mut meter)?
    };
    contexts::check_module_imports(contexts, &plan, modules)?;
    if plan.headers.iter().any(|header| header.module_system)
        && contexts.map_or(
            !base.imported_modules().is_empty() || base.has_checked_runtime_imports(),
            contexts::ImportContexts::has_inherited_imports,
        )
    {
        return Err(SourceModuleCheckError::ImportContext {
            module: entry.clone(),
            reason: "modern artifact imports require a retained SourceOleanImport receipt from an unambiguous import origin",
        });
    }
    let mut artifacts = Vec::new();
    let mut images = artifacts::LogicalImages::default();
    let base_logical_root = base.logical_root(options);
    let mut replay =
        contexts::ImportReplay::new(base, contexts, &plan, modules, options, cancellation);
    let mut stamps: BTreeMap<usize, Arc<()>> = BTreeMap::new();
    let mut pending = BTreeMap::new();
    // Like the checked modules, this is a candidate until the entire graph
    // succeeds, including artifact encoding and the final cancellation poll.
    let mut projection = cache.as_ref().and_then(|view| view.projection.clone());
    let mut retained_bytes = 0usize;
    let mut commands = 0usize;
    let mut theorems = 0usize;
    let mut replayed_declarations = 0usize;
    let mut reused_modules = 0usize;
    let mut elaborated_modules = 0usize;
    let mut persisted_modules = 0usize;
    let mut provenance = Vec::new();
    let mut pending_records = Vec::new();
    let mut result_roots: BTreeMap<usize, LogicalRoot> = BTreeMap::new();
    let mut public_result_roots: BTreeMap<usize, Option<LogicalRoot>> = BTreeMap::new();
    let mut entry_result = None;
    let mut entry_imported_logical_root = None;
    let mut entry_declarations = Vec::new();
    let mut entry_exported_declarations = None;
    let mut entry_public_environment = None;
    let mut entry_public_scope = None;
    // Source declarations replay in global postorder. A changed sibling can
    // also change the remaining command budget for the next file's partition.
    // Stop sharing at the first miss, even for independent siblings.
    let editor_order = cache.as_ref().and_then(|view| view.editor_order);
    let mut matching_prefix = true;
    for (position, &index) in plan.order.iter().enumerate() {
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-modules/before-module",
            )));
        }
        let steps = match contexts {
            Some(contexts) => contexts.order(index, &plan, modules, &mut imports)?,
            None => contexts::source_order(index, &plan, modules, &mut imports, false)?,
        };
        let import_all_modules =
            contexts::import_all_modules(plan.headers[index].module_system, &steps, modules);
        let dependencies: Vec<_> = steps
            .iter()
            .filter_map(|step| match step {
                contexts::Step::Source(dependency, _) => Some(*dependency),
                contexts::Step::External(_, _) => None,
            })
            .collect();
        if macros.is_some() {
            contexts
                .expect("macro processing requires retained contexts")
                .require_syntax_views(&steps)?;
        }
        let macro_imports: Vec<_> = if macros.is_some() {
            steps
                .iter()
                .filter_map(|step| match step {
                    contexts::Step::External(name, _) => Some(name.clone()),
                    contexts::Step::Source(_, _) => None,
                })
                .collect()
        } else {
            Vec::new()
        };
        let before = (imports.work, imports.bytes);
        let (imported_base, complete_external_replayed, local_declarations) = match contexts {
            Some(contexts) => {
                match contexts.finished_world(&steps, options, &mut imports, cancellation)? {
                    Some(Outcome::Complete(engine)) => (engine, true, None),
                    Some(Outcome::Inconclusive(reason)) => {
                        return Ok(Outcome::Inconclusive(reason));
                    }
                    Some(Outcome::InternalFault(fault)) => {
                        return Ok(Outcome::InternalFault(fault));
                    }
                    None => {
                        match contexts.project_for_session(
                            &steps,
                            options,
                            &mut imports,
                            cancellation,
                            &mut projection,
                        )? {
                            Outcome::Complete((engine, local)) => (engine, false, local),
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                    }
                }
            }
            None => (base.clone(), false, None),
        };
        let imported_base = if base.trace_sink().is_some() {
            imported_base.with_trace_sink(base.trace_sink().cloned())
        } else {
            imported_base
        };
        if collect_artifacts {
            artifacts::validate_import_scope(
                &imported_base,
                index,
                &dependencies,
                &plan,
                modules,
                &mut imports,
            )?;
        }
        let identities: Vec<_> = if cache.is_some() {
            dependencies
                .iter()
                .map(|dependency| {
                    (
                        modules[*dependency].name.clone(),
                        Arc::clone(stamps.get(dependency).expect("predecessor stamp")),
                    )
                })
                .collect()
        } else {
            Vec::new()
        };
        let module = modules[index];
        // A required observation needs a fresh entry. The initial metadata
        // check instead observes only on a miss, and only if a second check
        // would hit every predecessor, charging exactly its original work,
        // extension bytes and command count before reaching this same entry.
        let capture = cache
            .as_ref()
            .is_some_and(|view| matches!(view.origins, OriginPass::Capture(_)));
        let mut observe = if index == plan.entry {
            cache
                .as_mut()
                .filter(|_| !capture || pending.len() == position)
                .and_then(|view| view.observe_entry.take())
        } else {
            None
        };
        let hit = cache
            .as_ref()
            .filter(|_| capture || observe.is_none())
            .and_then(|view| view.entries.get(module.name))
            .filter(|cached| {
                cached.artifact.is_some() == collect_artifacts
                    && cached.matches(module.source, &identities)
                    // At a budget boundary let cold elaboration decide which
                    // stop wins, including its module and source diagnostics.
                    && editor_order.is_none_or(|order| {
                        matching_prefix
                            && order.get(position) == Some(module.name)
                            && cached.work <= limits.max_work.saturating_sub(meter.work)
                            && cached.bytes <= limits.max_extension_bytes.saturating_sub(meter.bytes)
                    })
            });
        matching_prefix &= hit.is_some();
        if let Some(sink) = base.trace_sink() {
            let mod_name = module.name.to_display_string();
            sink.emit(
                fln_core::trace_port::TraceRecord::new(
                    fln_core::trace_port::TracePhaseTag::Build,
                    fln_core::trace_port::TraceEventKind::BuildFacet,
                    fln_core::trace_port::TraceCompleteness::Observed,
                    if hit.is_some() {
                        "cache_hit"
                    } else {
                        "cache_miss"
                    },
                )
                .with_module(mod_name)
                .with_target(module.name.clone())
                .with_accepted(hit.is_some()),
            );
        }
        let keep = cache.as_ref().is_some_and(|view| {
            pending.len() < view.limits.max_modules
                && retained_bytes
                    .checked_add(module.source.len())
                    .is_some_and(|n| n <= view.limits.max_source_bytes)
        });
        let public_environment;
        let mut public_scope = None;
        let module_declarations: Arc<[Name]>;
        let module_exported_declarations: Option<Arc<[Name]>>;
        let mut checked = if let Some(cached) = hit {
            meter.work(cached.work)?;
            meter.bytes(cached.bytes)?;
            if let Some(artifact) = &cached.artifact {
                artifacts.push(Arc::clone(artifact));
            }
            replay.insert(index, Arc::clone(&cached.export));
            stamps.insert(index, Arc::clone(&cached.stamp));
            if keep {
                pending.insert(module.name.clone(), Arc::clone(cached));
                retained_bytes += module.source.len();
            }
            reused_modules += 1;
            public_environment = cached.public_environment.clone();
            public_scope = cached.public_scope.clone();
            module_declarations = Arc::clone(&cached.entry_declarations);
            module_exported_declarations = cached.entry_exported_declarations.clone();
            provenance.push(ModuleProvenance {
                name: module.name.clone(),
                decision: ModuleDecision::ReusedInSession,
                key: None,
                record: ModuleRecordLookup::NotConsulted,
                record_write: ModuleRecordWrite::NotAttempted,
                result_root: cached.result_root,
            });
            cached.checked()
        } else {
            let before_work = meter.work;
            let before_bytes = meter.bytes;
            let key = records.as_ref().map(|records| {
                let steps: Vec<_> = steps
                    .iter()
                    .map(|step| match step {
                        contexts::Step::External(name, _) => KeyStep::External(name.clone()),
                        contexts::Step::Source(dependency, _) => KeyStep::Source(
                            modules[*dependency].name.clone(),
                            *result_roots
                                .get(dependency)
                                .expect("postorder predecessor root"),
                            *public_result_roots
                                .get(dependency)
                                .expect("postorder predecessor public root"),
                        ),
                    })
                    .collect();
                SourceModuleKey::compute(
                    records.persisted.checker,
                    base.mode(),
                    options,
                    base_logical_root,
                    module.name,
                    module.source,
                    &steps,
                )
            });
            // The prefix plan and all dependency hits have already run. Only
            // the last, header-only module may consume the same checked
            // private and public import worlds, once, before export checks.
            let saved = match cache.as_mut().map(|view| &mut view.origins) {
                Some(OriginPass::Consume(slot))
                    if index == plan.entry
                        && slot.as_ref().is_some_and(|previous| {
                            previous.matches(module, &plan, &stamps, &imports)
                        }) =>
                {
                    slot.take()
                }
                _ => None,
            };
            let (imported, public_imports) = if let Some(saved) = saved {
                imports.work(saved.work)?;
                imports.bytes(saved.bytes)?;
                replayed_declarations += saved.replayed;
                (saved.private, saved.public)
            } else {
                let prior_work = imports.work;
                let prior_bytes = imports.bytes;
                let prior_replay = replayed_declarations;
                let (mut imported, replayed) =
                    match replay.declarations(imported_base, &steps, false, &mut imports)? {
                        Outcome::Complete(result) => result,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                replayed_declarations += replayed;
                if !complete_external_replayed {
                    let mut remaining = steps.as_slice();
                    if let Some(contexts) = contexts {
                        match contexts.replay_image_prefix(
                            &steps,
                            &mut imported,
                            &mut imports,
                            cancellation,
                        )? {
                            Outcome::Complete(n) => remaining = &steps[n..],
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        }
                    }
                    for step in remaining {
                        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                                "source-modules/before-import",
                            )));
                        }
                        let replayed = match step {
                            contexts::Step::Source(dependency, private) => replay
                                .export(*dependency)
                                .for_import(*private)
                                .replay_metadata(
                                    imported,
                                    modules[*dependency].name,
                                    &mut imports,
                                    cancellation,
                                )?,
                            contexts::Step::External(name, private) => contexts
                                .expect("external steps require import contexts")
                                .replay_metadata(
                                    name,
                                    *private,
                                    imported,
                                    &mut imports,
                                    cancellation,
                                )?,
                        };
                        imported = match replayed {
                            Outcome::Complete(engine) => engine,
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        };
                    }
                    if let Some(contexts) = contexts {
                        contexts.keep_world(&steps, options, &imported, before, &imports);
                    }
                }
                imported = match contexts::finish_imports(
                    imported,
                    &mut replay,
                    index,
                    false,
                    &mut imports,
                )? {
                    Outcome::Complete(engine) => engine,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                // Header-only modules and persisted hits still import a grammar
                // world. Receipt-bound macro runs perform this check below after
                // binding the physical category prerequisites for native replay;
                // those runs cannot consult caches or persisted records.
                if plan.headers[index].module_system && macros.is_none() {
                    grammar::SourceGrammar::for_environment(
                        imported.environment(),
                        Some(module.name),
                        true,
                    )
                    .map_err(|error| SourceModuleCheckError::Source {
                        module: module.name.clone(),
                        error: SourceCheckError::Command {
                            file: 0,
                            command: 0,
                            offset: plan.headers[index].body_start.0,
                            error: Box::new(error),
                        },
                    })?;
                }
                let public_imports = if plan.headers[index].module_system {
                    match visibility::imports(&mut replay, local_declarations, index, &mut imports)?
                    {
                        Outcome::Complete((engine, replayed)) => {
                            replayed_declarations += replayed;
                            Some(engine)
                        }
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                } else {
                    None
                };
                if index == plan.entry
                    && position != 0
                    && pending.len() == position
                    && editor_order.is_some()
                    && module.source.len() > plan.headers[index].body_start.0
                    && let Some(OriginPass::Capture(slot)) =
                        cache.as_mut().map(|view| &mut view.origins)
                {
                    **slot = Some(Box::new(OriginImports {
                        entry: module.name.clone(),
                        header: plan.headers[index].clone(),
                        predecessors: plan.order[..position]
                            .iter()
                            .map(|index| Arc::clone(&stamps[index]))
                            .collect(),
                        private: imported.clone(),
                        public: public_imports.clone(),
                        work: imports.work - prior_work,
                        bytes: imports.bytes - prior_bytes,
                        replayed: replayed_declarations - prior_replay,
                    }));
                }
                (imported, public_imports)
            };
            let after_steps_work = meter.work;
            let after_steps_bytes = meter.bytes;
            let mut lookup = ModuleRecordLookup::NotConsulted;
            let mut recorded = None;
            if let (Some(records), Some(key)) = (&records, key) {
                lookup = match records.persisted.store.load(key) {
                    Ok(None) => ModuleRecordLookup::Absent,
                    Err(reason) => ModuleRecordLookup::Unavailable(reason),
                    Ok(Some(bytes)) => match SourceModuleRecord::parse(
                        &bytes,
                        key,
                        records.persisted.checker,
                        module.name,
                    ) {
                        Err(refusal) => ModuleRecordLookup::Refused(refusal),
                        Ok(record) => match persisted::readmit(
                            &record,
                            module.name,
                            &plan.headers[index],
                            &imported,
                            public_imports.as_ref(),
                            options,
                            records.write_budget,
                            &mut meter,
                            cancellation,
                        )? {
                            Outcome::Complete(Ok(hit)) => {
                                // Charge what elaborating the module charged, so a warm
                                // build meets the bounds a cold build would.
                                let replayed = meter.work - after_steps_work;
                                meter.work(hit.work.saturating_sub(replayed))?;
                                let copied = meter.bytes - after_steps_bytes;
                                meter.bytes(hit.bytes.saturating_sub(copied))?;
                                recorded = Some(hit);
                                ModuleRecordLookup::Hit
                            }
                            Outcome::Complete(Err(refusal)) => ModuleRecordLookup::Refused(refusal),
                            Outcome::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            Outcome::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                        },
                    },
                };
            }
            if let Some(mut hit) = recorded {
                replay.insert_record(index, &mut hit);
                artifacts.push(Arc::clone(&hit.artifact));
                if keep {
                    images.retain(hit.image);
                }
                if plan.headers[index].module_system {
                    replayed_declarations += hit.export.declarations.len();
                }
                public_environment = hit.public_environment.clone();
                module_declarations = Arc::from(
                    hit.engine
                        .environment()
                        .constants_added_since(imported.environment())
                        .map(|(name, _)| name.clone())
                        .collect::<Vec<_>>(),
                );
                module_exported_declarations = public_environment.as_ref().map(|pub_env| {
                    let pub_base = public_imports
                        .as_ref()
                        .map_or(imported.environment(), Engine::environment);
                    Arc::from(
                        pub_env
                            .constants_added_since(pub_base)
                            .map(|(name, _)| name.clone())
                            .collect::<Vec<_>>(),
                    )
                });
                let scope = fln_elab::source::scope::SourceScope {
                    private_module: plan.headers[index]
                        .module_system
                        .then(|| module.name.clone()),
                    source_module: Some(module.name.clone()),
                    import_all_modules: import_all_modules.clone(),
                    ..hit.engine.base_source_scope()
                };
                let checked = SourceFileCheck {
                    engine: hit.engine.clone(),
                    files: 1,
                    commands: hit.commands,
                    theorems: hit.theorems,
                    base_logical_root: hit.base_root,
                    result_logical_root: hit.result_root,
                    scope: scope.clone(),
                };
                if cache.is_some() {
                    let stamp = Arc::new(());
                    stamps.insert(index, Arc::clone(&stamp));
                    if keep {
                        pending.insert(
                            module.name.clone(),
                            Arc::new(CachedModule {
                                source: Arc::from(module.source),
                                stamp,
                                dependencies: identities,
                                ilean_origins: Vec::new(),
                                engine: hit.engine,
                                public_environment: hit.public_environment,
                                public_scope: None,
                                entry_declarations: Arc::clone(&module_declarations),
                                entry_exported_declarations: module_exported_declarations.clone(),
                                export: Arc::clone(&hit.export),
                                artifact: Some(Arc::clone(&hit.artifact)),
                                commands: hit.commands,
                                theorems: hit.theorems,
                                base_root: hit.base_root,
                                result_root: hit.result_root,
                                work: meter.work - before_work,
                                bytes: meter.bytes - before_bytes,
                                scope,
                            }),
                        );
                        retained_bytes += module.source.len();
                    }
                }
                persisted_modules += 1;
                provenance.push(ModuleProvenance {
                    name: module.name.clone(),
                    decision: ModuleDecision::Cached,
                    key,
                    record: lookup,
                    record_write: ModuleRecordWrite::NotAttempted,
                    result_root: hit.result_root,
                });
                checked
            } else {
                // Measured from here, so a refused record's re-admission is not
                // recorded as elaboration work.
                let elaboration_work = meter.work;
                let elaboration_bytes = meter.bytes;
                let mut declarations = Vec::new();
                let header = &plan.headers[index];
                let mut public = public_imports.map(|engine| {
                    visibility::PublicWorld::new(module.name, engine, &mut meter, cancellation)
                });
                let source = &module.source[header.body_start.0..];
                let mut source_limits = limits.source;
                source_limits.max_commands = source_limits.max_commands.saturating_sub(commands);
                let mut physical_parsers = None;
                let mut check = |session: Option<
                    &mut crate::imported_macros::source::FileSession<'_>,
                >| {
                    if collect_artifacts {
                        physical_parsers =
                            session.as_deref().map(|session| session.parsers().clone());
                    }
                    if source.is_empty() {
                        if let Some(session) = session {
                            grammar::SourceGrammar::for_engine_with_parsers(
                                &imported,
                                Some(module.name),
                                header.module_system,
                                header.prelude,
                                &header.imports,
                                Some(session.parsers()),
                            )
                            .map_err(|error| {
                                SourceCheckError::Command {
                                    file: 0,
                                    command: 0,
                                    offset: 0,
                                    error: Box::new(error),
                                }
                            })?;
                        }
                        let root = imported.logical_root(options);
                        Ok(Outcome::Complete(SourceFileCheck {
                            engine: imported.clone(),
                            files: 1,
                            commands: 0,
                            theorems: 0,
                            base_logical_root: root,
                            result_logical_root: root,
                            scope: fln_elab::source::scope::SourceScope {
                                private_module: header.module_system.then(|| module.name.clone()),
                                source_module: Some(module.name.clone()),
                                import_all_modules: import_all_modules.clone(),
                                ..imported.base_source_scope()
                            },
                        }))
                    } else {
                        imported.check_source_files_recording(
                            &[source],
                            options,
                            source_limits,
                            Some(&mut declarations),
                            header.module_system.then_some(module.name),
                            Some(module.name),
                            &import_all_modules,
                            public.as_mut(),
                            Some((module.source, header.body_start)),
                            session,
                            collect_artifacts,
                            cancellation,
                            observe.take(),
                        )
                    }
                };
                let result = match macros.as_deref_mut() {
                    Some(macros) => macros.check_module(
                        module.name,
                        &macro_imports,
                        &imported,
                        cancellation,
                        |session| check(Some(session)),
                    ),
                    None => check(None),
                }
                .map_err(|mut error| {
                    match &mut error {
                        SourceCheckError::Scope { offset, .. }
                        | SourceCheckError::Command { offset, .. }
                        | SourceCheckError::ImportedMacro { offset, .. } => {
                            *offset = offset.saturating_add(header.body_start.0);
                        }
                        _ => {}
                    }
                    SourceModuleCheckError::Source {
                        module: module.name.clone(),
                        error,
                    }
                })?;
                let checked = match result {
                    Outcome::Complete(checked) => checked,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                public_scope = public.as_ref().map(|world| world.scope().clone());
                let public_base = public.as_ref().map(|world| world.file_base().clone());
                let public_export;
                (public_export, public_environment) = public
                    .map(|world| world.finish(checked.engine.environment()))
                    .transpose()?
                    .unzip();
                module_declarations = Arc::from(
                    checked
                        .engine
                        .environment()
                        .constants_added_since(imported.environment())
                        .map(|(name, _)| name.clone())
                        .collect::<Vec<_>>(),
                );
                module_exported_declarations = public_base
                    .as_ref()
                    .zip(public_environment.as_ref())
                    .map(|(pub_base, pub_env)| {
                        Arc::from(
                            pub_env
                                .constants_added_since(pub_base)
                                .map(|(name, _)| name.clone())
                                .collect::<Vec<_>>(),
                        )
                    });
                let export = if let Some(export) = public_export {
                    replayed_declarations += export.declarations.len();
                    export.with_private(replay::Export::capture(
                        module.name,
                        imported.environment(),
                        checked.engine.environment(),
                        declarations,
                        &mut meter,
                    )?)
                } else {
                    replay::Export::capture(
                        module.name,
                        imported.environment(),
                        checked.engine.environment(),
                        declarations,
                        &mut meter,
                    )?
                };
                let export = Arc::new(export.for_source_imports());
                let artifact = if collect_artifacts {
                    export.require_artifact_support(module.name)?;
                    let artifact = Arc::new(artifacts::PendingArtifact::capture(
                        module.name,
                        header,
                        artifacts::ArtifactImports {
                            environment: imported.environment(),
                            parsers: physical_parsers.as_ref(),
                        },
                        &checked.engine,
                        public_base.as_ref().zip(public_environment.as_ref()),
                        options,
                        &mut meter,
                    )?);
                    artifacts.push(Arc::clone(&artifact));
                    Some(artifact)
                } else {
                    None
                };
                if cache.is_some() {
                    let stamp = Arc::new(());
                    stamps.insert(index, Arc::clone(&stamp));
                    if keep {
                        pending.insert(
                            module.name.clone(),
                            Arc::new(CachedModule {
                                source: Arc::from(module.source),
                                stamp,
                                dependencies: identities,
                                ilean_origins: Vec::new(),
                                engine: checked.engine.clone(),
                                public_environment: public_environment.clone(),
                                public_scope: public_scope.clone(),
                                entry_declarations: Arc::clone(&module_declarations),
                                entry_exported_declarations: module_exported_declarations.clone(),
                                export: Arc::clone(&export),
                                artifact,
                                commands: checked.commands,
                                theorems: checked.theorems,
                                base_root: checked.base_logical_root,
                                result_root: checked.result_logical_root,
                                work: meter.work - before_work,
                                bytes: meter.bytes - before_bytes,
                                scope: checked.scope.clone(),
                            }),
                        );
                        retained_bytes += module.source.len();
                    }
                }
                if let Some(key) = key {
                    let public_roots = public_base.as_ref().zip(public_environment.as_ref()).map(
                        |(base, result)| (base.logical_root(options), result.logical_root(options)),
                    );
                    pending_records.push(PendingRecord {
                        name: module.name.clone(),
                        key,
                        export: Arc::clone(&export),
                        base_root: checked.base_logical_root,
                        result_root: checked.result_logical_root,
                        public_roots,
                        commands: checked.commands,
                        theorems: checked.theorems,
                        work: meter.work - elaboration_work,
                        bytes: meter.bytes - elaboration_bytes,
                    });
                }
                provenance.push(ModuleProvenance {
                    name: module.name.clone(),
                    decision: ModuleDecision::Elaborated,
                    key,
                    record: lookup,
                    record_write: ModuleRecordWrite::NotAttempted,
                    result_root: checked.result_logical_root,
                });
                replay.insert(index, export);
                elaborated_modules += 1;
                checked
            }
        };
        result_roots.insert(index, checked.result_logical_root);
        public_result_roots.insert(
            index,
            public_environment
                .as_ref()
                .map(|environment| environment.logical_root(options)),
        );
        // Semantic source limits apply to reused modules too, including when a
        // changed sibling consumes more of the same aggregate command budget.
        commands = commands
            .checked_add(checked.commands)
            .filter(|n| *n <= limits.source.max_commands)
            .ok_or(SourceModuleCheckError::Limit {
                resource: "commands",
                limit: limits.source.max_commands,
            })?;
        theorems += checked.theorems;
        if index == plan.entry {
            entry_imported_logical_root = Some(checked.base_logical_root);
            entry_declarations = module_declarations.to_vec();
            entry_exported_declarations = module_exported_declarations.map(|names| names.to_vec());
            checked.files = plan.order.len();
            checked.commands = commands;
            checked.theorems = theorems;
            checked.base_logical_root = base_logical_root;
            entry_result = Some(checked);
            entry_public_environment = public_environment;
            entry_public_scope = public_scope;
        }
    }
    if cancellation.is_some_and(CancellationProbe::is_cancelled) {
        return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
            "source-modules/before-publication",
        )));
    }
    Ok(Outcome::Complete(Run {
        artifacts,
        images,
        result: SourceModuleSessionCheck {
            checked: SourceModuleCheck {
                checked: entry_result.expect("entry is last in its postorder"),
                module_order: plan
                    .order
                    .iter()
                    .map(|&index| modules[index].name.clone())
                    .collect(),
                replayed_declarations,
                entry_imported_logical_root: entry_imported_logical_root
                    .expect("entry is last in its postorder"),
                entry_declarations,
                entry_exported_declarations,
                public_environment: entry_public_environment,
                public_scope: entry_public_scope,
            },
            reused_modules,
            elaborated_modules,
        },
        projection: if pending.is_empty() { None } else { projection },
        entries: pending,
        source_bytes: retained_bytes,
        persisted_modules,
        provenance,
        pending_records,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn editor_batch_origin_imports_require_the_same_header_and_predecessors() {
        let base = Name::from_components(["Base"]);
        let top = Name::from_components(["Top"]);
        let mut inputs = [
            SourceModuleInput {
                name: &base,
                source: b"module\nprelude\npublic axiom T : Type\nprivate axiom hidden : T\n",
            },
            SourceModuleInput {
                name: &top,
                source: b"module\nprelude\npublic import Base\npublic axiom first : T\n",
            },
        ];
        let mut editor = SourceModuleSession::from_lean_imports(
            imported::SourceOleanImport::empty(&KVMap::new()),
            KVMap::new(),
            SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
                Budget::for_stack_bytes(2 * 1024 * 1024),
            ))),
            SourceModuleCacheLimits::default(),
        )
        .editor_session();
        let (_, mut prefix) = editor
            .check_for_ilean(&inputs, &top, &mut |_| {})
            .unwrap()
            .into_complete()
            .unwrap();
        let hidden = editor.entries[&base]
            .entry_declarations
            .iter()
            .find(|name| fln_elab::source::scope::SourceScope::is_private_name(name))
            .unwrap();
        let check = |inputs: &[SourceModuleInput<'_>], prefix: Option<&mut OriginPrefix>| {
            editor
                .check_import_prefix(inputs, &top, prefix)
                .unwrap()
                .into_complete()
                .unwrap()
        };
        // Same header length and module name, but a different private view.
        inputs[1].source = b"module\nprelude\nimport all Base   \n";
        assert_eq!(
            inputs[1].source.len(),
            prefix.0.as_ref().unwrap().header.body_start.0
        );
        assert!(
            check(&inputs, Some(&mut prefix))
                .environment()
                .contains(hidden)
        );
        assert!(prefix.0.is_some());
        // Same entry header and dependency name, different declaration.
        inputs[1].source = b"module\nprelude\npublic import Base\n";
        let original = inputs[0].source;
        inputs[0].source = b"module\nprelude\npublic axiom U : Type\nprivate axiom hidden : U\n";
        let changed = check(&inputs, Some(&mut prefix));
        assert!(
            changed
                .environment()
                .contains(&Name::from_components(["U"]))
        );
        assert!(prefix.0.is_some());
        inputs[0].source = original;
        let replay = check(&inputs, None);
        let hit = check(&inputs, Some(&mut prefix));
        assert!(
            prefix.0.is_none(),
            "the identical prefix consumed its import worlds"
        );
        assert_eq!(
            hit.logical_root(&KVMap::new()),
            replay.logical_root(&KVMap::new())
        );
        assert!(hit.environment().contains(&Name::from_components(["T"])));
        assert!(!hit.environment().contains(hidden));
        assert!(
            !hit.environment()
                .contains(&Name::from_components(["first"]))
        );
    }

    #[test]
    fn editor_batch_rechecks_later_siblings_with_the_remaining_partition_budget() {
        let left = Name::from_components(["Left"]);
        let right = Name::from_components(["Right"]);
        let top = Name::from_components(["Top"]);
        let mut inputs = [
            SourceModuleInput {
                name: &left,
                source: b"prelude\naxiom L : Type\n",
            },
            SourceModuleInput {
                name: &right,
                source: b"prelude\naxiom R : Type\n/-! Details -/\naxiom S : Type\n",
            },
            SourceModuleInput {
                name: &top,
                source: b"prelude\nimport Left\nimport Right\n",
            },
        ];
        let mut limits = SourceCheckLimits::new(EngineAdmissionLimits::new(
            Budget::for_stack_bytes(2 * 1024 * 1024),
        ));
        limits.max_commands = 4;
        let compiler = SourceModuleSession::new(
            Engine::builder().build_empty(),
            KVMap::new(),
            SourceModuleCheckLimits::new(limits),
            SourceModuleCacheLimits::default(),
        );
        let mut editor = compiler.editor_session();
        editor
            .ilean(&inputs, &top, Default::default())
            .unwrap()
            .into_complete()
            .unwrap();
        // Right's module doc counts in its partition but not in its final
        // command count. A hit charging just the two axioms would now pass.
        assert_eq!(editor.entries[&right].commands, 2);
        inputs[0].source = b"prelude\naxiom L : Type\naxiom M : Type\n";
        for session in [&mut compiler.editor_session(), &mut editor] {
            assert!(matches!(
                session.ilean(&inputs, &top, Default::default()),
                Err(SourceModuleCheckError::Source {
                    module,
                    error: SourceCheckError::Limit {
                        resource: "commands",
                        limit: 2,
                    },
                }) if module == right
            ));
        }
    }

    #[test]
    fn editor_batch_reuses_only_checked_dependency_snapshots() {
        let base = Name::from_components(["Base"]);
        let top = Name::from_components(["Top"]);
        let mut inputs = [
            SourceModuleInput {
                name: &base,
                source: b"prelude\nnoncomputable def identity (A : Type) (a : A) : A := a\n",
            },
            SourceModuleInput {
                name: &top,
                source: b"prelude\nimport Base\nnoncomputable def again (A : Type) (a : A) : A := identity A a\n",
            },
        ];
        let mut compiler = SourceModuleSession::from_lean_imports(
            imported::SourceOleanImport::empty(&KVMap::new()),
            KVMap::new(),
            SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
                Budget::for_stack_bytes(2 * 1024 * 1024),
            ))),
            SourceModuleCacheLimits::default(),
        );
        let build = compiler
            .compile(&inputs, &top, OleanWriteBudget::default())
            .unwrap()
            .into_complete()
            .unwrap();
        let mut editor = compiler.editor_session();
        assert_eq!(editor.retained_modules(), 0);
        let metadata = |session: &mut SourceModuleSession, inputs: &[SourceModuleInput<'_>]| {
            let entry = inputs.last().unwrap().name;
            let result = session
                .ilean(inputs, entry, Default::default())
                .unwrap()
                .into_complete()
                .unwrap();
            crate::encode_ilean(&result, Default::default()).unwrap()
        };
        metadata(&mut editor, &inputs[..1]);
        let cached = Arc::clone(&editor.entries[&base]);
        assert!(cached.artifact.is_none());
        assert!(compiler.entries[&base].artifact.is_some());
        let cold = metadata(&mut compiler, &inputs);
        assert_eq!(metadata(&mut editor, &inputs), cold);
        // A fresh elaboration of identical bytes would have a new snapshot.
        assert!(Arc::ptr_eq(&cached, &editor.entries[&base]));
        let previous_entry = Arc::clone(&editor.entries[&top]);
        assert_eq!(metadata(&mut editor, &inputs), cold);
        assert!(!Arc::ptr_eq(&previous_entry, &editor.entries[&top]));
        let warm = compiler
            .compile(&inputs, &top, OleanWriteBudget::default())
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!((warm.reused_modules, warm.elaborated_modules), (2, 0));
        for (original, current) in build.artifacts.iter().zip(&warm.artifacts) {
            assert_eq!(original.bytes, current.bytes);
        }
        inputs[0].source = b"prelude\nnoncomputable def renamed (A : Type) (a : A) : A := a\n";
        assert!(matches!(
            editor.ilean(&inputs, &top, Default::default()),
            Err(SourceModuleCheckError::Source { module, .. }) if module == top
        ));
        assert!(Arc::ptr_eq(&cached, &editor.entries[&base]));
    }
}
