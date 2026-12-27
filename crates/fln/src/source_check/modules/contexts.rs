//! Per-module external worlds assembled only from retained council-checked entries.
//! Native metadata is replayed in the same mixed source/artifact postorder as
//! declarations. A sibling's imports are never an ambient source environment.
use super::base_image_cache::worlds::{
    JournalMarks, MAX_WORLDS, Marking, World, WorldSteps, Worlds, world_steps,
};
use super::*;
use fln_env::environment::EnvironmentEntry;
use fln_env::extensions::ExtensionState;
use std::sync::{Arc, OnceLock};

#[derive(Debug)]
struct PublicModule {
    decoded: Arc<DecodedOlean>,
    artifact_len: u64,
    before: Environment,
    after: Environment,
    same_syntax: bool,
}

impl PublicModule {
    /// Whether both readers find in this part the declaration that the complete module has under
    /// the name of `constant`, but for the handles of syntax objects: an offset in this file here,
    /// an address there. Neither reader interprets them, and no judgement depends on metadata.
    fn states(
        &self,
        constant: &ConstantInfo,
        complete: &ConstantInfo,
        limits: OleanCheckLimits,
    ) -> bool {
        exported_header_agrees_with_base(
            constant,
            complete,
            self.decoded.header.base_addr,
            self.artifact_len,
        ) && fln_admission::ArtifactReadings::new(&self.decoded.independent).is_ok_and(|readings| {
            readings
                .objection(constant, limits.admission.checker.decode)
                .is_none()
        })
    }

    /// This part without the declarations in `settled`, in both readings.
    fn without(&self, settled: &BTreeSet<Name>, limits: OleanCheckLimits) -> Arc<DecodedOlean> {
        if settled.is_empty() {
            return Arc::clone(&self.decoded);
        }
        let mut decoded = (*self.decoded).clone();
        decoded
            .constants
            .retain(|constant| !settled.contains(constant.name()));
        if let IndependentReading::Read(rows) = &mut decoded.independent {
            let settled: Vec<_> = settled
                .iter()
                .filter_map(|name| {
                    fln_admission::decode_checker_name(name, limits.admission.checker.decode).ok()
                })
                .collect();
            rows.retain(|(name, _)| !settled.contains(name));
        }
        Arc::new(decoded)
    }
}

#[derive(Debug)]
struct ExternalModule {
    imports: Vec<Name>,
    import_specs: Vec<OleanModuleImport>,
    is_module: bool,
    companion_parts_loaded: bool,
    entries: Vec<EnvironmentEntry>,
    // Positions and names of subsumed proofs absent from the exact entry stream.
    omitted_entries: Vec<(usize, Name)>,
    before: Environment,
    after: Environment,
    public: Option<PublicModule>,
}

/// The checked entries of the modules one external module transitively imports,
/// keyed by each module's `_private.<module>.0` prefix (`foreign_private_entry`)
/// and lazily indexed across the exact transitive closure (`foreign_imported_entry`).
struct ForeignPrivate<'s> {
    closure: BTreeSet<&'s Name>,
    prefixes: BTreeMap<Name, &'s Name>,
    entries: BTreeMap<&'s Name, BTreeMap<&'s Name, &'s ConstantInfo>>,
    imported_entries: Option<BTreeMap<&'s Name, &'s ConstantInfo>>,
}

/// Lightweight module-graph descriptor serialized into Section 8 (`FLNMETA1`)
/// of a sealed `fln.baseimg/1` base image (bead `fln-rc1218-bridge-program-gtxv.13`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct BaseImageModuleMeta {
    pub(super) name: Name,
    pub(super) is_module: bool,
    pub(super) companion_parts_loaded: bool,
    pub(super) import_specs: Vec<OleanModuleImport>,
}

/// Private provenance, independent of the public, caller-editable import report.
#[derive(Debug)]
pub(super) struct ImportContexts {
    // Keep receipts distinct even when every module name and digest agrees.
    identity: Arc<()>,
    // Only the owner requesting a second pass opts into retaining a world.
    pub(super) session_seed: Option<OnceLock<Arc<DeclarationProjection>>>,
    origin: Engine,
    declarations: Engine,
    pub(super) complete: Engine,
    modules: BTreeMap<Name, ExternalModule>,
    declaration_order: Vec<Name>,
    complete_order: Vec<Name>,
    image_replay: Option<ImageReplay>,
    /// The same of a closure that is not from an image, once somebody has asked for it.
    measured_replay: OnceLock<ImageReplay>,
    check_limits: Option<OleanCheckLimits>,
    /// Finished worlds of `module` files, where a sealed image may hold them.
    pub(super) worlds: Option<Worlds>,
}

/// The source files of a run, for which the worlds they ask for can be ready beforehand.
#[derive(Clone, Copy)]
pub struct SourceProgram<'a> {
    pub modules: &'a [SourceModuleInput<'a>],
    /// Files from which all the others are reached.
    pub targets: &'a [Name],
    /// Whether a file outside the module system imports `Init` without saying so.
    pub implicit_init: bool,
    pub limits: SourceModuleCheckLimits,
}

/// Per-module replay can interleave extension entries differently from
/// whole-world activation (for example, activating one named simp set at a time).
#[derive(Debug)]
pub(super) struct ImageReplay {
    pub(super) costs: Vec<ImageReplayCost>,
    pub(super) extensions: Vec<ExtensionState>,
    /// Which rows of `extensions` are whose.
    pub(super) marks: Arc<JournalMarks>,
    pub(super) owners: super::base_image_cache::LazyBaseImageOwners,
}

/// One module's observations during the validated private journal replay.
/// The enclosing traversal owns the separate before-import checkpoint.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct ImageReplayCost {
    pub(super) work: usize,
    pub(super) bytes: usize,
    pub(super) extension_polls: usize,
    pub(super) declaration_polls: usize,
}

/// What the commands of a module begin with.
pub(super) struct ModuleStart {
    pub(super) steps: Vec<Step>,
    pub(super) engine: Engine,
    pub(super) import_all_modules: Vec<Name>,
    pub(super) grammar: Option<super::grammar::SourceGrammar>,
    /// What importers see of the imports, for a file of the module system.
    pub(super) public: Option<Engine>,
    pub(super) projection: Option<Arc<DeclarationProjection>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Step {
    Source(usize, bool),
    External(Name, bool),
}

/// Name lookup follows the checked closure, including later upgrades of an
/// earlier import. Legacy roots load implementations without gaining access
/// to their private names.
pub(super) fn import_all_modules(
    module_system: bool,
    steps: &[Step],
    modules: &[SourceModuleInput<'_>],
) -> Vec<Name> {
    if !module_system {
        return Vec::new();
    }
    steps
        .iter()
        .filter_map(|step| match step {
            Step::Source(dependency, true) => Some(modules[*dependency].name.clone()),
            Step::External(name, true) => Some(name.clone()),
            _ => None,
        })
        .collect()
}

/// What the modules from outside contribute to a world that source files take part in. Making
/// it from those modules is what takes long, and it is the same for all source files with the
/// same imports.
pub(super) struct ExternalPart {
    /// Their declarations, and none of their metadata yet.
    pub(super) engine: Engine,
    /// Their journals as they are without any source file between them.
    journals: BTreeMap<Name, ExtensionState>,
    marks: Arc<JournalMarks>,
    executable_opaques: Arc<BTreeSet<Name>>,
    runtime_initializers: Arc<BTreeSet<Name>>,
}

impl ExternalPart {
    /// Give `engine`, which has the declarations of a whole world, the metadata of the first
    /// `modules` modules from outside. No source file comes before them.
    fn begin(&self, mut engine: Engine, modules: usize) -> Option<Engine> {
        let journals = self.marks.journals_after(modules, &self.journals)?;
        engine.environment = engine.environment.with_extensions_bulk(journals).ok()?;
        Arc::make_mut(&mut engine.executable_opaques)
            .extend(self.executable_opaques.iter().cloned());
        Arc::make_mut(&mut engine.runtime_initializers)
            .extend(self.runtime_initializers.iter().cloned());
        Some(engine)
    }

    /// Add the metadata of the module from outside at `position`.
    fn add(&self, mut engine: Engine, position: usize) -> Option<Engine> {
        for (journal, rows) in self.marks.rows_of(position) {
            let journal = self.journals.get(journal)?;
            engine.environment = engine.environment.with_rows_of(journal, rows).ok()?;
        }
        Some(engine)
    }
}

/// The public pass still has to match the entire local plan.
pub(super) struct LocalDeclarations<'a> {
    steps: &'a [Step],
    pub(super) projection: Arc<DeclarationProjection>,
}

/// Only external declarations, before any source declarations, journals
/// or private metadata are replayed. A session retains at most one.
#[derive(Debug)]
pub(super) struct DeclarationProjection {
    receipt: Arc<()>,
    external: Vec<(Name, bool)>,
    options: KVMap,
    admission: EngineAdmissionLimits,
    // Excludes the initial charge for the current mixed plan's length.
    work: usize,
    bytes: usize,
    polls: Option<Vec<std::ops::RangeInclusive<usize>>>,
    engine: Engine,
}

fn external_steps(steps: &[Step]) -> impl Iterator<Item = (&Name, bool)> {
    steps.iter().filter_map(|step| match step {
        Step::External(name, private) => Some((name, *private)),
        Step::Source(..) => None,
    })
}

impl DeclarationProjection {
    fn replay(
        &self,
        contexts: &ImportContexts,
        steps: &[Step],
        options: &KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Option<Outcome<Engine>>, SourceModuleCheckError> {
        let Some(work) = self.work.checked_add(steps.len()) else {
            return Ok(None);
        };
        // Fall back before charging anything if a partial charge might fail.
        // The original projection then determines which stop wins.
        if !Arc::ptr_eq(&self.receipt, &contexts.identity)
            || &self.options != options
            || self.admission != meter.limits.source.admission
            || work > meter.limits.max_work.saturating_sub(meter.work)
            || self.bytes > meter.limits.max_extension_bytes.saturating_sub(meter.bytes)
            || (cancellation.is_some() && (self.polls.is_none() || self.bytes != 0))
            || !external_steps(steps).eq(self.external.iter().map(|(name, all)| (name, *all)))
        {
            return Ok(None);
        }
        meter.work(steps.len())?;
        let mut charged = 0;
        if let (Some(probe), Some(ranges)) = (cancellation, &self.polls) {
            for offset in ranges.iter().cloned().flatten() {
                meter.work(offset - charged)?;
                charged = offset;
                if probe.is_cancelled() {
                    return Ok(Some(Outcome::Inconclusive(Inconclusive::cancelled(
                        "source-modules/project-import",
                    ))));
                }
            }
        }
        meter.work(self.work - charged)?;
        meter.bytes(self.bytes)?;
        Ok(Some(Outcome::Complete(self.engine.clone())))
    }
}

/// The data part of the pin's import lattice. A later edge can upgrade a
/// module's visibility without moving its first-discovery journal position.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct ImportFlags {
    all: bool,
    exported: bool,
    data: bool,
}

impl ImportFlags {
    fn child(self, edge: &OleanModuleImport, legacy: bool, track_exported: bool) -> Self {
        Self {
            all: legacy || self.all && edge.import_all,
            exported: if track_exported {
                self.exported && edge.is_exported
            } else {
                true
            },
            data: self.data && (edge.is_exported || self.all),
        }
    }

    fn join(self, other: Self) -> Self {
        Self {
            all: self.all || other.all,
            exported: self.exported || other.exported,
            data: self.data || other.data,
        }
    }
}

/// Exact pinned import rows, shared by logical replay and artifact emission.
/// The plan has at most one implicit graph dependency; HeaderSyntax.imports
/// represents it as two ordered Init rows, runtime first and meta second.
/// Explicit duplicates and their independent phase/visibility bits stay intact.
pub(super) fn source_imports(header: &SourceHeader) -> Vec<OleanModuleImport> {
    let implicit = header.imports.len() - header.import_specs.len();
    header.imports[..implicit]
        .iter()
        .flat_map(|module| {
            [false, true].map(|is_meta| OleanModuleImport {
                module: module.clone(),
                import_all: false,
                is_exported: true,
                is_meta,
            })
        })
        .chain(header.import_specs.iter().map(|import| OleanModuleImport {
            module: import.module.clone(),
            import_all: import.all_at.is_some(),
            is_exported: !header.module_system || import.public_at.is_some(),
            is_meta: import.meta_at.is_some(),
        }))
        .collect()
}

#[derive(Clone, Copy)]
enum Projection {
    Local,
    Exported,
    Runtime { exported_roots: bool },
}

/// Source-only checking uses the same flag joins and journal order as mixed
/// source/artifact checking; source bytes and private cache stamps own its data.
pub(super) fn source_order(
    index: usize,
    plan: &graph::Plan,
    modules: &[SourceModuleInput<'_>],
    meter: &mut Meter,
    public_root: bool,
) -> Result<Vec<Step>, SourceModuleCheckError> {
    order_in(
        None,
        index,
        plan,
        modules,
        meter,
        if public_root {
            Projection::Exported
        } else {
            Projection::Local
        },
    )
}

fn order_in(
    contexts: Option<&ImportContexts>,
    index: usize,
    plan: &graph::Plan,
    modules: &[SourceModuleInput<'_>],
    meter: &mut Meter,
    projection: Projection,
) -> Result<Vec<Step>, SourceModuleCheckError> {
    enum Visit {
        Enter(Name, ImportFlags),
        Finish(Name),
    }
    meter.work(modules.len())?;
    let local: BTreeMap<_, _> = modules
        .iter()
        .enumerate()
        .map(|(i, module)| (module.name, i))
        .collect();
    if let Some(contexts) = contexts {
        for module in modules {
            if contexts.modules.contains_key(module.name)
                || contexts.origin.imported_modules().contains(module.name)
            {
                return Err(SourceModuleCheckError::DuplicateModule(module.name.clone()));
            }
        }
    }
    let public_root = matches!(projection, Projection::Exported);
    let legacy =
        matches!(projection, Projection::Runtime { .. }) || !plan.headers[index].module_system;
    let root = ImportFlags {
        all: true,
        exported: true,
        data: true,
    };
    let mut imports = source_imports(&plan.headers[index]);
    if matches!(
        projection,
        Projection::Runtime {
            exported_roots: true
        }
    ) {
        imports.retain(|edge| edge.is_exported);
    }
    let track_exported = public_root;
    meter.work(imports.len())?;
    let mut pending: Vec<_> = imports
        .iter()
        .rev()
        .map(|edge| {
            Visit::Enter(
                edge.module.clone(),
                root.child(edge, legacy, track_exported),
            )
        })
        .collect();
    let mut flags = BTreeMap::<Name, ImportFlags>::new();
    let mut order = Vec::new();
    while let Some(visit) = pending.pop() {
        meter.work(1)?;
        let (name, incoming) = match visit {
            Visit::Enter(name, incoming) => (name, incoming),
            Visit::Finish(name) => {
                order.push(name);
                continue;
            }
        };
        if !incoming.data {
            continue;
        }
        let old = flags.get(&name).copied();
        let merged = old.unwrap_or_default().join(incoming);
        if old == Some(merged) {
            continue;
        }
        let imports = if let Some(&source) = local.get(&name) {
            source_imports(&plan.headers[source])
        } else if let Some(contexts) = contexts {
            if let Some(module) = contexts.modules.get(&name) {
                module.import_specs.clone()
            } else if contexts.origin.imported_modules().contains(&name) {
                continue;
            } else {
                return Err(SourceModuleCheckError::MissingModule {
                    importer: modules[index].name.clone(),
                    module: name,
                });
            }
        } else {
            // Plan::new already checked that this is a named import admitted
            // by the immutable base. Modern use requires a retained receipt.
            continue;
        };
        flags.insert(name.clone(), merged);
        if old.is_none() {
            pending.push(Visit::Finish(name));
        }
        meter.work(imports.len())?;
        for edge in imports.iter().rev() {
            let next = merged.child(edge, legacy, track_exported);
            if !next.data {
                continue;
            }
            if flags
                .get(&edge.module)
                .is_some_and(|known| known.join(next) == *known)
            {
                continue;
            }
            pending.push(Visit::Enter(edge.module.clone(), next));
        }
    }
    let mut selected = Vec::new();
    for name in order {
        let flags = flags[&name];
        if public_root && !flags.exported {
            continue;
        }
        let private = !public_root && flags.all;
        if let Some(&source) = local.get(&name) {
            if source != index {
                selected.push(Step::Source(source, private));
            }
        } else {
            selected.push(Step::External(name, private));
        }
    }
    Ok(selected)
}

/// A `module` file may import only `module` files directly (`importModulesCore`,
/// `src/Lean/Environment.lean:2480-2484`); what those files import is their own affair.
/// Dependencies are checked first, as separate builds of them would be.
pub(super) fn check_module_imports(
    contexts: Option<&ImportContexts>,
    plan: &graph::Plan,
    modules: &[SourceModuleInput<'_>],
) -> Result<(), SourceModuleCheckError> {
    let sources: BTreeMap<_, _> = modules
        .iter()
        .zip(&plan.headers)
        .map(|(module, header)| (module.name, header.module_system))
        .collect();
    for &index in &plan.order {
        let header = &plan.headers[index];
        if !header.module_system {
            continue;
        }
        for edge in source_imports(header) {
            let is_module = sources.get(&edge.module).copied().or_else(|| {
                contexts?
                    .modules
                    .get(&edge.module)
                    .map(|module| module.is_module)
            });
            if is_module == Some(false) {
                return Err(SourceModuleCheckError::NonModuleImport {
                    module: modules[index].name.clone(),
                    import: edge.module,
                    at: header.module_at.unwrap_or(fln_parse::BytePos(0)),
                });
            }
        }
    }
    Ok(())
}

/// One run over a validated graph. Indices identify immutable source exports
/// within this plan only. No prefix survives a session boundary or a new plan.
pub(super) struct ImportReplay<'a> {
    pub(super) base: &'a Engine,
    pub(super) contexts: Option<&'a ImportContexts>,
    pub(super) plan: &'a graph::Plan,
    pub(super) modules: &'a [SourceModuleInput<'a>],
    pub(super) options: &'a KVMap,
    pub(super) cancellation: Option<&'a dyn CancellationProbe>,
    exports: BTreeMap<usize, Arc<replay::Export>>,
    // Logical and implementation traversals alternate. Keep at most one
    // prefix for each visibility of the first dependency.
    prefixes: [Option<Box<SourcePrefix>>; 2],
}

struct SourcePrefix {
    base: Environment,
    external: Vec<(Name, bool)>,
    sources: Vec<(usize, bool)>,
    admission: EngineAdmissionLimits,
    declarations: usize,
    engine: Engine,
    from_record: bool,
}

impl<'a> ImportReplay<'a> {
    pub(super) fn new(
        base: &'a Engine,
        contexts: Option<&'a ImportContexts>,
        plan: &'a graph::Plan,
        modules: &'a [SourceModuleInput<'a>],
        options: &'a KVMap,
        cancellation: Option<&'a dyn CancellationProbe>,
    ) -> Self {
        Self {
            base,
            contexts,
            plan,
            modules,
            options,
            cancellation,
            exports: BTreeMap::new(),
            prefixes: [None, None],
        }
    }

    pub(super) fn insert(&mut self, index: usize, export: Arc<replay::Export>) {
        if self.exports.insert(index, export).is_some() {
            self.prefixes = [None, None];
        }
    }

    /// Only a completed record can seed the two visibility slots. Never
    /// evict an existing prefix for an unrelated import-free sibling.
    pub(super) fn insert_record(&mut self, index: usize, hit: &mut persisted::RecordHit) {
        self.insert(index, Arc::clone(&hit.export));
        for (view, slot) in self.prefixes.iter_mut().enumerate() {
            if slot.is_some() {
                continue;
            }
            let Some(seed) = hit.prefixes[view].take() else {
                continue;
            };
            let private = view != 0;
            *slot = Some(Box::new(SourcePrefix {
                base: seed.base,
                external: Vec::new(),
                sources: vec![(index, private)],
                admission: seed.admission,
                declarations: hit.export.for_import(private).declarations.len(),
                engine: seed.engine,
                from_record: true,
            }));
        }
    }

    pub(super) fn export(&self, index: usize) -> &replay::Export {
        &self.exports[&index]
    }

    /// The compiler phases module `index` imports each declaration for, as the fixed point of
    /// `importModulesCore` gives them (`src/Lean/Environment.lean:2475-2570`): `meta import`
    /// makes a module and everything it imports available to `meta` code, a plain import makes
    /// a module available to ordinary code, and `import all` does both. Also whether importers of
    /// this file see the module: only through `public import`s all the way down.
    fn import_phases(
        &self,
        index: usize,
        meter: &mut Meter,
    ) -> Result<Option<crate::runtime::ImportPhases>, SourceModuleCheckError> {
        #[derive(Clone, Copy, Default, PartialEq, Eq)]
        struct Reach {
            all: bool,
            data: bool,
            transitive: bool,
            runtime: bool,
            comptime: bool,
            exported: bool,
        }
        impl Reach {
            fn child(self, edge: &OleanModuleImport) -> Self {
                let all = self.all && edge.import_all;
                let data = self.data && (edge.is_exported || self.all);
                let transitive = self.transitive || (data && edge.is_meta);
                Self {
                    all,
                    data,
                    transitive,
                    runtime: all || !transitive,
                    comptime: all || transitive,
                    exported: self.exported && edge.is_exported,
                }
            }

            fn join(self, other: Self) -> Self {
                Self {
                    all: self.all || other.all,
                    data: self.data || other.data,
                    transitive: self.transitive || other.transitive,
                    runtime: self.runtime || other.runtime,
                    comptime: self.comptime || other.comptime,
                    exported: self.exported || other.exported,
                }
            }
        }
        let sources: BTreeMap<_, _> = self
            .modules
            .iter()
            .enumerate()
            .map(|(source, module)| (module.name, source))
            .collect();
        let root = Reach {
            all: true,
            data: true,
            exported: true,
            ..Reach::default()
        };
        // Depth first in import order. A module reached again passes on the flags of the new
        // edge, not the joined ones: joined flags would lose the ordinary route to everything
        // below a module that is also imported as `meta`, as `Init` always is.
        let mut pending: Vec<_> = source_imports(&self.plan.headers[index])
            .iter()
            .rev()
            .map(|edge| (edge.module.clone(), root.child(edge)))
            .collect();
        let mut reached = BTreeMap::<Name, Reach>::new();
        while let Some((name, incoming)) = pending.pop() {
            meter.work(1)?;
            if !incoming.data && !incoming.transitive && !incoming.all {
                continue;
            }
            let known = reached.get(&name).copied();
            let merged = known.unwrap_or_default().join(incoming);
            if known == Some(merged) {
                continue;
            }
            let imports = match (sources.get(&name), self.contexts) {
                (Some(&source), _) => source_imports(&self.plan.headers[source]),
                (None, Some(contexts)) => contexts
                    .modules
                    .get(&name)
                    .map(|module| module.import_specs.clone())
                    .unwrap_or_default(),
                (None, None) => Vec::new(),
            };
            pending.extend(
                imports
                    .iter()
                    .rev()
                    .map(|edge| (edge.module.clone(), incoming.child(edge))),
            );
            reached.insert(name, merged);
        }
        // A phase belongs to compiled code. The complete private declarations say which names
        // have it: to an importer, a definition that is not exposed looks like an axiom.
        let has_code = |declaration: &ConstantInfo| {
            matches!(
                declaration,
                ConstantInfo::Defn(_) | ConstantInfo::Opaque(_) | ConstantInfo::Ctor(_)
            )
        };
        // What the import record keeps in its image is read when somebody asks for a name.
        let image = self.contexts.and_then(|contexts| {
            let owners = contexts.image_replay.as_ref()?.owners.clone();
            Some((owners, contexts.complete.environment().clone()))
        });
        let mut phased = Vec::new();
        for (module, reach) in &reached {
            if !reach.data || (reach.runtime && reach.comptime && reach.exported) {
                continue;
            }
            let import = Arc::new(crate::runtime::ImportPhase {
                module: module.clone(),
                runtime: reach.runtime,
                comptime: reach.comptime,
                exported: reach.exported,
            });
            let mut names = Vec::new();
            let mut restrict = |name: &Name, code: bool| names.push((name.clone(), code));
            let export = sources
                .get(module)
                .and_then(|source| self.exports.get(source));
            let in_image = export.is_none() && image.is_some();
            if let Some(export) = export {
                for declaration in &export.for_import(true).declarations {
                    match declaration {
                        Declaration::Defn(value) => restrict(&value.base.name, true),
                        Declaration::Opaque(value) => restrict(&value.base.name, true),
                        Declaration::Mutual(values) => {
                            values
                                .iter()
                                .for_each(|value| restrict(&value.base.name, true));
                        }
                        Declaration::Inductive(block) => {
                            block
                                .ctors
                                .iter()
                                .for_each(|value| restrict(&value.base.name, true));
                            block
                                .types
                                .iter()
                                .for_each(|value| restrict(&value.base.name, false));
                        }
                        Declaration::Axiom(value) => restrict(&value.base.name, false),
                        Declaration::Thm(value) => restrict(&value.base.name, false),
                        Declaration::Quotient(_) => {}
                    }
                }
            } else if let Some(checked) = self
                .contexts
                .and_then(|contexts| contexts.modules.get(module))
            {
                for entry in &checked.entries {
                    let declaration = entry.declaration();
                    restrict(declaration.name(), has_code(declaration));
                }
            }
            if in_image || !names.is_empty() {
                phased.push((import, names, in_image));
            }
        }
        if phased.is_empty() {
            return Ok(None);
        }
        let comptime_only = phased.iter().any(|(import, ..)| !import.runtime);
        let names = move || {
            let mut all = crate::runtime::PhasedNames::default();
            for (import, names, in_image) in phased {
                for (name, has_code) in names {
                    all.add(name, has_code, &import);
                }
                let Some((owners, complete)) = image.as_ref().filter(|_| in_image) else {
                    continue;
                };
                for name in owners.get(&import.module).into_iter().flatten() {
                    // Its kind is enough. What it says stays undecoded.
                    if let Some(is_definition) = complete.is_defn_or_opaque(name) {
                        let has_code = is_definition || complete.is_ctor(name) == Some(true);
                        all.add(name.clone(), has_code, &import);
                    }
                }
            }
            all
        };
        Ok(Some(crate::runtime::ImportPhases::new(
            comptime_only,
            names,
        )))
    }

    /// Replay in graph postorder, after external projection and before any
    /// metadata. Every reader recomputes its visibility and journal order.
    /// Only the exact checked declaration prefix can be shared. The runtime
    /// view requests implementations even for ordinary public imports.
    pub(super) fn declarations(
        &mut self,
        mut engine: Engine,
        steps: &[Step],
        runtime: bool,
        meter: &mut Meter,
    ) -> Result<Outcome<(Engine, usize)>, SourceModuleCheckError> {
        let views: BTreeMap<_, _> = steps
            .iter()
            .filter_map(|step| match step {
                Step::Source(index, private) => Some((*index, runtime || *private)),
                Step::External(..) => None,
            })
            .collect();
        let sources: Vec<_> = self
            .plan
            .order
            .iter()
            .filter_map(|index| views.get(index).map(|private| (*index, *private)))
            .collect();
        let Some(&(_, private)) = sources.first() else {
            return Ok(Outcome::Complete((engine, 0)));
        };
        let slot = &mut self.prefixes[usize::from(private)];
        let base = engine.environment.clone();
        let admission = meter.limits.source.admission;
        let mut start = 0;
        let mut prior = 0;
        if let Some(saved) = slot.as_ref()
            && saved.admission == admission
            && saved.base.has_same_snapshot(&base)
            && (!saved.from_record
                || (engine.checker_environment.is_none() && saved.engine.options == *self.options))
            && sources.starts_with(&saved.sources)
            && external_steps(steps).eq(saved.external.iter().map(|(name, all)| (name, *all)))
        {
            for _ in 0..saved.declarations {
                if let Some(reason) = replay::declaration_checkpoint(meter, self.cancellation)? {
                    return Ok(Outcome::Inconclusive(reason));
                }
            }
            if saved.from_record {
                // Non-opaque declaration admission changes only these fields.
                // Keep the consumer's own import and runtime provenance.
                engine.environment = saved.engine.environment.clone();
                engine.checker_environment = saved.engine.checker_environment.clone();
                engine.options = saved.engine.options.clone();
            } else {
                engine = saved.engine.clone();
            }
            start = saved.sources.len();
            prior = saved.declarations;
            if start == sources.len() {
                return Ok(Outcome::Complete((engine, 0)));
            }
        }
        let mut replayed = 0;
        for &(index, private) in &sources[start..] {
            let export = self.exports[&index].for_import(private);
            engine = match export.replay_declarations(
                engine,
                self.modules[index].name,
                self.options,
                meter,
                self.cancellation,
            )? {
                Outcome::Complete(engine) => engine,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            replayed += export.declarations.len();
        }
        // A mixed local view is followed by a runtime walk with all source
        // implementations. Its public suffix would evict the private prefix
        // just reused here, yet could never match that walk. Keep the prefix
        // in its original slot. The runtime walk still checks the full key
        // and charges each declaration before reusing anything.
        let keep_private_prefix = !runtime
            && start > 0
            && sources[..start].iter().all(|&(_, private)| private)
            && sources[start..].iter().any(|&(_, private)| !private);
        if prior + replayed > 0 && !keep_private_prefix {
            *slot = Some(Box::new(SourcePrefix {
                base,
                external: external_steps(steps)
                    .map(|(name, private)| (name.clone(), private))
                    .collect(),
                sources,
                admission,
                declarations: prior + replayed,
                engine: engine.clone(),
                from_record: false,
            }));
        }
        Ok(Outcome::Complete((engine, replayed)))
    }

    /// Give `engine`, which has the declarations of all `steps`, their metadata in that order.
    /// Modules from outside replay their own unless `external` has it already.
    pub(super) fn metadata(
        &self,
        mut engine: Engine,
        steps: &[Step],
        external: Option<&ExternalPart>,
        meter: &mut Meter,
    ) -> Result<Outcome<Engine>, SourceModuleCheckError> {
        let damaged =
            |name: &Name| unavailable(name, "the kept metadata of its imports is damaged");
        let mut position = 0;
        if let Some(part) = external {
            position = steps
                .iter()
                .take_while(|step| matches!(step, Step::External(..)))
                .count();
            engine = part
                .begin(engine, position)
                .ok_or_else(|| damaged(self.modules[self.plan.entry].name))?;
        }
        for step in &steps[position..] {
            let replayed = match (step, external) {
                (Step::Source(dependency, private), _) => self
                    .export(*dependency)
                    .for_import(*private)
                    .replay_metadata(
                        engine,
                        self.modules[*dependency].name,
                        meter,
                        self.cancellation,
                    )?,
                (Step::External(name, _), Some(part)) => {
                    let added = part.add(engine, position);
                    position += 1;
                    Outcome::Complete(added.ok_or_else(|| damaged(name))?)
                }
                (Step::External(name, private), None) => self
                    .contexts
                    .expect("external import steps have retained contexts")
                    .replay_metadata(name, *private, engine, meter, self.cancellation)?,
            };
            engine = match replayed.non_answer_for() {
                Ok(stopped) => return Ok(stopped),
                Err(engine) => engine,
            };
        }
        Ok(Outcome::Complete(engine))
    }
}

/// Retain the checked implementation and metadata-validation contexts after
/// exact logical import replay. Both use the same selected source root, never
/// the unrelated union of roots present in an artifact receipt.
pub(super) fn finish_imports(
    mut logical: Engine,
    request: &mut ImportReplay<'_>,
    index: usize,
    exported_roots: bool,
    meter: &mut Meter,
) -> Result<Outcome<Engine>, SourceModuleCheckError> {
    if !request.plan.headers[index].module_system {
        return Ok(Outcome::Complete(logical));
    }
    if !exported_roots {
        logical.import_phases = request.import_phases(index, meter)?.map(Arc::new);
    }
    let steps = order_in(
        request.contexts,
        index,
        request.plan,
        request.modules,
        meter,
        Projection::Runtime { exported_roots },
    )?;
    if steps.is_empty() {
        return Ok(Outcome::Complete(logical));
    }
    let (options, cancellation) = (request.options, request.cancellation);
    let mut external = None;
    let (mut private, complete_external_replayed) = match request.contexts {
        Some(contexts) => match contexts.finished_world(&steps, options, meter, cancellation)? {
            Some(Outcome::Complete(engine)) => (engine, true),
            Some(Outcome::Inconclusive(reason)) => return Ok(Outcome::Inconclusive(reason)),
            Some(Outcome::InternalFault(fault)) => return Ok(Outcome::InternalFault(fault)),
            None => {
                let part = contexts.external_part(&steps, options, meter, cancellation)?;
                external = match part.non_answer_for() {
                    Ok(stopped) => return Ok(stopped),
                    Err(part) => part,
                };
                let projected = match &external {
                    Some(part) => Outcome::Complete(part.engine.clone()),
                    None => contexts.project(&steps, options, meter, cancellation)?,
                };
                match projected.non_answer_for() {
                    Ok(stopped) => return Ok(stopped),
                    Err(engine) => (engine, false),
                }
            }
        },
        None => (request.base.clone(), false),
    };
    if !complete_external_replayed {
        private = match request.declarations(private, &steps, true, meter)? {
            Outcome::Complete((engine, _)) => engine,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // Every step of this projection takes the private part of its module.
        let replayed = request.metadata(private, &steps, external.as_ref(), meter)?;
        private = match replayed.non_answer_for() {
            Ok(stopped) => return Ok(stopped),
            Err(engine) => engine,
        };
    }
    logical.environment = request
        .contexts
        .and_then(|contexts| {
            let worlds = contexts.worlds.as_ref()?;
            worlds.validated(&logical.environment, private.environment())
        })
        .unwrap_or_else(|| {
            logical
                .environment
                .with_imported_metadata_validation(private.environment())
        });
    let public_base = logical.environment.clone();
    Ok(Outcome::Complete(
        logical.with_checked_runtime_imports(public_base, &private),
    ))
}

/// Compare `KVMap` entries across standalone public decoding and private-chain
/// decoding. `OleanView::deref` represents heap `DataValue::OfSyntax` handles
/// as file-relative offsets when reading the standalone `.olean` part and as
/// absolute compacted addresses (`public_base_addr + offset`) when reading the
/// `.olean.private` part with the public part as a dependency.
fn kvmap_agrees_across_parts(
    exported: &KVMap,
    private: &KVMap,
    public_base_addr: u64,
    public_artifact_len: u64,
) -> bool {
    if exported == private {
        return true;
    }
    let exported_entries = exported.entries();
    let private_entries = private.entries();
    if exported_entries.len() != private_entries.len() {
        return false;
    }
    exported_entries
        .iter()
        .zip(private_entries)
        .all(|((ek, ev), (pk, pv))| {
            ek == pk
                && match (ev, pv) {
                    (
                        fln_core::options::DataValue::OfSyntax(fln_core::options::SyntaxHandle(eh)),
                        fln_core::options::DataValue::OfSyntax(fln_core::options::SyntaxHandle(ph)),
                    ) => {
                        eh == ph
                            || (eh.is_multiple_of(8)
                                && *eh < public_artifact_len
                                && eh.checked_add(public_base_addr) == Some(*ph))
                    }
                    _ => ev == pv,
                }
        })
}

fn expr_agrees_across_parts(
    exported: &fln_core::expr::Expr,
    private: &fln_core::expr::Expr,
    public_base_addr: u64,
    public_artifact_len: u64,
) -> bool {
    use fln_core::expr::ExprNode;

    if exported == private {
        return true;
    }
    let mut seen: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
    let mut stack = vec![(exported, private)];
    while let Some((a, b)) = stack.pop() {
        if a == b {
            continue;
        }
        if !seen.insert((a.allocation_identity(), b.allocation_identity())) {
            continue;
        }
        match (a.node(), b.node()) {
            (ExprNode::BVar { idx: x }, ExprNode::BVar { idx: y }) if x == y => {}
            (ExprNode::FVar { id: x }, ExprNode::FVar { id: y }) if x == y => {}
            (ExprNode::MVar { id: x }, ExprNode::MVar { id: y }) if x == y => {}
            (ExprNode::Sort { level: x }, ExprNode::Sort { level: y }) if x == y => {}
            (
                ExprNode::Const {
                    name: xn,
                    levels: xl,
                },
                ExprNode::Const {
                    name: yn,
                    levels: yl,
                },
            ) if xn == yn && xl == yl => {}
            (ExprNode::Lit { literal: x }, ExprNode::Lit { literal: y }) if x == y => {}
            (ExprNode::App { f: xf, a: xa }, ExprNode::App { f: yf, a: ya }) => {
                stack.push((xa, ya));
                stack.push((xf, yf));
            }
            (
                ExprNode::Lam {
                    binder_name: xn,
                    binder_type: xt,
                    body: xb,
                    binder_info: xi,
                },
                ExprNode::Lam {
                    binder_name: yn,
                    binder_type: yt,
                    body: yb,
                    binder_info: yi,
                },
            )
            | (
                ExprNode::ForallE {
                    binder_name: xn,
                    binder_type: xt,
                    body: xb,
                    binder_info: xi,
                },
                ExprNode::ForallE {
                    binder_name: yn,
                    binder_type: yt,
                    body: yb,
                    binder_info: yi,
                },
            ) if xn == yn && xi == yi => {
                stack.push((xb, yb));
                stack.push((xt, yt));
            }
            (
                ExprNode::LetE {
                    decl_name: xn,
                    type_: xt,
                    value: xv,
                    body: xb,
                    non_dep: xnd,
                },
                ExprNode::LetE {
                    decl_name: yn,
                    type_: yt,
                    value: yv,
                    body: yb,
                    non_dep: ynd,
                },
            ) if xn == yn && xnd == ynd => {
                stack.push((xb, yb));
                stack.push((xv, yv));
                stack.push((xt, yt));
            }
            (ExprNode::MData { data: xd, expr: xe }, ExprNode::MData { data: yd, expr: ye })
                if kvmap_agrees_across_parts(xd, yd, public_base_addr, public_artifact_len) =>
            {
                stack.push((xe, ye));
            }
            (
                ExprNode::Proj {
                    struct_name: xn,
                    idx: xi,
                    expr: xe,
                },
                ExprNode::Proj {
                    struct_name: yn,
                    idx: yi,
                    expr: ye,
                },
            ) if xn == yn && xi == yi => {
                stack.push((xe, ye));
            }
            _ => return false,
        }
    }
    true
}

fn constant_val_agrees_across_parts(
    exported: &fln_env::constants::ConstantVal,
    private: &fln_env::constants::ConstantVal,
    public_base_addr: u64,
    public_artifact_len: u64,
) -> bool {
    exported.name == private.name
        && exported.level_params == private.level_params
        && expr_agrees_across_parts(
            &exported.type_,
            &private.type_,
            public_base_addr,
            public_artifact_len,
        )
}

fn exported_header_agrees_with_base(
    exported: &ConstantInfo,
    private: &ConstantInfo,
    public_base_addr: u64,
    public_artifact_len: u64,
) -> bool {
    if exported == private {
        return true;
    }
    match (exported, private) {
        (ConstantInfo::Axiom(header), _) => {
            if !constant_val_agrees_across_parts(
                &header.base,
                private.constant_val(),
                public_base_addr,
                public_artifact_len,
            ) {
                return false;
            }
            // Lean v4.36.0 `Lean.AddDecl.addDeclCore` (`AddDecl.lean:131`)
            // exports hidden definitions as axioms with `isUnsafe := defn.safety != .safe`,
            // marking both `unsafe` and `partial` definitions unsafe in the exported header.
            let unsafe_body = match private {
                ConstantInfo::Axiom(value) => value.is_unsafe,
                ConstantInfo::Defn(value) => value.safety != DefinitionSafety::Safe,
                ConstantInfo::Thm(_) => false,
                ConstantInfo::Opaque(value) => value.is_unsafe,
                _ => return false,
            };
            header.is_unsafe == unsafe_body
        }
        (ConstantInfo::Defn(e), ConstantInfo::Defn(p)) => {
            constant_val_agrees_across_parts(
                &e.base,
                &p.base,
                public_base_addr,
                public_artifact_len,
            ) && expr_agrees_across_parts(&e.value, &p.value, public_base_addr, public_artifact_len)
                && e.hints == p.hints
                && e.safety == p.safety
                && e.all == p.all
        }
        (ConstantInfo::Thm(e), ConstantInfo::Thm(p)) => {
            constant_val_agrees_across_parts(
                &e.base,
                &p.base,
                public_base_addr,
                public_artifact_len,
            ) && expr_agrees_across_parts(&e.value, &p.value, public_base_addr, public_artifact_len)
                && e.all == p.all
        }
        (ConstantInfo::Opaque(e), ConstantInfo::Opaque(p)) => {
            constant_val_agrees_across_parts(
                &e.base,
                &p.base,
                public_base_addr,
                public_artifact_len,
            ) && expr_agrees_across_parts(&e.value, &p.value, public_base_addr, public_artifact_len)
                && e.is_unsafe == p.is_unsafe
                && e.all == p.all
        }
        (ConstantInfo::Quot(e), ConstantInfo::Quot(p)) => {
            constant_val_agrees_across_parts(
                &e.base,
                &p.base,
                public_base_addr,
                public_artifact_len,
            ) && e.kind == p.kind
        }
        (ConstantInfo::Induct(e), ConstantInfo::Induct(p)) => {
            constant_val_agrees_across_parts(
                &e.base,
                &p.base,
                public_base_addr,
                public_artifact_len,
            ) && e.num_params == p.num_params
                && e.num_indices == p.num_indices
                && e.all == p.all
                && e.ctors == p.ctors
                && e.num_nested == p.num_nested
                && e.is_rec == p.is_rec
                && e.is_unsafe == p.is_unsafe
                && e.is_reflexive == p.is_reflexive
        }
        (ConstantInfo::Ctor(e), ConstantInfo::Ctor(p)) => {
            constant_val_agrees_across_parts(
                &e.base,
                &p.base,
                public_base_addr,
                public_artifact_len,
            ) && e.induct == p.induct
                && e.cidx == p.cidx
                && e.num_params == p.num_params
                && e.num_fields == p.num_fields
                && e.is_unsafe == p.is_unsafe
        }
        (ConstantInfo::Rec(e), ConstantInfo::Rec(p)) => {
            constant_val_agrees_across_parts(
                &e.base,
                &p.base,
                public_base_addr,
                public_artifact_len,
            ) && e.all == p.all
                && e.num_params == p.num_params
                && e.num_indices == p.num_indices
                && e.num_motives == p.num_motives
                && e.num_minors == p.num_minors
                && e.rules.len() == p.rules.len()
                && e.rules.iter().zip(&p.rules).all(|(er, pr)| {
                    er.ctor == pr.ctor
                        && er.nfields == pr.nfields
                        && expr_agrees_across_parts(
                            &er.rhs,
                            &pr.rhs,
                            public_base_addr,
                            public_artifact_len,
                        )
                })
                && e.k == p.k
                && e.is_unsafe == p.is_unsafe
        }
        _ => false,
    }
}

/// Whether the kernel refused a declaration, and not a missing constant, a limit or a fault.
fn rejected_by_kernel(error: &OleanCheckError) -> bool {
    use fln_admission::EngineAdmissionError as Refusal;
    let OleanCheckError::Admission(refusal) = error else {
        return false;
    };
    let refusal = match refusal {
        Refusal::BatchDeclaration { error, .. } => error.as_ref(),
        refusal => refusal,
    };
    matches!(refusal, Refusal::KernelRejected { .. })
}

fn unavailable(module: &Name, reason: &'static str) -> SourceModuleCheckError {
    SourceModuleCheckError::ImportContext {
        module: module.clone(),
        reason,
    }
}

impl ImportContexts {
    /// Declaration ownership from retained checked entries, never from the
    /// caller-editable diagnostic report or a namespace-prefix heuristic.
    pub(super) fn declaration_owners(&self) -> impl Iterator<Item = (&Name, &Name)> {
        let retained = self.declaration_order.iter().flat_map(|module| {
            self.modules
                .get(module)
                .into_iter()
                .flat_map(move |checked| {
                    checked
                        .entries
                        .iter()
                        .map(move |entry| (entry.declaration().name(), module))
                })
        });
        // Sealed modules have no retained entries. Preserve the council's
        // first-owner order, which can differ from journal replay order.
        retained.chain(
            self.image_replay
                .iter()
                .flat_map(|image| image.owners.declaration_owners()),
        )
    }

    pub(super) fn omitted_entries(&self, name: &Name) -> Result<Vec<usize>, String> {
        self.modules
            .get(name)
            .map(|module| {
                module
                    .omitted_entries
                    .iter()
                    .map(|(index, _)| *index)
                    .collect()
            })
            .ok_or_else(|| "missing checked owner module".to_owned())
    }

    pub(super) fn has_inherited_imports(&self) -> bool {
        !self.origin.imported_modules().is_empty() || self.origin.has_checked_runtime_imports()
    }

    /// Public checking reports are observations, not editable provenance.
    /// Parser preparation must still match the private declarations and import
    /// graph captured at admission, before consulting any report fields.
    pub(super) fn retains_checked_module(&self, checked: &CheckedOleanModule) -> bool {
        self.modules.get(&checked.name).is_some_and(|module| {
            module.omitted_entries.is_empty()
                && module.is_module == checked.decoded.module.is_module
                && module.companion_parts_loaded == checked.decoded.companion_parts_loaded
                && module.import_specs == checked.decoded.module.imports
                && module.entries.len() == checked.decoded.constants.len()
                && module
                    .entries
                    .iter()
                    .zip(&checked.decoded.constants)
                    .all(|(entry, constant)| entry.declaration() == constant)
        })
    }

    pub(super) fn capture(
        origin: &Engine,
        complete: &Engine,
        checked: &CheckedOleanSet,
        order: &[usize],
        mut journals: BTreeMap<Name, (Environment, Environment)>,
    ) -> Self {
        let modules = checked
            .modules
            .iter()
            .map(|module| {
                let mut entries = Vec::new();
                let mut omitted_entries = Vec::new();
                for (index, constant) in module.decoded.constants.iter().enumerate() {
                    match checked.engine.environment.entry(constant.name()) {
                        Some(entry) if entry.declaration() == constant => entries.push(entry),
                        // A subsuming repeat can have a different proof. Never take
                        // an unrelated module's proof just because its name agrees.
                        _ => omitted_entries.push((index, constant.name().clone())),
                    }
                }
                let (before, after) = journals
                    .remove(&module.name)
                    .expect("each replayed module has one metadata snapshot");
                (
                    module.name.clone(),
                    ExternalModule {
                        imports: module
                            .decoded
                            .module
                            .imports
                            .iter()
                            .map(|i| i.module.clone())
                            .collect(),
                        import_specs: module.decoded.module.imports.clone(),
                        is_module: module.decoded.module.is_module,
                        companion_parts_loaded: module.decoded.companion_parts_loaded,
                        entries,
                        omitted_entries,
                        before,
                        after,
                        public: None,
                    },
                )
            })
            .collect();
        Self {
            identity: Arc::new(()),
            session_seed: None,
            origin: origin.clone(),
            declarations: checked.engine.clone(),
            complete: complete.clone(),
            modules,
            declaration_order: checked
                .modules
                .iter()
                .map(|module| module.name.clone())
                .collect(),
            complete_order: order
                .iter()
                .map(|&index| checked.modules[index].name.clone())
                .collect(),
            image_replay: None,
            measured_replay: OnceLock::new(),
            check_limits: None,
            worlds: None,
        }
    }

    /// Export the compact complete-closure module metadata for embedding into
    /// Section 8 (`FLNMETA1`) of a sealed `fln.baseimg/1` base image.
    pub(super) fn export_base_image_modules(&self) -> (Vec<Name>, Vec<BaseImageModuleMeta>) {
        let metas = self
            .complete_order
            .iter()
            .filter_map(|name| {
                let m = self.modules.get(name)?;
                Some(BaseImageModuleMeta {
                    name: name.clone(),
                    is_module: m.is_module,
                    companion_parts_loaded: m.companion_parts_loaded,
                    import_specs: m.import_specs.clone(),
                })
            })
            .collect();
        (self.complete_order.clone(), metas)
    }

    /// The metadata of the complete closure module by module.
    pub(super) fn complete_replay(
        &self,
        admission: EngineAdmissionLimits,
    ) -> Result<&ImageReplay, String> {
        let known = self.image_replay.as_ref();
        if let Some(replay) = known.or_else(|| self.measured_replay.get()) {
            return Ok(replay);
        }
        let measured = self.measure_image_replay(admission)?;
        Ok(self.measured_replay.get_or_init(|| measured))
    }

    /// A complete image omits the intermediate snapshots used for a mixed
    /// source graph. Run the ordinary replay once before discarding them.
    /// Only a byte-identical prefix can replace those journals on a hit.
    fn measure_image_replay(
        &self,
        admission: EngineAdmissionLimits,
    ) -> Result<ImageReplay, String> {
        struct Count(std::cell::Cell<usize>);
        impl CancellationProbe for Count {
            fn is_cancelled(&self) -> bool {
                self.0.set(self.0.get() + 1);
                false
            }
        }
        let mut engine = self.declarations.clone();
        if engine.environment.extensions().next().is_some()
            || !engine.executable_opaques.is_empty()
            || !engine.runtime_initializers.is_empty()
        {
            return Err("image declaration layer already contains metadata".into());
        }
        let mut costs = Vec::with_capacity(self.complete_order.len());
        let mut marking = Marking::default();
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(admission));
        for name in &self.complete_order {
            let module = self
                .modules
                .get(name)
                .ok_or("missing checked image module")?;
            let mut meter = Meter::for_imports(limits);
            let count = Count(std::cell::Cell::new(0));
            engine = self
                .replay_metadata(name, true, engine, &mut meter, Some(&count))
                .map_err(|error| error.to_string())?
                .into_complete()
                .map_err(|_| "incomplete image metadata replay")?;
            marking.module_done(&engine.environment);
            let declaration_polls = module.entries.len();
            let extension_polls = count
                .0
                .get()
                .checked_sub(declaration_polls)
                .ok_or("incomplete image declaration replay")?;
            costs.push(ImageReplayCost {
                work: meter.work,
                bytes: meter.bytes,
                extension_polls,
                declaration_polls,
            });
        }
        if engine.executable_opaques != self.complete.executable_opaques
            || engine.runtime_initializers != self.complete.runtime_initializers
        {
            return Err("replay differs from the complete import metadata".into());
        }
        Ok(ImageReplay {
            costs,
            marks: marking.finish(),
            owners: Default::default(),
            extensions: engine
                .environment
                .extensions()
                .map(|(_, state)| state.clone())
                .collect(),
        })
    }

    /// Source declarations are already checked against the declaration-only
    /// layer. Install the proven metadata over them, leaving the source suffix
    /// for the ordinary loop. This meter observes imports, not local budgets.
    pub(super) fn replay_image_prefix(
        &self,
        steps: &[Step],
        engine: &mut Engine,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<usize>, SourceModuleCheckError> {
        let Some(replay) = &self.image_replay else {
            return Ok(Outcome::Complete(0));
        };
        let count = self.complete_order.len();
        if count == 0 {
            return Ok(Outcome::Complete(0));
        }
        let invalid = || {
            unavailable(
                &self.complete_order[0],
                "a sealed image requires the complete private import prefix",
            )
        };
        if steps.len() < count
            || !steps
                .iter()
                .zip(&self.complete_order)
                .all(|(step, name)| matches!(step, Step::External(actual, true) if actual == name))
            || steps[count..]
                .iter()
                .any(|s| !matches!(s, Step::Source(..)))
        {
            return Err(invalid());
        }
        for cost in &replay.costs {
            if let Some(probe) = cancellation {
                for (polls, phase) in [
                    (1, "source-modules/before-import"),
                    (cost.extension_polls, "source-modules/replay-extension"),
                    (
                        cost.declaration_polls,
                        "source-modules/replay-executable-metadata",
                    ),
                ] {
                    if (0..polls).any(|_| probe.is_cancelled()) {
                        return Ok(Outcome::Inconclusive(Inconclusive::cancelled(phase)));
                    }
                }
            }
            meter.work(cost.work)?;
            meter.bytes(cost.bytes)?;
        }
        engine.environment = engine
            .environment
            .with_extensions_bulk(replay.extensions.iter().cloned())
            .map_err(|_| invalid())?;
        Arc::make_mut(&mut engine.executable_opaques)
            .extend(self.complete.executable_opaques.iter().cloned());
        Arc::make_mut(&mut engine.runtime_initializers)
            .extend(self.complete.runtime_initializers.iter().cloned());
        Ok(Outcome::Complete(count))
    }

    /// Reconstruct an `ImportContexts` directly from a cryptographically sealed
    /// `fln.baseimg/1` snapshot. `project_complete` serves ordinary single-file
    /// imports in O(1) directly from `complete`.
    pub(super) fn from_base_image_complete(
        origin: &Engine,
        declarations: &Engine,
        complete: &Engine,
        complete_order: Vec<Name>,
        module_metas: Vec<BaseImageModuleMeta>,
        image_replay: ImageReplay,
    ) -> Self {
        let mut modules = BTreeMap::new();
        for meta in module_metas {
            let imports = meta
                .import_specs
                .iter()
                .map(|spec| spec.module.clone())
                .collect();
            modules.insert(
                meta.name,
                ExternalModule {
                    imports,
                    import_specs: meta.import_specs,
                    is_module: meta.is_module,
                    companion_parts_loaded: meta.companion_parts_loaded,
                    entries: Vec::new(),
                    omitted_entries: Vec::new(),
                    before: Environment::new(),
                    after: Environment::new(),
                    public: None,
                },
            );
        }
        Self {
            identity: Arc::new(()),
            session_seed: None,
            origin: origin.clone(),
            declarations: declarations.clone(),
            complete: complete.clone(),
            modules,
            declaration_order: complete_order.clone(),
            complete_order,
            image_replay: Some(image_replay),
            measured_replay: OnceLock::new(),
            check_limits: None,
            worlds: None,
        }
    }

    /// Pair actual primary-part declarations and journals with the complete
    /// artifact receipt. A public header is never synthesized from a body.
    pub(super) fn retain_public(
        &mut self,
        mut exported: BTreeMap<Name, imported::ExportedPart>,
        public: Option<(Self, BTreeSet<Name>)>,
        checked: &CheckedOleanSet,
        limits: OleanCheckLimits,
    ) -> Result<(), imported::SourceOleanImportError> {
        if exported.is_empty() && public.is_none() {
            return Ok(());
        }
        self.identity = Arc::new(());
        let (mut public, same_syntax) =
            public.ok_or(imported::SourceOleanImportError::Internal(
                "exported artifacts have no matching metadata capture",
            ))?;
        let checked_modules: BTreeMap<_, _> = checked
            .modules
            .iter()
            .map(|module| (&module.name, &module.decoded))
            .collect();
        for (name, module) in &mut self.modules {
            let imported::ExportedPart {
                decoded,
                artifact_len: public_artifact_len,
            } = exported
                .remove(name)
                .ok_or(imported::SourceOleanImportError::Internal(
                    "missing exported artifact",
                ))?;
            let journals =
                public
                    .modules
                    .remove(name)
                    .ok_or(imported::SourceOleanImportError::Internal(
                        "missing exported metadata snapshot",
                    ))?;
            if decoded.module.imports != module.import_specs
                || decoded.module.is_module != module.is_module
                || journals.import_specs != module.import_specs
                || journals.is_module != module.is_module
            {
                return Err(imported::SourceOleanImportError::Internal(
                    "exported and private module headers disagree",
                ));
            }
            // A repeated theorem can have another checked proof representative
            // in the aggregate environment. Compare the exact private artifact
            // that the council checked, not an unrelated representative entry.
            let private =
                checked_modules
                    .get(name)
                    .ok_or(imported::SourceOleanImportError::Internal(
                        "exported snapshot has no completed private artifact check",
                    ))?;
            let implementations: BTreeMap<_, _> = private
                .constants
                .iter()
                .map(|constant| (constant.name(), constant))
                .collect();
            let public_base_addr = decoded.header.base_addr;
            for constant in &decoded.constants {
                let private = implementations.get(constant.name());
                if !private.is_some_and(|private| {
                    exported_header_agrees_with_base(
                        constant,
                        private,
                        public_base_addr,
                        public_artifact_len,
                    )
                }) {
                    return Err(imported::SourceOleanImportError::Metadata {
                        module: name.clone(),
                        declaration: constant.name().clone(),
                        reason: "exported declaration does not match its checked private implementation",
                    });
                }
            }
            module.public = Some(PublicModule {
                decoded,
                artifact_len: public_artifact_len,
                before: journals.before,
                after: journals.after,
                same_syntax: same_syntax.contains(name),
            });
        }
        if !exported.is_empty() || !public.modules.is_empty() {
            return Err(imported::SourceOleanImportError::Internal(
                "exported snapshots escaped the checked module set",
            ));
        }
        self.check_limits = Some(limits);
        Ok(())
    }

    /// Two captures, field by field: each retained engine and, per module, its
    /// imports, exact checked entries, availability and metadata snapshots.
    #[cfg(test)]
    pub(super) fn assert_identical(&self, other: &Self, what: &str) {
        crate::assert_engines_identical(&self.origin, &other.origin, &format!("{what}: origin"));
        crate::assert_engines_identical(
            &self.declarations,
            &other.declarations,
            &format!("{what}: declarations"),
        );
        crate::assert_engines_identical(
            &self.complete,
            &other.complete,
            &format!("{what}: complete"),
        );
        assert_eq!(
            self.modules.keys().collect::<Vec<_>>(),
            other.modules.keys().collect::<Vec<_>>(),
            "{what}: modules"
        );
        assert_eq!(
            self.declaration_order, other.declaration_order,
            "{what}: declaration order"
        );
        assert_eq!(
            self.check_limits.is_some(),
            other.check_limits.is_some(),
            "{what}: checked view limits"
        );
        for ((name, left), right) in self.modules.iter().zip(other.modules.values()) {
            let module = name.to_display_string();
            assert_eq!(left.imports, right.imports, "{what}: {module}: imports");
            assert_eq!(
                left.import_specs, right.import_specs,
                "{what}: {module}: import specifications"
            );
            assert_eq!(
                left.is_module, right.is_module,
                "{what}: {module}: module system"
            );
            assert_eq!(
                left.companion_parts_loaded, right.companion_parts_loaded,
                "{what}: {module}: companions"
            );
            assert!(left.entries == right.entries, "{what}: {module}: entries");
            assert_eq!(
                left.omitted_entries, right.omitted_entries,
                "{what}: {module}: availability"
            );
            assert!(left.before == right.before, "{what}: {module}: before");
            assert!(left.after == right.after, "{what}: {module}: after");
            match (&left.public, &right.public) {
                (Some(left), Some(right)) => {
                    assert_eq!(
                        left.same_syntax, right.same_syntax,
                        "{what}: {module}: syntax projection"
                    );
                    assert_eq!(
                        left.decoded, right.decoded,
                        "{what}: {module}: exported declarations"
                    );
                    assert!(
                        left.before == right.before,
                        "{what}: {module}: exported before"
                    );
                    assert!(
                        left.after == right.after,
                        "{what}: {module}: exported after"
                    );
                }
                (None, None) => {}
                _ => panic!("{what}: {module}: different exported snapshot availability"),
            }
        }
    }

    pub(super) fn order(
        &self,
        index: usize,
        plan: &graph::Plan,
        modules: &[SourceModuleInput<'_>],
        meter: &mut Meter,
    ) -> Result<Vec<Step>, SourceModuleCheckError> {
        order_in(Some(self), index, plan, modules, meter, Projection::Local)
    }

    pub(super) fn public_order(
        &self,
        index: usize,
        plan: &graph::Plan,
        modules: &[SourceModuleInput<'_>],
        meter: &mut Meter,
    ) -> Result<Vec<Step>, SourceModuleCheckError> {
        order_in(
            Some(self),
            index,
            plan,
            modules,
            meter,
            Projection::Exported,
        )
    }

    /// The optional macro/parser product currently binds one journal per
    /// module. Reuse it for an exported view only when that exact journal is
    /// unchanged; a distinct private grammar needs its own checked product.
    pub(super) fn require_syntax_views(
        &self,
        steps: &[Step],
    ) -> Result<(), SourceModuleCheckError> {
        for step in steps {
            let Step::External(name, false) = step else {
                continue;
            };
            let module = &self.modules[name];
            if module.is_module
                && !module
                    .public
                    .as_ref()
                    .is_some_and(|public| public.same_syntax)
            {
                return Err(unavailable(
                    name,
                    "distinct exported and private macro/parser journals require separate checked syntax products",
                ));
            }
        }
        Ok(())
    }

    /// A `_private` equation theorem of `name` may unfold a private auxiliary of a module it
    /// imports. The pin's `Init.Data.Array.Basic` exports
    /// `_private.Init.Data.Array.Basic.0.List.toArrayAux.eq_def`, whose proof cites
    /// `_private.Init.Data.List.ToArrayImpl.0.List.toArrayAux.match_1`, which exists only in
    /// `Init.Data.List.ToArrayImpl`'s private part. That auxiliary already passed admission in
    /// its own module's complete world, so the caller resolves it there under the same rules as
    /// `name`'s own private entries. Only modules `name` transitively imports are consulted; the
    /// prefix table is built on the first such reference and each module's entries on demand.
    fn foreign_private_cache<'s, 'c>(
        &'s self,
        name: &Name,
        cache: &'c mut Option<ForeignPrivate<'s>>,
    ) -> &'c mut ForeignPrivate<'s> {
        cache.get_or_insert_with(|| {
            let mut closure = BTreeSet::new();
            let mut pending: Vec<&Name> = self
                .modules
                .get(name)
                .map(|module| module.imports.iter().collect())
                .unwrap_or_default();
            while let Some(import) = pending.pop() {
                let Some((import, imported)) = self.modules.get_key_value(import) else {
                    continue;
                };
                if import != name && closure.insert(import) {
                    pending.extend(imported.imports.iter());
                }
            }
            let prefixes = closure
                .iter()
                .map(|&import| {
                    let prefix = Name::from_components(["_private"]).append_core(import);
                    (Name::num(prefix, 0), import)
                })
                .collect();
            ForeignPrivate {
                closure,
                prefixes,
                entries: BTreeMap::new(),
                imported_entries: None,
            }
        })
    }

    /// Resolve a checked declaration belonging to a module `name` transitively
    /// imports (including private imports not present in the caller's public
    /// world, such as `Init.Omega` cited by `_private.Init.Data.Nat.Lemmas.0.Nat.anyLTTR.eq_1`).
    fn foreign_imported_entry<'s>(
        &'s self,
        name: &Name,
        cache: &mut Option<ForeignPrivate<'s>>,
        dependency: &Name,
    ) -> Option<&'s ConstantInfo> {
        let cache = self.foreign_private_cache(name, cache);
        let imported = cache.imported_entries.get_or_insert_with(|| {
            let mut map = BTreeMap::new();
            for &owner in &cache.closure {
                for entry in &self.modules[owner].entries {
                    map.entry(entry.declaration().name())
                        .or_insert_with(|| entry.declaration());
                }
            }
            map
        });
        imported.get(dependency).copied()
    }

    /// Whether `candidate` carries the `_private.<imported>.0` namespace of a
    /// module `name` transitively imports (for example, a congruence equation
    /// theorem realized in `name` for a private matcher defined in an import).
    fn is_foreign_private_name<'s>(
        &'s self,
        name: &Name,
        cache: &mut Option<ForeignPrivate<'s>>,
        candidate: &Name,
    ) -> bool {
        let cache = self.foreign_private_cache(name, cache);
        let mut current = candidate.parent();
        while !current.is_anonymous() {
            if cache.prefixes.contains_key(&current) {
                return true;
            }
            current = current.parent();
        }
        false
    }

    fn foreign_private_entry<'s>(
        &'s self,
        name: &Name,
        cache: &mut Option<ForeignPrivate<'s>>,
        dependency: &Name,
    ) -> Option<&'s ConstantInfo> {
        let cache = self.foreign_private_cache(name, cache);
        let mut current = dependency.parent();
        while !current.is_anonymous() {
            if let Some(&owner) = cache.prefixes.get(&current) {
                return cache
                    .entries
                    .entry(owner)
                    .or_insert_with(|| {
                        self.modules[owner]
                            .entries
                            .iter()
                            .map(|entry| (entry.declaration().name(), entry.declaration()))
                            .collect()
                    })
                    .get(dependency)
                    .copied();
            }
            current = current.parent();
        }
        None
    }

    /// The pin can export an unsafe implementation body while keeping its
    /// compiler-generated dependencies in the private companion. It can also
    /// export a theorem whose proof needed to unfold a definition that the
    /// primary artifact presents only as a header, a `_private` definition or
    /// inductive whose body or constructor cites checked private helpers, or a
    /// public structure with private fields (such as `IO.Promise`) whose
    /// private constructor, recursor, and unexposed `recOn`/`casesOn` headers
    /// cite checked private non-axiom declarations of the same module.
    ///
    /// Those exact entries already passed admission with their complete
    /// dependency closure. Project their checked entries (and council-checked
    /// `Axiom` headers for unexposed safe `Defn`s) without publishing the
    /// hidden definitions or helpers. Their types must still be closed in the
    /// selected public world unless the entry is `_private`, an inductive with
    /// private constructors, or an unexposed safe-definition header whose
    /// private references stay within this module's checked non-axiom entries.
    /// Theorem proof references must also stay visible, preserving dependency
    /// tracing.
    ///
    /// The caller subsequently checks the primary artifact. Its ordinary
    /// already-present path verifies the independent primary reading; real
    /// exported headers and safe definition bodies retain ordinary admission,
    /// except a `_private` body citing a declaration the public world lacks.
    ///
    /// The answer names the bodies that equal their checked entries but for the
    /// handles of syntax objects ([`PublicModule::states`]), such as those of
    /// `Lean.Elab.Syntax`. The caller leaves them out: they are the only ones
    /// that this function compares in both readings itself.
    fn project_checked_implementations(
        &self,
        name: &Name,
        module: &ExternalModule,
        engine: &mut Engine,
        options: &KVMap,
        limits: OleanCheckLimits,
        meter: &mut Meter,
    ) -> Result<Outcome<BTreeSet<Name>>, SourceModuleCheckError> {
        let Some(public) = module.public.as_ref() else {
            return Err(unavailable(
                name,
                "the retained import has no checked exported-file provenance",
            ));
        };
        fn has_prefix(prefix: &Name, candidate: &Name) -> bool {
            let mut current = candidate.parent();
            while !current.is_anonymous() {
                if &current == prefix {
                    return true;
                }
                current = current.parent();
            }
            false
        }
        fn is_unary_fun_induction_helper(owner: &Name, candidate: &Name) -> bool {
            let matches_leaf = matches!(
                (owner.leaf_view(), candidate.leaf_view()),
                (
                    fln_core::name::LeafView::Str(owner_leaf @ ("induct" | "induct_unfolding")),
                    fln_core::name::LeafView::Str(candidate_leaf),
                ) if owner_leaf == candidate_leaf
            );
            if !matches_leaf {
                return false;
            }
            let owner_parent = owner.parent();
            !owner_parent.is_anonymous() && candidate.parent() == Name::str(owner_parent, "_unary")
        }
        fn is_realized_eq_theorem_name(candidate: &Name) -> bool {
            if candidate.parent().is_anonymous() {
                return false;
            }
            matches!(
                candidate.leaf_view(),
                fln_core::name::LeafView::Str(leaf)
                    if leaf == "eq_def"
                        || leaf == "eq_unfold"
                        || leaf.strip_prefix("eq_").is_some_and(|rest| {
                            !rest.is_empty() && rest.bytes().all(|byte| byte.is_ascii_digit())
                        })
            )
        }
        let private_root = Name::from_components(["_private"]);
        let private_prefix = Name::num(private_root.append_core(name), 0);
        let module_entries: BTreeMap<&Name, &ConstantInfo> = module
            .entries
            .iter()
            .map(|entry| (entry.declaration().name(), entry.declaration()))
            .collect();
        let names: BTreeSet<_> = public
            .decoded
            .constants
            .iter()
            .map(ConstantInfo::name)
            .collect();
        let by_name: BTreeMap<&Name, &ConstantInfo> = public
            .decoded
            .constants
            .iter()
            .map(|constant| (constant.name(), constant))
            .collect();
        let mut foreign = None;
        let mut presentations = 0;
        let collect = |expression: &fln_core::expr::Expr,
                       references: &mut BTreeSet<Name>,
                       presentations: &mut usize| {
            crate::collect_constant_references(
                expression,
                references,
                presentations,
                limits.max_dependency_presentations,
            )
            .map_err(|error| match error {
                fln_admission::ConstantReferenceCollectionError::PresentationLimit {
                    limit,
                    ..
                } => SourceModuleCheckError::Limit {
                    resource: "exported implementation dependencies",
                    limit,
                },
                fln_admission::ConstantReferenceCollectionError::AllocationFailure { .. } => {
                    unavailable(
                        name,
                        "exported implementation dependency allocation refused",
                    )
                }
            })
        };

        // 1. Project exported `_private` inductive families (e.g. private
        //    structures emitted into the primary `.olean`) and public
        //    structures with `_private` constructors (e.g. `IO.Promise`) as
        //    whole inductive families when any member's type cites a checked
        //    private non-axiom entry of this module.
        let mut projected_induct_families: BTreeSet<Vec<Name>> = BTreeSet::new();
        for constant in &public.decoded.constants {
            let ConstantInfo::Induct(induct) = constant else {
                continue;
            };
            if !projected_induct_families.insert(induct.all.clone()) {
                continue;
            }
            let mut family: Vec<&ConstantInfo> = Vec::new();
            let mut all_private_induct = true;
            let mut has_private_ctor = false;
            let mut complete_family = true;
            for induct_name in &induct.all {
                let Some(member @ ConstantInfo::Induct(ind_val)) =
                    by_name.get(induct_name).copied()
                else {
                    complete_family = false;
                    break;
                };
                let induct_is_private = has_prefix(&private_prefix, induct_name)
                    || (has_prefix(&private_root, induct_name)
                        && self.is_foreign_private_name(name, &mut foreign, induct_name));
                all_private_induct &= induct_is_private;
                family.push(member);
                for ctor_name in &ind_val.ctors {
                    let Some(ctor) = by_name.get(ctor_name).copied() else {
                        complete_family = false;
                        break;
                    };
                    if has_prefix(&private_prefix, ctor_name)
                        || (has_prefix(&private_root, ctor_name)
                            && self.is_foreign_private_name(name, &mut foreign, ctor_name))
                    {
                        has_private_ctor = true;
                    }
                    family.push(ctor);
                }
                if !complete_family {
                    break;
                }
            }
            if !complete_family || (!all_private_induct && !has_private_ctor) {
                continue;
            }
            for candidate in &public.decoded.constants {
                if let ConstantInfo::Rec(rec) = candidate
                    && rec.all == induct.all
                {
                    family.push(candidate);
                }
            }
            let before = presentations;
            let mut family_refs = BTreeSet::new();
            for member in &family {
                collect(
                    &member.constant_val().type_,
                    &mut family_refs,
                    &mut presentations,
                )?;
            }
            let mut worklist = Vec::new();
            for dependency in family_refs {
                if !names.contains(&dependency) && !engine.environment().contains(&dependency) {
                    worklist.push(dependency);
                }
            }
            if worklist.is_empty() {
                meter.work(presentations - before)?;
                continue;
            }
            let mut exact_entries = Vec::with_capacity(family.len());
            for member in &family {
                let entry = self
                    .declarations
                    .environment()
                    .entry(member.name())
                    .filter(|entry| entry.declaration() == *member)
                    .ok_or_else(|| {
                        unavailable(name, "exported implementation has no exact checked entry")
                    })?;
                exact_entries.push(entry);
            }
            let mut missing = BTreeSet::new();
            let mut visited = BTreeSet::new();
            while let Some(dependency) = worklist.pop() {
                if !visited.insert(dependency.clone()) {
                    continue;
                }
                let Some(info) = module_entries.get(&dependency).copied().or_else(|| {
                    if all_private_induct {
                        self.foreign_private_entry(name, &mut foreign, &dependency)
                            .or_else(|| {
                                self.foreign_imported_entry(name, &mut foreign, &dependency)
                            })
                    } else {
                        None
                    }
                }) else {
                    missing.insert(dependency);
                    continue;
                };
                let mut inner = BTreeSet::new();
                match info {
                    ConstantInfo::Axiom(_) => {
                        missing.insert(dependency);
                        continue;
                    }
                    ConstantInfo::Thm(_) if !all_private_induct => {
                        missing.insert(dependency);
                        continue;
                    }
                    ConstantInfo::Thm(thm) => {
                        collect(&thm.base.type_, &mut inner, &mut presentations)?;
                        collect(&thm.value, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Defn(defn) => {
                        collect(&defn.base.type_, &mut inner, &mut presentations)?;
                        collect(&defn.value, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Opaque(opaque) => {
                        collect(&opaque.base.type_, &mut inner, &mut presentations)?;
                        collect(&opaque.value, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Induct(ind) => {
                        collect(&ind.base.type_, &mut inner, &mut presentations)?;
                        inner.extend(ind.ctors.iter().cloned());
                    }
                    ConstantInfo::Ctor(ctor) => {
                        collect(&ctor.base.type_, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Rec(rec) => {
                        collect(&rec.base.type_, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Quot(quot) => {
                        collect(&quot.base.type_, &mut inner, &mut presentations)?;
                    }
                }
                for next in inner {
                    if !names.contains(&next) && !engine.environment().contains(&next) {
                        worklist.push(next);
                    }
                }
            }
            meter.work(presentations - before)?;
            if !missing.is_empty() {
                return Err(SourceModuleCheckError::ImportDeclarations {
                    module: name.clone(),
                    error: Box::new(OleanCheckError::MissingConstants {
                        declaration: induct.base.name.clone(),
                        names: missing.into_iter().collect(),
                    }),
                });
            }
            for entry in exact_entries {
                engine.environment =
                    crate::merge_frontier_entry(engine.environment.clone(), &entry).map_err(
                        |error| SourceModuleCheckError::ImportDeclarations {
                            module: name.clone(),
                            error: Box::new(error),
                        },
                    )?;
            }
            engine.checker_environment = None;
        }

        // 2. Project exported unsafe/private definitions, theorems, and
        //    unexposed safe-definition `Axiom` headers whose types cite checked
        //    same-module private non-axiom entries (e.g. `IO.Promise.recOn`).
        let mut settled = BTreeSet::new();
        for constant in &public.decoded.constants {
            let is_private_decl = has_prefix(&private_prefix, constant.name())
                || (has_prefix(&private_root, constant.name())
                    && self.is_foreign_private_name(name, &mut foreign, constant.name()));
            if let ConstantInfo::Axiom(axiom) = constant {
                if axiom.is_unsafe {
                    continue;
                }
                let Some(ConstantInfo::Defn(defn)) = module_entries.get(&axiom.base.name).copied()
                else {
                    continue;
                };
                if defn.safety != DefinitionSafety::Safe
                    || defn.base.level_params != axiom.base.level_params
                    || defn.base.type_ != axiom.base.type_
                {
                    continue;
                }
                let before = presentations;
                let mut type_references = BTreeSet::new();
                collect(&axiom.base.type_, &mut type_references, &mut presentations)?;
                let mut worklist = Vec::new();
                for dependency in type_references {
                    if !names.contains(&dependency) && !engine.environment().contains(&dependency) {
                        worklist.push(dependency);
                    }
                }
                if worklist.is_empty() {
                    meter.work(presentations - before)?;
                    continue;
                }
                let mut missing = BTreeSet::new();
                let mut visited = BTreeSet::new();
                while let Some(dependency) = worklist.pop() {
                    if !visited.insert(dependency.clone()) {
                        continue;
                    }
                    let Some(info) = module_entries.get(&dependency).copied() else {
                        missing.insert(dependency);
                        continue;
                    };
                    let mut inner = BTreeSet::new();
                    match info {
                        ConstantInfo::Axiom(_) => {
                            missing.insert(dependency);
                            continue;
                        }
                        ConstantInfo::Thm(_) if !is_private_decl => {
                            missing.insert(dependency);
                            continue;
                        }
                        ConstantInfo::Thm(thm) => {
                            collect(&thm.base.type_, &mut inner, &mut presentations)?;
                            collect(&thm.value, &mut inner, &mut presentations)?;
                        }
                        ConstantInfo::Defn(inner_defn) => {
                            collect(&inner_defn.base.type_, &mut inner, &mut presentations)?;
                            collect(&inner_defn.value, &mut inner, &mut presentations)?;
                        }
                        ConstantInfo::Opaque(opaque) => {
                            collect(&opaque.base.type_, &mut inner, &mut presentations)?;
                            collect(&opaque.value, &mut inner, &mut presentations)?;
                        }
                        ConstantInfo::Induct(ind) => {
                            collect(&ind.base.type_, &mut inner, &mut presentations)?;
                            inner.extend(ind.ctors.iter().cloned());
                        }
                        ConstantInfo::Ctor(ctor) => {
                            collect(&ctor.base.type_, &mut inner, &mut presentations)?;
                        }
                        ConstantInfo::Rec(rec) => {
                            collect(&rec.base.type_, &mut inner, &mut presentations)?;
                        }
                        ConstantInfo::Quot(quot) => {
                            collect(&quot.base.type_, &mut inner, &mut presentations)?;
                        }
                    }
                    for next in inner {
                        if !names.contains(&next) && !engine.environment().contains(&next) {
                            worklist.push(next);
                        }
                    }
                }
                meter.work(presentations - before)?;
                if !missing.is_empty() {
                    return Err(SourceModuleCheckError::ImportDeclarations {
                        module: name.clone(),
                        error: Box::new(OleanCheckError::MissingConstants {
                            declaration: axiom.base.name.clone(),
                            names: missing.into_iter().collect(),
                        }),
                    });
                }
                // Check the unmodified `Axiom` header through the full council
                // in this module's checked private context so it remains opaque
                // in the public environment without exposing private helpers.
                let mut check_env = engine.environment.clone();
                for entry in &module.entries {
                    let entry_name = entry.declaration().name();
                    if entry_name == &axiom.base.name || check_env.contains(entry_name) {
                        continue;
                    }
                    check_env = crate::merge_frontier_entry(check_env, entry).map_err(|error| {
                        SourceModuleCheckError::ImportDeclarations {
                            module: name.clone(),
                            error: Box::new(error),
                        }
                    })?;
                }
                let mut probe = engine.clone();
                probe.environment = check_env;
                probe.checker_environment = None;
                let admitted = match probe.admit_declaration_unrooted(
                    crate::Declaration::Axiom(axiom.clone()),
                    options,
                    limits.admission,
                    fln_admission::ReadingCheck::Unread,
                ) {
                    Ok(Outcome::Complete(admitted)) => admitted,
                    Ok(Outcome::Inconclusive(reason)) => return Ok(Outcome::Inconclusive(reason)),
                    Ok(Outcome::InternalFault(fault)) => return Ok(Outcome::InternalFault(fault)),
                    Err(error) => {
                        match fln_admission::frontier_error_verdict(OleanCheckError::Admission(
                            error,
                        )) {
                            fln_admission::OleanModuleVerdict::Inconclusive(reason) => {
                                return Ok(Outcome::Inconclusive(reason));
                            }
                            fln_admission::OleanModuleVerdict::InternalFault(fault) => {
                                return Ok(Outcome::InternalFault(fault));
                            }
                            fln_admission::OleanModuleVerdict::Failed(error) => {
                                return Err(SourceModuleCheckError::ImportDeclarations {
                                    module: name.clone(),
                                    error: Box::new(error),
                                });
                            }
                            _ => {
                                return Err(unavailable(
                                    name,
                                    "exported axiom header check returned no verdict",
                                ));
                            }
                        }
                    }
                };
                let entry = admitted
                    .engine
                    .environment
                    .entry(&axiom.base.name)
                    .ok_or_else(|| {
                        unavailable(name, "checked exported axiom header was not admitted")
                    })?;
                engine.environment =
                    crate::merge_frontier_entry(engine.environment.clone(), &entry).map_err(
                        |error| SourceModuleCheckError::ImportDeclarations {
                            module: name.clone(),
                            error: Box::new(error),
                        },
                    )?;
                engine.checker_environment = None;
                continue;
            }
            let (type_, proof) = match constant {
                ConstantInfo::Defn(definition) if definition.safety != DefinitionSafety::Safe => {
                    (&definition.base.type_, None)
                }
                ConstantInfo::Defn(definition) if is_private_decl => {
                    (&definition.base.type_, Some(&definition.value))
                }
                ConstantInfo::Thm(theorem) => (&theorem.base.type_, Some(&theorem.value)),
                _ => continue,
            };
            // Lean realizes equation theorems (`eq_1`, `eq_def`, ...) in each module that
            // needs them, so two modules of one closure can export the same theorem with
            // different proofs. Import keeps one copy of such a repeat (`subsumesInfo`,
            // vendored `Lean/Environment.lean`: same statement, levels and `all`), and the
            // checked closure keeps the first, so a later module's copy has no exact checked
            // entry. Its earlier module may lie outside this public selection. Either way the
            // exported-part check of the caller decides it: a copy already in the selected
            // world subsumes it, and otherwise ordinary admission checks this module's proof.
            if let ConstantInfo::Thm(_) = constant
                && let Some(checked @ ConstantInfo::Thm(_)) =
                    self.declarations.environment().find(constant.name())
                && checked != constant
            {
                let lookup = |name: &Name| self.declarations.environment().find(name);
                if fln_admission::olean_imports::subsumes_info(&lookup, constant, checked)
                    && fln_admission::olean_imports::subsumes_info(&lookup, checked, constant)
                {
                    continue;
                }
            }
            // A `_private` safe definition keeps ordinary admission unless it cites a
            // declaration the selected public world lacks.
            let private_safe_body = matches!(constant, ConstantInfo::Defn(definition)
                if definition.safety == DefinitionSafety::Safe);
            let exact_entry = || {
                self.declarations
                    .environment()
                    .entry(constant.name())
                    .filter(|entry| {
                        entry.declaration() == constant
                            || public.states(constant, entry.declaration(), limits)
                    })
                    .ok_or_else(|| {
                        unavailable(name, "exported implementation has no exact checked entry")
                    })
            };
            let entry = if private_safe_body {
                None
            } else {
                Some(exact_entry()?)
            };
            let before = presentations;
            let mut type_references = BTreeSet::new();
            collect(type_, &mut type_references, &mut presentations)?;
            let mut proof_references = BTreeSet::new();
            if let Some(proof) = proof {
                collect(proof, &mut proof_references, &mut presentations)?;
            }
            let mut missing = BTreeSet::new();
            let mut worklist = Vec::new();
            for dependency in type_references {
                if names.contains(&dependency) || engine.environment().contains(&dependency) {
                    continue;
                }
                if is_private_decl {
                    worklist.push(dependency);
                } else {
                    missing.insert(dependency);
                }
            }
            for dependency in proof_references {
                if names.contains(&dependency) || engine.environment().contains(&dependency) {
                    continue;
                }
                worklist.push(dependency);
            }
            if private_safe_body && worklist.is_empty() {
                meter.work(presentations - before)?;
                continue;
            }
            let entry = match entry {
                Some(entry) => entry,
                None => exact_entry()?,
            };
            let is_realized_eq_thm = matches!(constant, ConstantInfo::Thm(_))
                && is_realized_eq_theorem_name(constant.name());
            let mut visited = BTreeSet::new();
            while let Some(dependency) = worklist.pop() {
                if !visited.insert(dependency.clone()) {
                    continue;
                }
                let Some(info) = module_entries
                    .get(&dependency)
                    .copied()
                    .or_else(|| self.foreign_private_entry(name, &mut foreign, &dependency))
                    .or_else(|| {
                        if is_private_decl || is_realized_eq_thm {
                            self.foreign_imported_entry(name, &mut foreign, &dependency)
                        } else {
                            None
                        }
                    })
                else {
                    missing.insert(dependency);
                    continue;
                };
                // A public theorem's proof may unfold checked private definitions of
                // this module, never private axioms or hidden theorems; a `_private`
                // theorem or definition emitted into the primary `.olean`
                // (`Nat.repeatTR.loop.eq_*`, a matcher's `splitter`) or a realized
                // public equation theorem (`Array.foldlM.loop.eq_1` citing checked
                // private-import `Array.foldlM.loop.eq_def`) may also cite checked
                // non-axiom theorems from its module closure, never axioms.
                let mut inner = BTreeSet::new();
                match info {
                    ConstantInfo::Axiom(_) => {
                        missing.insert(dependency);
                        continue;
                    }
                    ConstantInfo::Thm(thm)
                        if !is_private_decl
                            && !is_realized_eq_thm
                            && !(module_entries.contains_key(&dependency)
                                && is_unary_fun_induction_helper(constant.name(), &dependency)
                                && {
                                    let unary = dependency.parent();
                                    module_entries.contains_key(&unary)
                                        || names.contains(&unary)
                                        || engine.environment().contains(&unary)
                                }) =>
                    {
                        let _ = thm;
                        missing.insert(dependency);
                        continue;
                    }
                    ConstantInfo::Thm(thm) => {
                        collect(&thm.base.type_, &mut inner, &mut presentations)?;
                        collect(&thm.value, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Defn(defn) => {
                        collect(&defn.base.type_, &mut inner, &mut presentations)?;
                        collect(&defn.value, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Opaque(opaque) => {
                        collect(&opaque.base.type_, &mut inner, &mut presentations)?;
                        collect(&opaque.value, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Induct(induct) => {
                        collect(&induct.base.type_, &mut inner, &mut presentations)?;
                        inner.extend(induct.ctors.iter().cloned());
                    }
                    ConstantInfo::Ctor(ctor) => {
                        collect(&ctor.base.type_, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Rec(rec) => {
                        collect(&rec.base.type_, &mut inner, &mut presentations)?;
                    }
                    ConstantInfo::Quot(quot) => {
                        collect(&quot.base.type_, &mut inner, &mut presentations)?;
                    }
                }
                for next in inner {
                    if !names.contains(&next) && !engine.environment().contains(&next) {
                        worklist.push(next);
                    }
                }
            }
            meter.work(presentations - before)?;
            if !missing.is_empty() {
                return Err(SourceModuleCheckError::ImportDeclarations {
                    module: name.clone(),
                    error: Box::new(OleanCheckError::MissingConstants {
                        declaration: constant.name().clone(),
                        names: missing.into_iter().collect(),
                    }),
                });
            }
            engine.environment = crate::merge_frontier_entry(engine.environment.clone(), &entry)
                .map_err(|error| SourceModuleCheckError::ImportDeclarations {
                    module: name.clone(),
                    error: Box::new(error),
                })?;
            engine.checker_environment = None;
            if entry.declaration() != constant {
                settled.insert(constant.name().clone());
            }
        }
        Ok(Outcome::Complete(settled))
    }

    /// Take from the complete module what its exported part does not show by itself.
    ///
    /// The pin's kernel checks a declaration in the complete module, where every definition has
    /// its body; the exported part gives some of them only as headers. So an exported
    /// declaration can need a body that the exported world lacks: the body of
    /// `Std.CloseableChannel.Flavors.ctorElim` has its type only where `Flavors.casesOn` unfolds,
    /// and the statement of `Std.DHashMap.Internal.Raw₀.get_eq_getₘ` is one only where
    /// `Raw₀.contains` does. After such a refusal, `engine` gets the entries of the exported safe
    /// definitions, which the council has checked there, and of the exported theorem headers,
    /// each of which the council checks now against everything but the theorem itself. All other
    /// headers and every inductive family are left to ordinary admission, and so is a declaration
    /// that differs from the complete one. `None` if the complete module does not answer.
    #[allow(clippy::too_many_arguments)]
    fn take_complete_checks(
        &self,
        name: &Name,
        module: &ExternalModule,
        exported: &[ConstantInfo],
        engine: &Engine,
        options: &KVMap,
        limits: OleanCheckLimits,
        meter: &mut Meter,
    ) -> Result<Outcome<Option<Engine>>, SourceModuleCheckError> {
        fn merge(
            environment: Environment,
            entries: &[EnvironmentEntry],
            meter: &mut Meter,
        ) -> Result<Option<Environment>, SourceModuleCheckError> {
            meter.work(entries.len())?;
            Ok(entries.iter().try_fold(environment, |environment, entry| {
                crate::merge_frontier_entry(environment, entry).ok()
            }))
        }
        let checked = self.declarations.environment();
        let mut taken = Vec::new();
        let mut headers = Vec::new();
        let mut theorems = Vec::new();
        for constant in exported {
            if engine.environment().contains(constant.name()) {
                continue;
            }
            let Some(entry) = checked.entry(constant.name()) else {
                continue;
            };
            match (constant, entry.declaration()) {
                (ConstantInfo::Defn(definition), complete)
                    if definition.safety == DefinitionSafety::Safe && constant == complete =>
                {
                    taken.push(entry);
                }
                (ConstantInfo::Axiom(header), ConstantInfo::Thm(theorem))
                    if !header.is_unsafe && header.base == theorem.base =>
                {
                    headers.push(header);
                    theorems.push(entry);
                }
                _ => {}
            }
        }

        // The complete module and all it imports, without the theorems in question.
        let stated: BTreeSet<&Name> = headers.iter().map(|header| &header.base.name).collect();
        let mut foreign = None;
        let closure = &self.foreign_private_cache(name, &mut foreign).closure;
        let mut world = self.origin.environment().clone();
        for module in closure
            .iter()
            .filter_map(|import| self.modules.get(*import))
            .chain([module])
        {
            let mut entries = module.entries.clone();
            for (_, repeated) in &module.omitted_entries {
                entries.extend(checked.entry(repeated));
            }
            entries.retain(|entry| !stated.contains(entry.declaration().name()));
            let Some(environment) = merge(world, &entries, meter)? else {
                return Ok(Outcome::Complete(None));
            };
            world = environment;
        }

        // Every header is checked where all the other theorems are: a range of them carries the
        // world with the theorems outside it, and each half of a range adds the other half.
        let mut pending = vec![(0..headers.len(), world)];
        while let Some((range, world)) = pending.pop() {
            if range.len() > 1 {
                let middle = range.start + range.len() / 2;
                for (half, rest) in [
                    (middle..range.end, range.start..middle),
                    (range.start..middle, middle..range.end),
                ] {
                    let Some(world) = merge(world.clone(), &theorems[rest], meter)? else {
                        return Ok(Outcome::Complete(None));
                    };
                    pending.push((half, world));
                }
                continue;
            }
            let Some(header) = headers.get(range.start) else {
                continue;
            };
            let mut complete = engine.clone();
            complete.environment = world;
            complete.checker_environment = None;
            // The caller compares the header with the independent reading of the exported part.
            let entry = match complete.admit_declaration_unrooted(
                crate::Declaration::Axiom((*header).clone()),
                options,
                limits.admission,
                fln_admission::ReadingCheck::Unread,
            ) {
                Ok(Outcome::Complete(admitted)) => {
                    admitted.engine.environment.entry(&header.base.name)
                }
                Ok(Outcome::Inconclusive(reason)) => return Ok(Outcome::Inconclusive(reason)),
                Ok(Outcome::InternalFault(fault)) => return Ok(Outcome::InternalFault(fault)),
                Err(_) => None,
            };
            let Some(entry) = entry else {
                return Ok(Outcome::Complete(None));
            };
            taken.push(entry);
        }
        let mut result = engine.clone();
        let Some(environment) = merge(result.environment, &taken, meter)? else {
            return Ok(Outcome::Complete(None));
        };
        result.environment = environment;
        result.checker_environment = None;
        Ok(Outcome::Complete(Some(result)))
    }

    /// Whether this import comes from a sealed image. It has the complete world and those that were
    /// sealed with it, and nothing of a single module that another could be made of.
    pub(super) fn is_sealed(&self) -> bool {
        self.image_replay.is_some()
    }

    /// Whether these are all modules of the closure in the order of their metadata, each with
    /// its private part if it has one.
    fn is_complete(&self, steps: &[Step]) -> bool {
        steps.len() == self.complete_order.len()
            && steps
                .iter()
                .zip(&self.complete_order)
                .all(|(step, expected)| {
                    matches!(
                        step,
                        Step::External(name, private)
                            if name == expected && (*private || !self.modules[name].is_module)
                    )
                })
    }

    /// The worlds that the run of `program` will ask for beside the complete one, in the order
    /// of its files. `None` if the run would not get that far, or if they are too many to keep.
    pub(super) fn worlds_for(&self, program: &SourceProgram<'_>) -> Option<Vec<WorldSteps>> {
        let mut meter = Meter {
            work: 0,
            bytes: 0,
            limits: program.limits,
        };
        let modules = program.modules;
        let (entry, others) = program.targets.split_first()?;
        let plan = graph::Plan::for_targets(
            modules,
            entry,
            others,
            self.complete.imported_modules(),
            &mut meter,
            program.implicit_init,
        )
        .ok()?;
        let projections = [
            Projection::Local,
            Projection::Exported,
            Projection::Runtime {
                exported_roots: false,
            },
            Projection::Runtime {
                exported_roots: true,
            },
        ];
        let mut worlds = Vec::new();
        let mut imports = Meter::for_imports(program.limits);
        for (index, header) in plan.headers.iter().enumerate() {
            // A file outside the module system has one view of its imports.
            let views = if header.module_system {
                &projections[..]
            } else {
                &projections[..1]
            };
            for &projection in views {
                let mut steps =
                    order_in(Some(self), index, &plan, modules, &mut imports, projection).ok()?;
                steps.retain(|step| matches!(step, Step::External(..)));
                if steps.is_empty() || self.is_complete(&steps) {
                    continue;
                }
                let steps = world_steps(&steps)?;
                if worlds.contains(&steps) {
                    continue;
                }
                if worlds.len() == MAX_WORLDS {
                    return None;
                }
                worlds.push(steps);
            }
        }
        Some(worlds)
    }

    /// The world of `steps`, all of them modules from outside: one that is ready, or else one
    /// that is made now and kept. Either way it costs what making it is charged. `None` if a
    /// source file takes part in it or this run keeps no worlds.
    fn world(
        &self,
        steps: &[Step],
        options: &KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Option<Outcome<World>>, SourceModuleCheckError> {
        let Some(worlds) = self.worlds.as_ref().filter(|_| options.is_empty()) else {
            return Ok(None);
        };
        let Some(modules) = world_steps(steps).filter(|modules| !modules.is_empty()) else {
            return Ok(None);
        };
        let admission = meter.limits.source.admission;
        if let Some(world) = worlds.find(&modules, admission) {
            meter.work(world.work)?;
            meter.bytes(world.bytes)?;
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Some(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-modules/project-import",
                ))));
            }
            return Ok(Some(Outcome::Complete(world)));
        }
        let before = (meter.work, meter.bytes);
        let projected = self.project(steps, options, meter, cancellation)?;
        let mut engine = match projected.non_answer_for() {
            Ok(stopped) => return Ok(Some(stopped)),
            Err(engine) => engine,
        };
        let mut marking = Marking::default();
        for (name, private) in &modules {
            let replayed = self.replay_metadata(name, *private, engine, meter, cancellation)?;
            engine = match replayed.non_answer_for() {
                Ok(stopped) => return Ok(Some(stopped)),
                Err(engine) => engine,
            };
            marking.module_done(&engine.environment);
        }
        let charged = (meter.work - before.0, meter.bytes - before.1);
        let world = worlds.keep(modules, admission, charged, engine, marking.finish());
        Ok(Some(Outcome::Complete(world)))
    }

    /// The engine of the [world](Self::world) of `steps`.
    pub(super) fn ready_world(
        &self,
        steps: &[Step],
        options: &KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Option<Outcome<Engine>>, SourceModuleCheckError> {
        let world = self.world(steps, options, meter, cancellation)?;
        Ok(world.map(|world| world.map_complete(|world| world.engine)))
    }

    /// What the modules from outside contribute to the world of `steps`, in which source files
    /// take part. Costs what they are charged there. `None` if this run keeps no worlds.
    pub(super) fn external_part(
        &self,
        steps: &[Step],
        options: &KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<Option<ExternalPart>>, SourceModuleCheckError> {
        let external: Vec<_> = steps
            .iter()
            .filter(|step| matches!(step, Step::External(..)))
            .cloned()
            .collect();
        if self.worlds.is_none()
            || !options.is_empty()
            || external.is_empty()
            || external.len() == steps.len()
        {
            return Ok(Outcome::Complete(None));
        }
        let named = |state: &ExtensionState| (state.descriptor.name.clone(), state.clone());
        if self.is_complete(&external) {
            let Ok(replay) = self.complete_replay(meter.limits.source.admission) else {
                return Ok(Outcome::Complete(None));
            };
            meter.work(steps.len())?;
            for cost in &replay.costs {
                meter.work(cost.work)?;
                meter.bytes(cost.bytes)?;
            }
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-modules/project-import",
                )));
            }
            return Ok(Outcome::Complete(Some(ExternalPart {
                engine: self.declarations.clone(),
                journals: replay.extensions.iter().map(named).collect(),
                marks: Arc::clone(&replay.marks),
                executable_opaques: Arc::clone(&self.complete.executable_opaques),
                runtime_initializers: Arc::clone(&self.complete.runtime_initializers),
            })));
        }
        meter.work(steps.len() - external.len())?;
        let Some(world) = self.world(&external, options, meter, cancellation)? else {
            return Ok(Outcome::Complete(None));
        };
        let World { engine, marks, .. } = match world.non_answer_for() {
            Ok(stopped) => return Ok(stopped),
            Err(world) => world,
        };
        let declarations = engine.imported_environment.clone().ok_or_else(|| {
            let entry = external_steps(&external).next().expect("not empty").0;
            unavailable(entry, "a kept world has no declarations of its own")
        })?;
        Ok(Outcome::Complete(Some(ExternalPart {
            journals: engine
                .environment
                .extensions()
                .map(|(_, state)| named(state))
                .collect(),
            marks,
            executable_opaques: Arc::clone(&engine.executable_opaques),
            runtime_initializers: Arc::clone(&engine.runtime_initializers),
            engine: Engine {
                environment: declarations,
                executable_opaques: Arc::clone(&self.origin.executable_opaques),
                runtime_initializers: Arc::clone(&self.origin.runtime_initializers),
                ..engine
            },
        })))
    }

    /// The complete world or another one of modules from outside, if `steps` make up either.
    pub(super) fn finished_world(
        &self,
        steps: &[Step],
        options: &KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Option<Outcome<Engine>>, SourceModuleCheckError> {
        match self.project_complete(steps, meter, cancellation)? {
            Some(complete) => Ok(Some(complete)),
            None => self.ready_world(steps, options, meter, cancellation),
        }
    }

    /// Reuse the already-admitted complete world when a module's external
    /// import steps match the exact full closure and metadata replay order
    /// (with private/complete view for every `module`-system import). This
    /// avoids re-diffing and re-replaying millions of already-admitted
    /// metadata rows while preserving exact module-work and cancellation bounds.
    pub(super) fn project_complete(
        &self,
        steps: &[Step],
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Option<Outcome<Engine>>, SourceModuleCheckError> {
        if !self.is_complete(steps) {
            return Ok(None);
        }
        meter.work(steps.len())?;
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Some(Outcome::Inconclusive(Inconclusive::cancelled(
                "source-modules/project-import",
            ))));
        }
        Ok(Some(Outcome::Complete(self.complete.clone())))
    }

    /// The declaration pass reads only external steps. Source dependencies
    /// still replay independently, in their own plan's order and visibility.
    pub(super) fn project_for_session<'a>(
        &'a self,
        steps: &'a [Step],
        options: &'a KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
        previous: &mut Option<Arc<DeclarationProjection>>,
    ) -> Result<Outcome<(Engine, Option<LocalDeclarations<'a>>)>, SourceModuleCheckError> {
        if let Some(projection) = previous.as_ref()
            && let Some(hit) = projection.replay(self, steps, options, meter, cancellation)?
        {
            return Ok(hit.map_complete(|engine| {
                let local = LocalDeclarations {
                    steps,
                    projection: Arc::clone(projection),
                };
                (engine, Some(local))
            }));
        }
        let checked = self.project_local(steps, options, meter, cancellation)?;
        if let Outcome::Complete((_, Some(local))) = &checked {
            *previous = Some(Arc::clone(&local.projection));
        }
        Ok(checked)
    }

    /// Keep the pre-replay snapshot for the exported world of this module.
    /// Lake supplies a cancellation probe. Record where it was sampled so
    /// the exported pass can poll the caller again at the same work offsets.
    /// Consecutive entry polls occupy a single range per imported module.
    pub(super) fn project_local<'a>(
        &'a self,
        steps: &'a [Step],
        options: &'a KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<(Engine, Option<LocalDeclarations<'a>>)>, SourceModuleCheckError> {
        let (work, bytes) = (meter.work, meter.bytes);
        let retain = steps
            .iter()
            .any(|step| matches!(step, Step::External(_, false)));
        let mut polls =
            (retain && cancellation.is_some()).then(Vec::<std::ops::RangeInclusive<usize>>::new);
        let result = self.project_polling(steps, options, meter, |at| {
            if let Some(ranges) = &mut polls {
                let offset = at - work - steps.len();
                if let Some(last) = ranges.last_mut()
                    && last.end().checked_add(1) == Some(offset)
                {
                    *last = *last.start()..=offset;
                } else if ranges.try_reserve(1).is_ok() {
                    ranges.push(offset..=offset);
                } else {
                    // The optimization is optional. Fall back to a fresh
                    // projection if we cannot retain every checkpoint.
                    polls = None;
                }
            }
            cancellation.is_some_and(CancellationProbe::is_cancelled)
        })?;
        Ok(result.map_complete(|engine| {
            let local = retain.then(|| LocalDeclarations {
                steps,
                projection: Arc::new(DeclarationProjection {
                    receipt: Arc::clone(&self.identity),
                    external: external_steps(steps)
                        .map(|(name, private)| (name.clone(), private))
                        .collect(),
                    options: options.clone(),
                    admission: meter.limits.source.admission,
                    work: meter.work - work - steps.len(),
                    bytes: meter.bytes - bytes,
                    polls,
                    engine: engine.clone(),
                }),
            });
            (engine, local)
        }))
    }

    /// The independently derived exported steps must match in full, including
    /// every visibility upgrade. Never reuse the local world's final engine.
    pub(super) fn project_public(
        &self,
        steps: &[Step],
        options: &KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
        local: Option<LocalDeclarations<'_>>,
    ) -> Result<Outcome<Engine>, SourceModuleCheckError> {
        if let Some(local) = local
            && local.steps == steps
            && let Some(hit) = local
                .projection
                .replay(self, steps, options, meter, cancellation)?
        {
            return Ok(hit);
        }
        self.project(steps, options, meter, cancellation)
    }

    pub(super) fn project(
        &self,
        steps: &[Step],
        options: &KVMap,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<Engine>, SourceModuleCheckError> {
        self.project_polling(steps, options, meter, |_| {
            cancellation.is_some_and(CancellationProbe::is_cancelled)
        })
    }

    fn project_polling(
        &self,
        steps: &[Step],
        options: &KVMap,
        meter: &mut Meter,
        mut cancelled: impl FnMut(usize) -> bool,
    ) -> Result<Outcome<Engine>, SourceModuleCheckError> {
        meter.work(steps.len())?;
        let selected: BTreeMap<_, _> = external_steps(steps).collect();
        // Preserve the complete council projection, including subsumed proof
        // representatives, only for the exact full private declaration set.
        if selected.len() == self.modules.len()
            && selected
                .iter()
                .all(|(name, private)| *private || !self.modules[*name].is_module)
        {
            if cancelled(meter.work) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-modules/project-import",
                )));
            }
            return Ok(Outcome::Complete(self.declarations.clone()));
        }
        if self.is_sealed()
            && let Some(name) = selected.keys().next()
        {
            return Err(unavailable(
                name,
                "a sealed import has no declarations of single modules",
            ));
        }
        let mut engine = self.origin.clone();
        let bound = engine.environment == Environment::new()
            || engine.imported_environment.as_ref() == Some(&engine.environment);
        let mut imported = (*engine.imported_modules).clone();
        let mut dependencies = (*engine.imported_module_dependencies).clone();
        let mut repeated = Vec::new();
        // Declaration readiness follows the checked dependency order. Journal
        // replay separately retains first discovery even after an all-upgrade.
        for name in &self.declaration_order {
            let Some(&private) = selected.get(name) else {
                continue;
            };
            let module = &self.modules[name];
            if cancelled(meter.work) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-modules/project-import",
                )));
            }
            if module.is_module && !private {
                let public = module.public.as_ref().ok_or_else(|| {
                    unavailable(
                        name,
                        "the retained import has no checked exported-file provenance",
                    )
                })?;
                meter.work(public.decoded.constants.len())?;
                let mut limits = self.check_limits.ok_or_else(|| {
                    unavailable(
                        name,
                        "the retained import has no exported-file admission limits",
                    )
                })?;
                limits.admission = meter.limits.source.admission;
                let settled = match self.project_checked_implementations(
                    name,
                    module,
                    &mut engine,
                    options,
                    limits,
                    meter,
                )? {
                    Outcome::Complete(settled) => settled,
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                };
                let decoded = public.without(&settled, limits);
                let check = |engine: &Engine| {
                    engine.check_decoded_olean((*decoded).clone(), options, limits)
                };
                let mut answer = check(&engine);
                if answer.as_ref().is_err_and(rejected_by_kernel) {
                    let exported = &decoded.constants;
                    match self.take_complete_checks(
                        name, module, exported, &engine, options, limits, meter,
                    )? {
                        Outcome::Complete(Some(completed)) => {
                            engine = completed;
                            answer = check(&engine);
                        }
                        Outcome::Complete(None) => {}
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    }
                }
                engine = match answer {
                    Ok(Outcome::Complete(checked)) => checked.engine,
                    Ok(Outcome::Inconclusive(reason)) => {
                        return Ok(Outcome::Inconclusive(reason));
                    }
                    Ok(Outcome::InternalFault(fault)) => {
                        return Ok(Outcome::InternalFault(fault));
                    }
                    Err(error) => match fln_admission::frontier_error_verdict(error) {
                        fln_admission::OleanModuleVerdict::Inconclusive(reason) => {
                            return Ok(Outcome::Inconclusive(reason));
                        }
                        fln_admission::OleanModuleVerdict::InternalFault(fault) => {
                            return Ok(Outcome::InternalFault(fault));
                        }
                        fln_admission::OleanModuleVerdict::Failed(error) => {
                            return Err(SourceModuleCheckError::ImportDeclarations {
                                module: name.clone(),
                                error: Box::new(error),
                            });
                        }
                        _ => {
                            return Err(unavailable(
                                name,
                                "an exported declaration check returned no verdict",
                            ));
                        }
                    },
                };
            } else {
                repeated.extend(module.omitted_entries.iter().map(|(_, copy)| (name, copy)));
                for entry in &module.entries {
                    meter.work(1)?;
                    if cancelled(meter.work) {
                        return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                            "source-modules/project-import",
                        )));
                    }
                    engine.environment = crate::merge_frontier_entry(engine.environment, entry)
                        .map_err(|_| {
                            unavailable(name, "conflicting checked import declarations")
                        })?;
                }
                // A projection of a strict subset has no inherited independent
                // checker map; ordinary admission reconstructs its exact map.
                engine.checker_environment = None;
            }
            imported.insert(name.clone());
            dependencies.insert(name.clone(), module.imports.clone());
        }
        // Several modules may store the same realized theorem, each with its own proof, and
        // admission keeps one of them (`subsumesInfo`, `src/Lean/Environment.lean:2633`). A
        // module whose copy was not kept is complete here only if the kept copy came along
        // with another selected module; no unchecked proof can stand in for it.
        for (module, copy) in repeated {
            meter.work(1)?;
            if !engine.environment.contains(copy) {
                return Err(unavailable(
                    module,
                    "an exact checked declaration snapshot for this import is unavailable",
                ));
            }
        }
        engine.imported_modules = Arc::new(imported);
        engine.imported_module_dependencies = Arc::new(dependencies);
        engine.imported_environment = bound.then(|| engine.environment.clone());
        Ok(Outcome::Complete(engine))
    }

    pub(super) fn replay_metadata(
        &self,
        name: &Name,
        private: bool,
        engine: Engine,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<Engine>, SourceModuleCheckError> {
        if self.is_sealed() {
            return Err(unavailable(
                name,
                "a sealed import has no metadata of single modules",
            ));
        }
        let module = &self.modules[name];
        let (before, after) = if module.is_module && !private {
            let public = module.public.as_ref().ok_or_else(|| {
                unavailable(
                    name,
                    "the retained import has no exported metadata provenance",
                )
            })?;
            (&public.before, &public.after)
        } else {
            (&module.before, &module.after)
        };
        let export = replay::Export::capture(name, before, after, Vec::new(), meter)?;
        let mut engine = match export.replay_metadata(engine, name, meter, cancellation)? {
            Outcome::Complete(engine) => engine,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        for entry in &module.entries {
            meter.work(1)?;
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-modules/replay-executable-metadata",
                )));
            }
            let declaration = entry.declaration().name();
            if !engine.environment.contains(declaration) {
                continue;
            }
            if self.complete.executable_opaques.contains(declaration) {
                Arc::make_mut(&mut engine.executable_opaques).insert(declaration.clone());
            }
            if self.complete.runtime_initializers.contains(declaration) {
                Arc::make_mut(&mut engine.runtime_initializers).insert(declaration.clone());
            }
        }
        Ok(Outcome::Complete(engine))
    }
}

impl imported::SourceOleanImport {
    /// Retain the entry's checked external declarations for a subsequent
    /// SourceModuleSession that consumes this receipt. The session still
    /// checks its own plan, charges the full work and replays all metadata.
    /// A shared receipt retains at most one successful execution's projection.
    pub fn retain_projection_for_session(&mut self) {
        self.contexts.session_seed = Some(OnceLock::new());
    }

    /// Check each source module in its own declared import world. The retained
    /// import receipt, not caller-mutated public report fields, owns the bases.
    /// Modern modules require a receipt whose origin has no inherited imports
    /// or earlier runtime import binding; a raw/incremental Engine lacks the
    /// exported-file provenance needed to reconstruct those views faithfully.
    pub fn check_source_modules(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceModuleCheckLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<SourceModuleCheck>, SourceModuleCheckError> {
        cache::run_collecting(
            &self.contexts.complete,
            modules,
            entry,
            options,
            limits,
            cancellation,
            cache::RunOptions {
                cache: None,
                collect_artifacts: false,
                implicit_init: false,
                contexts: Some(&self.contexts),
                records: None,
                macros: None,
            },
        )
        .map(|outcome| outcome.map_complete(|run| run.result.checked))
    }

    /// Encode only after the whole source graph has passed both checkers in
    /// exact import contexts. Unsupported source metadata still fails closed.
    pub fn compile_source_modules(
        &self,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        options: &KVMap,
        limits: SourceModuleCheckLimits,
        write_budget: OleanWriteBudget,
    ) -> Result<Outcome<SourceModuleBuild>, SourceModuleBuildError> {
        let base = &self.contexts.complete;
        if base.imported_environment.as_ref() != Some(base.environment()) {
            return Err(SourceModuleBuildError::UnboundBase);
        }
        let run = cache::run_collecting(
            base,
            modules,
            entry,
            options,
            limits,
            None,
            cache::RunOptions {
                cache: None,
                collect_artifacts: true,
                implicit_init: true,
                contexts: Some(&self.contexts),
                records: None,
                macros: None,
            },
        )
        .map_err(SourceModuleBuildError::Check)?;
        match run {
            Outcome::Complete(run) => artifacts::finish(run, write_budget).map(Outcome::Complete),
            Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        }
    }
}

#[cfg(test)]
mod public_implementations;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::imported_parsers::{ParserRegistrationError, ParserRegistryLimits};
    use crate::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
    use fln_core::expr::{Expr, Literal, NatLit};
    use fln_env::constants::{
        ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    };
    use fln_olean::format;
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};

    fn name(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    fn definition(label: &str, value: Expr) -> ConstantInfo {
        ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: name(label),
                level_params: Vec::new(),
                type_: Expr::const_(name("Nat"), Vec::new()),
            },
            value,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![name(label)],
        })
    }

    fn natural(value: u64) -> Expr {
        Expr::lit(Literal::Nat(NatLit::from_u64(value)))
    }

    fn import(module: &str) -> OleanModuleImport {
        OleanModuleImport {
            module: name(module),
            import_all: false,
            is_exported: false,
            is_meta: false,
        }
    }

    /// Real codec and council admission retain three distinct artifact owners.
    /// Consumer imports Original; Sibling is a separate root and cannot supply
    /// parser helpers to Consumer merely because both appear in the receipt.
    fn receipt() -> SourceOleanImport {
        let admission = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
        let seed = Engine::with_source_seed(admission)
            .unwrap()
            .into_complete()
            .unwrap();
        let specs = [
            (
                name("Original"),
                Vec::new(),
                vec![
                    definition("Original.helper", natural(1)),
                    definition("Original.other", natural(2)),
                ],
            ),
            (
                name("Consumer"),
                vec![import("Original")],
                vec![definition(
                    "Consumer.owner",
                    Expr::const_(name("Original.helper"), Vec::new()),
                )],
            ),
            (
                name("Sibling"),
                Vec::new(),
                vec![definition("Sibling.helper", natural(3))],
            ),
        ];
        let bytes: Vec<_> = specs
            .iter()
            .map(|(_, imports, constants)| {
                encode_module(
                    ModuleWriteInput {
                        is_module: false,
                        imports,
                        constants,
                        extra_const_names: &[],
                    },
                    OleanWriteHeader {
                        version: format::OLEAN_ACCEPTED_VERSIONS[0],
                        flags: 1,
                        lean_version: format::PIN_TAG.strip_prefix('v').unwrap(),
                        githash: format::PIN_COMMIT,
                        base_addr: (format::REGION_ALIGN * 2) as u64,
                    },
                    WriteBudget::default(),
                )
                .unwrap()
                .bytes
            })
            .collect();
        let inputs: Vec<_> = specs
            .iter()
            .zip(&bytes)
            .map(|((name, _, _), artifact)| OleanModuleInput {
                name,
                artifact,
                server_artifact: None,
                private_artifact: None,
            })
            .collect();
        seed.import_olean_modules_for_source(
            &inputs,
            &[name("Consumer"), name("Sibling")],
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                bytes.iter().map(Vec::len).sum(),
                admission.kernel,
            )),
        )
        .unwrap()
        .into_complete()
        .unwrap()
    }

    fn assert_original(receipt: &SourceOleanImport) {
        let parsers = receipt
            .prepare_imported_parsers(ParserRegistryLimits::default())
            .unwrap();
        let product = parsers
            .project_imports(
                &[name("Original"), name("Consumer"), name("Sibling")],
                &receipt.engine,
            )
            .unwrap();
        assert!(product.is_empty());
        for module in &receipt.checked.modules {
            assert!(receipt.contexts.retains_checked_module(module));
        }
    }

    fn assert_owner_refusal(receipt: &SourceOleanImport, module: &str) {
        let error = receipt
            .prepare_imported_parsers(ParserRegistryLimits::default())
            .unwrap_err();
        assert!(!error.is_resource(), "{error:?}");
        assert!(
            matches!(&error, ParserRegistrationError::Owner { module: owner, reason, .. }
                if *owner == name(module)
                    && *reason == "public checking report differs from retained parser ownership"),
            "{error:?}"
        );
    }

    #[test]
    fn parser_receipts_bind_original_imports_and_module_parts() {
        let mut receipt = receipt();
        assert_original(&receipt);
        let index = receipt
            .checked
            .modules
            .iter()
            .position(|module| module.name == name("Consumer"))
            .unwrap();
        let original = receipt.checked.modules[index].decoded.clone();
        let base = receipt.engine.logical_root(&KVMap::new());
        for mutation in 0..7 {
            receipt.checked.modules[index].decoded = original.clone();
            let decoded = &mut receipt.checked.modules[index].decoded;
            match mutation {
                0 => decoded.module.imports.push(import("Sibling")),
                1 => decoded.module.imports[0].module = name("Sibling"),
                2 => decoded.module.imports[0].import_all = true,
                3 => decoded.module.imports[0].is_exported = true,
                4 => decoded.module.imports[0].is_meta = true,
                5 => decoded.module.is_module = !decoded.module.is_module,
                6 => decoded.companion_parts_loaded = !decoded.companion_parts_loaded,
                _ => unreachable!(),
            }
            assert_owner_refusal(&receipt, "Consumer");
            assert_eq!(receipt.engine.logical_root(&KVMap::new()), base);
        }
        receipt.checked.modules[index].decoded = original;
        assert_original(&receipt);
    }

    #[test]
    fn parser_receipts_bind_owner_values_and_original_module_assignment() {
        let mut receipt = receipt();
        assert_original(&receipt);
        let index = receipt
            .checked
            .modules
            .iter()
            .position(|module| module.name == name("Original"))
            .unwrap();
        let original = receipt.checked.modules[index].decoded.clone();
        let sibling = receipt
            .engine
            .environment()
            .find(&name("Sibling.helper"))
            .unwrap()
            .clone();
        for mutation in 0..5 {
            receipt.checked.modules[index].decoded = original.clone();
            let constants = &mut receipt.checked.modules[index].decoded.constants;
            match mutation {
                0 => constants.push(sibling.clone()),
                1 => constants[0] = sibling.clone(),
                2 => constants[0] = definition("Original.helper", natural(99)),
                3 => constants.swap(0, 1),
                4 => constants.truncate(1),
                _ => unreachable!(),
            }
            assert_owner_refusal(&receipt, "Original");
            assert_eq!(
                receipt.engine.environment().find(sibling.name()),
                Some(&sibling)
            );
        }
        receipt.checked.modules[index].decoded = original;
        assert_original(&receipt);
    }

    #[test]
    fn parser_receipts_bound_public_reports_before_owner_comparison() {
        let mut receipt = receipt();
        let original = receipt.checked.modules[0].decoded.clone();
        let first = &receipt.checked.modules[0];
        receipt.checked.modules.push(CheckedOleanModule {
            name: name("Forged"),
            decoded: first.decoded.clone(),
            base_logical_root: first.base_logical_root,
            result_logical_root: first.result_logical_root,
            declarations: Vec::new(),
        });
        let limits = ParserRegistryLimits {
            max_modules: 3,
            ..ParserRegistryLimits::default()
        };
        assert!(matches!(
            receipt.prepare_imported_parsers(limits),
            Err(ParserRegistrationError::Limit("modules"))
        ));
        receipt.checked.modules.pop();
        receipt.checked.modules[0].decoded.constants[0] = definition("Forged.owner", natural(0));
        let limits = ParserRegistryLimits {
            max_declarations: 0,
            ..ParserRegistryLimits::default()
        };
        assert!(matches!(
            receipt.prepare_imported_parsers(limits),
            Err(ParserRegistrationError::Limit("owner declarations"))
        ));
        receipt.checked.modules[0].decoded = original;
        assert_original(&receipt);
    }

    #[test]
    fn exported_header_agrees_accepts_rebased_syntax_handles_and_rejects_mismatches() {
        use fln_core::options::{DataValue, SyntaxHandle};
        use fln_env::constants::{AxiomVal, ConstantVal, DefinitionVal, ReducibilityHints};

        let base_addr = 0x6835_8000_0000_u64;
        let artifact_len = 0x20000_u64;
        let offset = 45568_u64;
        let mdata_expr = |handle: u64, nat: u64| {
            Expr::mdata(
                KVMap::from_entries(vec![
                    (
                        name("_patWithRef"),
                        DataValue::OfSyntax(SyntaxHandle(handle)),
                    ),
                    (name("_recAppPos"), DataValue::OfNat(nat)),
                ]),
                natural(1),
            )
        };
        let defn = |handle: u64, nat: u64, safety: DefinitionSafety| {
            ConstantInfo::Defn(DefinitionVal {
                base: ConstantVal {
                    name: name("Demo.f"),
                    level_params: Vec::new(),
                    type_: Expr::const_(name("Nat"), Vec::new()),
                },
                value: mdata_expr(handle, nat),
                hints: ReducibilityHints::Opaque,
                safety,
                all: vec![name("Demo.f")],
            })
        };
        let exported = defn(offset, 7, DefinitionSafety::Partial);
        let private_rebased = defn(base_addr + offset, 7, DefinitionSafety::Partial);
        assert!(exported_header_agrees_with_base(
            &exported,
            &private_rebased,
            base_addr,
            artifact_len
        ));
        // Wrong offset, unaligned offset, out-of-range offset, or non-syntax diff must fail.
        assert!(!exported_header_agrees_with_base(
            &exported,
            &defn(base_addr + offset + 8, 7, DefinitionSafety::Partial),
            base_addr,
            artifact_len
        ));
        assert!(!exported_header_agrees_with_base(
            &defn(offset + 1, 7, DefinitionSafety::Partial),
            &defn(base_addr + offset + 1, 7, DefinitionSafety::Partial),
            base_addr,
            artifact_len
        ));
        assert!(!exported_header_agrees_with_base(
            &exported,
            &private_rebased,
            base_addr,
            offset
        ));
        assert!(!exported_header_agrees_with_base(
            &exported,
            &defn(base_addr + offset, 8, DefinitionSafety::Partial),
            base_addr,
            artifact_len
        ));

        // Body-stripped Axiom header with rebased syntax handle in its type agrees with Unsafe Defn.
        let exported_ax = ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: name("Demo.f"),
                level_params: Vec::new(),
                type_: mdata_expr(offset, 7),
            },
            is_unsafe: true,
        });
        let private_unsafe = ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: name("Demo.f"),
                level_params: Vec::new(),
                type_: mdata_expr(base_addr + offset, 7),
            },
            value: natural(2),
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Unsafe,
            all: vec![name("Demo.f")],
        });
        assert!(exported_header_agrees_with_base(
            &exported_ax,
            &private_unsafe,
            base_addr,
            artifact_len
        ));

        // Lean v4.36.0 (`AddDecl.lean:131`) exports hidden `partial` definitions
        // as `is_unsafe: true` axioms; an `is_unsafe: false` header must be rejected.
        let private_partial = ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: name("Demo.f"),
                level_params: Vec::new(),
                type_: mdata_expr(base_addr + offset, 7),
            },
            value: natural(2),
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Partial,
            all: vec![name("Demo.f")],
        });
        assert!(exported_header_agrees_with_base(
            &exported_ax,
            &private_partial,
            base_addr,
            artifact_len
        ));
        let exported_safe_ax = ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: name("Demo.f"),
                level_params: Vec::new(),
                type_: mdata_expr(offset, 7),
            },
            is_unsafe: false,
        });
        assert!(!exported_header_agrees_with_base(
            &exported_safe_ax,
            &private_partial,
            base_addr,
            artifact_len
        ));
    }

    fn checked_export(labels: &[&str], meter: &mut Meter) -> replay::Export {
        let base = Engine::builder().build_empty();
        let declarations: Vec<_> = labels
            .iter()
            .map(|label| {
                Declaration::Axiom(fln_env::constants::AxiomVal {
                    base: ConstantVal {
                        name: name(label),
                        level_params: Vec::new(),
                        type_: Expr::sort(fln_core::level::Level::one()),
                    },
                    is_unsafe: false,
                })
            })
            .collect();
        let result = base
            .admit_declarations(&declarations, &KVMap::new(), meter.limits.source.admission)
            .unwrap()
            .into_complete()
            .unwrap();
        replay::Export::capture(
            &name("Fixture"),
            base.environment(),
            result.engine.environment(),
            declarations,
            meter,
        )
        .unwrap()
    }

    #[test]
    fn source_prefixes_obey_postorder_visibility_and_exact_external_inputs() {
        let base = Engine::builder().build_empty();
        let options = KVMap::new();
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        ));
        let mut meter = Meter::for_imports(limits);
        let names = [name("Client"), name("Provider")];
        let modules = [
            SourceModuleInput {
                name: &names[0],
                source: b"prelude\nimport Provider",
            },
            SourceModuleInput {
                name: &names[1],
                source: b"prelude",
            },
        ];
        let plan =
            graph::Plan::new(&modules, &names[0], base.imported_modules(), &mut meter).unwrap();
        assert_eq!(plan.order, [1, 0]);
        let mut run = ImportReplay::new(&base, None, &plan, &modules, &options, None);
        let provider = checked_export(&["p"], &mut meter)
            .with_private(checked_export(&["p", "secret"], &mut meter));
        let client = checked_export(&["c"], &mut meter)
            .with_private(checked_export(&["c", "hidden"], &mut meter));
        run.insert(1, Arc::new(provider));
        run.insert(0, Arc::new(client));
        let public = [Step::Source(1, false)];
        let both = [Step::Source(0, false), Step::Source(1, false)];
        let check = |run: &mut ImportReplay<'_>, steps: &[Step], runtime| {
            run.declarations(
                base.clone(),
                steps,
                runtime,
                &mut Meter::for_imports(limits),
            )
            .unwrap()
            .into_complete()
            .unwrap()
        };
        let (first, work) = check(&mut run, &public, false);
        assert_eq!(work, 1);
        let (private, work) = check(&mut run, &public, true);
        assert_eq!(work, 2);
        assert!(private.environment.contains(&name("secret")));
        // The logical walk extends the private provider with a public client.
        // The runtime walk must replay only the client's two declarations.
        let mixed = [Step::Source(0, false), Step::Source(1, true)];
        let (logical, work) = check(&mut run, &mixed, false);
        assert_eq!(work, 1);
        assert!(logical.environment.contains(&name("secret")));
        assert!(!logical.environment.contains(&name("hidden")));
        let runtime = [Step::Source(1, true), Step::Source(0, true)];
        let (implementation, work) = check(&mut run, &runtime, true);
        assert_eq!(work, 2);
        assert!(implementation.environment.contains(&name("hidden")));
        assert_eq!(check(&mut run, &mixed, true).1, 0);
        // Changing the external projection still forces a full replay.
        let other = [
            Step::External(name("A"), true),
            Step::Source(0, true),
            Step::Source(1, true),
        ];
        assert_eq!(check(&mut run, &other, true).1, 4);
        let (hit, work) = check(&mut run, &public, false);
        assert_eq!(work, 0);
        assert!(hit.environment.has_same_snapshot(first.environment()));
        assert!(!hit.environment.contains(&name("secret")));
        let (extended, work) = check(&mut run, &both, false);
        assert_eq!(work, 1);
        assert!(extended.environment.contains(&name("p")));
        assert!(extended.environment.contains(&name("c")));
        assert_eq!(check(&mut run, &both, false).1, 0);
        let (shorter, work) = check(&mut run, &public, false);
        assert_eq!(work, 1);
        assert!(!shorter.environment.contains(&name("c")));
        // The same source prefix cannot cover even one changed external view.
        for private in [false, true] {
            let mixed = [Step::External(name("A"), private), Step::Source(1, false)];
            assert_eq!(check(&mut run, &mixed, false).1, 1);
            assert_eq!(check(&mut run, &mixed, false).1, 0);
        }
        // A duplicate declaration in the suffix must fail on every attempt.
        run.insert(0, Arc::new(checked_export(&["p"], &mut meter)));
        assert_eq!(check(&mut run, &public, false).1, 1);
        for _ in 0..2 {
            assert!(matches!(
                run.declarations(base.clone(), &both, false, &mut meter),
                Err(SourceModuleCheckError::Replay { module, .. }) if module == names[0]
            ));
            assert_eq!(check(&mut run, &public, false).1, 0);
        }
    }

    #[test]
    fn exported_declarations_reuse_only_an_identical_local_projection() {
        let receipt = receipt();
        let contexts = &receipt.contexts;
        let steps = [
            Step::External(name("Original"), false),
            Step::External(name("Consumer"), false),
        ];
        let options = KVMap::new();
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        ));
        let prepare = || {
            let mut meter = Meter::for_imports(limits);
            meter.work(11).unwrap();
            let (engine, local) = contexts
                .project_local(&steps, &options, &mut meter, None)
                .unwrap()
                .into_complete()
                .unwrap();
            (engine, local.unwrap(), meter.work - 11)
        };
        let (engine, local, work) = prepare();
        let mut meter = Meter::for_imports(limits);
        let public = contexts
            .project_public(&steps, &options, &mut meter, None, Some(local))
            .unwrap()
            .into_complete()
            .unwrap();
        assert!(public.environment.has_same_snapshot(&engine.environment));
        assert_eq!(meter.work, work);
        assert!(work > steps.len());
        assert!(public.environment.contains(&name("Consumer.owner")));
        assert!(!public.environment.contains(&name("Sibling.helper")));

        // Private-only imports must disappear from the exported declaration world.
        let mut meter = Meter::for_imports(limits);
        let subset = contexts
            .project_public(&steps[..1], &options, &mut meter, None, Some(prepare().1))
            .unwrap()
            .into_complete()
            .unwrap();
        assert!(subset.environment.contains(&name("Original.helper")));
        assert!(!subset.environment.contains(&name("Consumer.owner")));
        let mut changed_options = options.clone();
        changed_options.insert(name("pp.all"), fln_core::options::DataValue::OfBool(true));
        let mut changed_limits = limits;
        changed_limits.source.admission.high_risk_k1_steps ^= 1;
        let mut upgraded = steps.clone();
        upgraded[1] = Step::External(name("Consumer"), true);
        for (requested, opts, budget) in [
            (&upgraded, &options, limits),
            (&steps, &changed_options, limits),
            (&steps, &options, changed_limits),
        ] {
            let (original, local, _) = prepare();
            let checked = contexts
                .project_public(
                    requested,
                    opts,
                    &mut Meter::for_imports(budget),
                    None,
                    Some(local),
                )
                .unwrap()
                .into_complete()
                .unwrap();
            assert_eq!(original.logical_root(opts), checked.logical_root(opts));
            assert!(!original.environment.has_same_snapshot(&checked.environment));
        }
        let mut tight = Meter::for_imports(limits);
        tight.limits.max_work = work - 1;
        assert!(matches!(
            contexts.project_public(&steps, &options, &mut tight, None, Some(prepare().1)),
            Err(SourceModuleCheckError::Limit {
                resource: "module work",
                ..
            })
        ));
        struct Cancel;
        impl CancellationProbe for Cancel {
            fn is_cancelled(&self) -> bool {
                true
            }
        }
        assert!(matches!(
            contexts.project_public(
                &steps,
                &options,
                &mut meter,
                Some(&Cancel),
                Some(prepare().1)
            ),
            Ok(Outcome::Inconclusive(_))
        ));
    }

    #[test]
    fn session_reuses_only_the_external_part_of_the_same_receipt() {
        let first = receipt();
        let second = receipt();
        let contexts = &first.contexts;
        let options = KVMap::new();
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        ));
        let steps = [
            Step::External(name("Original"), false),
            Step::External(name("Consumer"), false),
        ];
        let mut saved = None;
        let mut meter = Meter::for_imports(limits);
        let (engine, _) = contexts
            .project_for_session(&steps, &options, &mut meter, None, &mut saved)
            .unwrap()
            .into_complete()
            .unwrap();
        let work = meter.work;
        let stored = saved.clone().unwrap();
        let mixed = [
            Step::Source(7, false),
            steps[0].clone(),
            Step::Source(3, true),
            steps[1].clone(),
        ];
        let mut replay = Meter::for_imports(limits);
        let (other, local) = contexts
            .project_for_session(&mixed, &options, &mut replay, None, &mut saved)
            .unwrap()
            .into_complete()
            .unwrap();
        assert!(engine.environment.has_same_snapshot(&other.environment));
        assert!(Arc::ptr_eq(&stored, saved.as_ref().unwrap()));
        assert_eq!(replay.work, work + 2);
        assert_eq!(local.unwrap().steps, mixed);

        let mut private = steps.clone();
        private[0] = Step::External(name("Original"), true);
        let reversed = [steps[1].clone(), steps[0].clone()];
        for (receipt, requested) in [
            (&second.contexts, &steps[..]),
            (contexts, &steps[..1]),
            (contexts, &private),
            (contexts, &reversed),
        ] {
            let mut meter = Meter::for_imports(limits);
            assert!(
                stored
                    .replay(receipt, requested, &options, &mut meter, None)
                    .unwrap()
                    .is_none()
            );
            assert_eq!((meter.work, meter.bytes), (0, 0));
        }
        let (subset, _) = contexts
            .project_for_session(&steps[..1], &options, &mut meter, None, &mut saved)
            .unwrap()
            .into_complete()
            .unwrap();
        assert!(!subset.environment.contains(&name("Consumer.owner")));
        assert!(!Arc::ptr_eq(&stored, saved.as_ref().unwrap()));
    }

    #[test]
    fn source_prefix_hits_charge_and_poll_at_each_original_declaration() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        struct Countdown(AtomicUsize);
        impl CancellationProbe for Countdown {
            fn is_cancelled(&self) -> bool {
                self.0.fetch_add(1, Ordering::Relaxed) == 3
            }
        }
        let base = Engine::builder().build_empty();
        let options = KVMap::new();
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        ));
        let mut meter = Meter::for_imports(limits);
        let owner = name("Provider");
        let modules = [SourceModuleInput {
            name: &owner,
            source: b"prelude",
        }];
        let plan = graph::Plan::new(&modules, &owner, base.imported_modules(), &mut meter).unwrap();
        let steps = [Step::Source(0, false)];
        let export = Arc::new(checked_export(&["a", "b", "c"], &mut meter));
        let probe = Countdown(AtomicUsize::new(0));
        let mut run = ImportReplay::new(&base, None, &plan, &modules, &options, Some(&probe));
        run.insert(0, Arc::clone(&export));
        let (checked, count) = run
            .declarations(base.clone(), &steps, false, &mut meter)
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(count, 3);
        // A different starting snapshot already contains these declarations.
        probe.0.store(0, Ordering::Relaxed);
        assert!(matches!(
            run.declarations(checked, &steps, false, &mut meter),
            Err(SourceModuleCheckError::Replay { .. })
        ));
        for budget in 0..=3 {
            for stop in 0..=3 {
                let mut compare = |hit: bool| {
                    let mut meter = Meter::for_imports(limits);
                    meter.limits.max_work = budget;
                    probe.0.store(3 - stop, Ordering::Relaxed);
                    let outcome = if hit {
                        run.declarations(base.clone(), &steps, false, &mut meter)
                            .map(|outcome| {
                                outcome.map_complete(|(engine, replayed)| {
                                    assert_eq!(replayed, 0);
                                    engine
                                })
                            })
                    } else {
                        export.replay_declarations(
                            base.clone(),
                            &owner,
                            &options,
                            &mut meter,
                            Some(&probe),
                        )
                    };
                    let result = match outcome {
                        Ok(Outcome::Complete(engine)) => Ok(Some(engine.logical_root(&options))),
                        Ok(Outcome::Inconclusive(reason)) => Err(reason),
                        Err(SourceModuleCheckError::Limit {
                            resource: "module work",
                            limit,
                        }) if limit == budget => Ok(None),
                        other => panic!("unexpected replay result {other:?}"),
                    };
                    (result, meter.work, probe.0.load(Ordering::Relaxed))
                };
                assert_eq!(
                    compare(true),
                    compare(false),
                    "budget {budget}, stop {stop}"
                );
            }
        }
    }

    #[test]
    fn cancellable_projection_replays_each_checkpoint_and_the_same_work() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        struct StopAt {
            poll: usize,
            count: AtomicUsize,
        }
        impl CancellationProbe for StopAt {
            fn is_cancelled(&self) -> bool {
                self.count.fetch_add(1, Ordering::Relaxed) == self.poll
            }
        }
        let probe = |poll| StopAt {
            poll,
            count: AtomicUsize::new(0),
        };
        let receipt = receipt();
        let contexts = &receipt.contexts;
        let steps = [
            Step::External(name("Original"), false),
            Step::External(name("Consumer"), false),
        ];
        let options = KVMap::new();
        let limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        ));
        let prepare = || {
            let mut meter = Meter::for_imports(limits);
            meter.work(37).unwrap();
            let never = probe(usize::MAX);
            let (engine, local) = contexts
                .project_local(&steps, &options, &mut meter, Some(&never))
                .unwrap()
                .into_complete()
                .unwrap();
            (engine, local.unwrap(), never.count.load(Ordering::Relaxed))
        };
        let (_, _, polls) = prepare();
        assert!(polls > steps.len(), "exercise both module and entry polls");
        for stop in 0..=polls {
            let (engine, local, _) = prepare();
            let compare = |cached| {
                let mut meter = Meter::for_imports(limits);
                meter.work(13).unwrap();
                let cancel = probe(stop);
                let result = contexts
                    .project_public(&steps, &options, &mut meter, Some(&cancel), cached)
                    .unwrap();
                assert_eq!(cancel.count.load(Ordering::Relaxed), (stop + 1).min(polls));
                (result, meter.work, meter.bytes)
            };
            let (direct, work, bytes) = compare(None);
            let mut prior = Some(Arc::clone(&local.projection));
            let mut mixed = steps.to_vec();
            mixed.insert(1, Step::Source(9, true));
            let mut session_meter = Meter::for_imports(limits);
            session_meter.work(13).unwrap();
            let cancel = probe(stop);
            let reused = contexts
                .project_for_session(
                    &mixed,
                    &options,
                    &mut session_meter,
                    Some(&cancel),
                    &mut prior,
                )
                .unwrap();
            assert_eq!((session_meter.work, session_meter.bytes), (work + 1, bytes));
            assert_eq!(cancel.count.load(Ordering::Relaxed), (stop + 1).min(polls));
            assert!(Arc::ptr_eq(prior.as_ref().unwrap(), &local.projection));
            if stop == polls {
                let (hit, _) = reused.into_complete().unwrap();
                assert!(hit.environment.has_same_snapshot(&engine.environment));
            } else {
                assert!(matches!((&direct, reused),
                    (Outcome::Inconclusive(a), Outcome::Inconclusive(b)) if *a == b));
            }
            let (cached, actual_work, actual_bytes) = compare(Some(local));
            assert_eq!((work, bytes), (actual_work, actual_bytes));
            if stop == polls {
                let public = cached.into_complete().unwrap();
                assert!(public.environment.has_same_snapshot(&engine.environment));
                assert_eq!(
                    public.logical_root(&options),
                    direct.into_complete().unwrap().logical_root(&options)
                );
            } else {
                assert!(matches!((direct, cached),
                    (Outcome::Inconclusive(a), Outcome::Inconclusive(b)) if a == b));
            }
        }
    }

    #[test]
    fn complete_context_fast_path_matches_incremental_replay_and_enforces_guards() {
        use fln_env::extensions::{
            CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
        };

        let n = |s: &str| Name::from_components(s.split('.'));
        let origin = Engine::from_environment(Environment::new());
        let root = origin.logical_root(&KVMap::new());
        let desc = ExtensionDescriptor {
            name: n("Test.CompleteFastPathExt"),
            merge: MergeSemantics::AppendOrdered,
            checkpoint: CheckpointSemantics::JournalSuffix,
            provenance: PayloadProvenance::Understood,
        };
        let env0 = Environment::new()
            .register_extension(desc.clone())
            .expect("register ext");
        let mut env1 = env0.clone();
        for i in 0..40_u32 {
            env1 = env1
                .push_extension_entry(&desc.name, Arc::<[u8]>::from(i.to_le_bytes().as_slice()))
                .expect("push ext A");
        }
        let mut env2 = env1.clone();
        for i in 40..80_u32 {
            env2 = env2
                .push_extension_entry(&desc.name, Arc::<[u8]>::from(i.to_le_bytes().as_slice()))
                .expect("push ext B");
        }
        let complete = Engine::from_environment(env2.clone());
        let mk_mod = |sym: &str, is_module: bool| ExternalModule {
            imports: Vec::new(),
            import_specs: Vec::new(),
            is_module,
            companion_parts_loaded: false,
            entries: Vec::new(),
            omitted_entries: Vec::new(),
            before: if sym == "A" {
                env0.clone()
            } else {
                env1.clone()
            },
            after: if sym == "A" {
                env1.clone()
            } else {
                env2.clone()
            },
            public: None,
        };
        let mut modules = BTreeMap::new();
        modules.insert(n("A"), mk_mod("A", false));
        modules.insert(n("B"), mk_mod("B", true));
        let contexts = ImportContexts {
            identity: Arc::new(()),
            session_seed: None,
            origin: origin.clone(),
            declarations: Engine::from_environment(Environment::new()),
            complete: complete.clone(),
            modules,
            declaration_order: vec![n("A"), n("B")],
            complete_order: vec![n("A"), n("B")],
            image_replay: None,
            measured_replay: OnceLock::new(),
            check_limits: None,
            worlds: None,
        };
        let mut limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(8 * 1024 * 1024)),
        ));
        // Tight work budget (10 < 80 metadata entries): fast path succeeds in O(modules) = 2 work!
        limits.max_work = 10;
        let mut fast_meter = Meter {
            work: 0,
            bytes: 0,
            limits,
        };
        let full_steps = vec![Step::External(n("A"), true), Step::External(n("B"), true)];
        let fast_engine = match contexts
            .project_complete(&full_steps, &mut fast_meter, None)
            .expect("fast path must succeed under tight work budget")
        {
            Some(Outcome::Complete(engine)) => engine,
            other => panic!("expected complete fast path, got {other:?}"),
        };
        assert_eq!(fast_meter.work, 2);

        // Incremental replay under generous budget must yield bit-for-bit identical environment.
        let mut inc_limits = limits;
        inc_limits.max_work = 10_000;
        let mut inc_meter = Meter {
            work: 0,
            bytes: 0,
            limits: inc_limits,
        };
        let mut inc_engine = match contexts
            .project(&full_steps, &KVMap::new(), &mut inc_meter, None)
            .expect("incremental project")
        {
            Outcome::Complete(engine) => engine,
            other => panic!("expected incremental engine, got {other:?}"),
        };
        for step in &full_steps {
            let Step::External(name, private) = step else {
                unreachable!()
            };
            inc_engine = match contexts
                .replay_metadata(name, *private, inc_engine, &mut inc_meter, None)
                .expect("replay metadata")
            {
                Outcome::Complete(engine) => engine,
                other => panic!("expected replayed engine, got {other:?}"),
            };
        }
        assert!(fast_engine.environment() == inc_engine.environment());
        assert_eq!(
            fast_engine.logical_root(&KVMap::new()),
            inc_engine.logical_root(&KVMap::new())
        );
        assert!(inc_meter.work > limits.max_work);

        let replay = contexts
            .measure_image_replay(limits.source.admission)
            .unwrap();
        let (order, metas) = contexts.export_base_image_modules();
        let sealed = ImportContexts::from_base_image_complete(
            &origin,
            &contexts.declarations,
            &complete,
            order,
            metas,
            replay,
        );
        let mut mixed = full_steps.clone();
        mixed.push(Step::Source(0, true));
        struct Countdown(std::cell::Cell<usize>);
        impl CancellationProbe for Countdown {
            fn is_cancelled(&self) -> bool {
                let left = self.0.get();
                self.0.set(left.saturating_sub(1));
                left == 0
            }
        }
        // One before-import and forty journal polls per external module.
        for stop in 0..=82 {
            let mut meter = Meter::for_imports(limits);
            let mut engine = sealed.declarations.clone();
            let probe = Countdown(std::cell::Cell::new(stop));
            let result = sealed
                .replay_image_prefix(&mixed, &mut engine, &mut meter, Some(&probe))
                .unwrap();
            if stop == 82 {
                assert!(matches!(result, Outcome::Complete(2)));
                assert_eq!(meter.work + full_steps.len(), inc_meter.work);
                assert_eq!(meter.bytes, inc_meter.bytes);
                assert!(engine.environment == inc_engine.environment);
            } else {
                let phase = if stop % 41 == 0 {
                    "source-modules/before-import"
                } else {
                    "source-modules/replay-extension"
                };
                assert!(matches!(result, Outcome::Inconclusive(reason)
                    if reason == Inconclusive::cancelled(phase)));
                assert!(engine.environment == sealed.declarations.environment);
            }
        }

        // Negative guards: partial subset, reordered steps, public-only module-system import,
        // and source step must all return Ok(None) so exact per-module replay runs.
        for non_match in [
            vec![Step::External(n("A"), true)],
            vec![Step::External(n("B"), true), Step::External(n("A"), true)],
            vec![Step::External(n("A"), true), Step::External(n("B"), false)],
            vec![Step::Source(0, true), Step::External(n("B"), true)],
        ] {
            let mut m = Meter {
                work: 0,
                bytes: 0,
                limits: inc_limits,
            };
            assert!(
                contexts
                    .project_complete(&non_match, &mut m, None)
                    .expect("non-match check")
                    .is_none(),
                "non-matching steps must not trigger complete fast path: {non_match:?}"
            );
            assert!(
                sealed
                    .replay_image_prefix(&non_match, &mut sealed.declarations.clone(), &mut m, None)
                    .is_err()
            );
            assert_eq!(m.work, 0);
        }

        // What a sealed import does not hold it refuses. A world made of it would lack the metadata.
        let mut m = Meter::for_imports(limits);
        assert!(matches!(
            sealed.project(&full_steps[..1], &KVMap::new(), &mut m, None),
            Err(SourceModuleCheckError::ImportContext { .. })
        ));
        assert!(matches!(
            sealed.replay_metadata(&n("A"), true, sealed.declarations.clone(), &mut m, None),
            Err(SourceModuleCheckError::ImportContext { .. })
        ));

        // Tight work budget (< steps.len()) and cancellation must still be enforced.
        let mut tiny = limits;
        tiny.max_work = 1;
        let mut tiny_meter = Meter {
            work: 0,
            bytes: 0,
            limits: tiny,
        };
        assert!(matches!(
            contexts.project_complete(&full_steps, &mut tiny_meter, None),
            Err(SourceModuleCheckError::Limit {
                resource: "module work",
                limit: 1
            })
        ));
        struct Cancel;
        impl CancellationProbe for Cancel {
            fn is_cancelled(&self) -> bool {
                true
            }
        }
        let mut cancel_meter = Meter {
            work: 0,
            bytes: 0,
            limits: inc_limits,
        };
        assert!(matches!(
            contexts
                .project_complete(&full_steps, &mut cancel_meter, Some(&Cancel))
                .expect("cancellation is non-error outcome"),
            Some(Outcome::Inconclusive(_))
        ));
        let _ = root;
    }
}
