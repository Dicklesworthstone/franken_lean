//! The `reuse-verified` import posture: D6's single named exception (bead `fln-uyuz`).
//!
//! The posture, its records, its keys and its re-proof live in
//! [`fln_admission::reuse`], beside the council whose admissions they record (bead
//! `fln-import-reuse-composes-4ngt`): every decision about whether and what to record,
//! and every re-proof, is that crate's code. `fln` keeps every public name here and
//! supplies two things the crate cannot: the metadata activation that runs after the
//! council ([`super::imported`]), whose effect reaches a record only through the
//! result root every reuse compares, and the record store, which is untrusted by
//! design.
use super::base_image_cache::bundles::Shelf;
pub use super::base_image_cache::worlds::WorldKey;
use super::base_image_cache::worlds::{Opened, Validated, World, WorldStore, Worlds};
pub use super::contexts::SourceProgram;
use super::imported::{
    SourceImportHost, SourceOleanImport, SourceOleanImportError, SourceOleanImportLimits,
};
use crate::*;
pub use fln_admission::reuse::{
    CheckerIdentity, ImportAdmission, ImportClosureKey, ImportPosture, ImportPostureReport,
    ImportPostureRequest, ImportReuseRecord, ImportReuseRefusal, ImportReuseStore, ModuleDigests,
    PartDigest, PartHasher, RecordLookup, RecordWrite, ReuseVerified,
};
pub use fln_elab::warm::Ahead;
use fln_elab::warm::{Tables, View};

/// A reused closure, or why its record was refused
/// ([`fln_admission::reuse::ImportReuse`] over [`SourceOleanImport`]).
pub type ImportReuse = fln_admission::reuse::ImportReuse<SourceOleanImport>;

type ImportResult<T> = std::result::Result<T, SourceOleanImportError>;

fn image_report(
    key: ImportClosureKey,
    record: RecordLookup,
    modules: usize,
) -> ImportPostureReport {
    ImportPostureReport {
        posture: ImportPosture::ReuseVerified,
        admission: ImportAdmission::Reused,
        key: Some(key),
        record,
        record_write: RecordWrite::NotAttempted,
        reused_modules: modules,
        council_modules: 0,
    }
}

fn image_file(directory: &std::path::Path, key: ImportClosureKey) -> std::path::PathBuf {
    directory.join(format!("{}.baseimg", key.to_hex()))
}

/// A sealed image opened before anyone knows that it is the one an import needs.
///
/// Hashing the files of a closure takes as long as opening its image and reading the tables that
/// elaboration wants from it. A caller that expects the closure it met last time does both at
/// once. The expectation is worth nothing by itself: the import computes the key of the files it
/// was given as always, and looks at this image only if that is `key`. That is exactly when it
/// would have opened the same file itself, with the same checks.
pub struct ForeseenImage {
    key: ImportClosureKey,
    checker: CheckerIdentity,
    limits: SourceOleanImportLimits,
    import: SourceOleanImport,
    record: RecordLookup,
    opened: Opened,
    tables: Tables,
}

/// The `.olean` modules of an import, its roots in order, and the bounds it is held to.
#[derive(Clone, Copy)]
pub struct ImportClosure<'a> {
    pub modules: &'a [OleanModuleInput<'a>],
    pub roots: &'a [Name],
    pub options: &'a KVMap,
    pub limits: SourceOleanImportLimits,
    /// The files that this import is for, if they are known. A sealed image can then serve
    /// `module` files too: it has the worlds that these files ask for, and no others.
    pub program: Option<SourceProgram<'a>>,
}

/// An [`ImportClosure`] by what its parts hold, for a caller that digested the files and did not
/// keep their bytes.
#[derive(Clone, Copy)]
pub struct DigestedClosure<'a> {
    pub modules: &'a [ModuleDigests<'a>],
    /// What each of the modules imports, in the order of its header. An import can be put
    /// together from sealed modules only if these are right.
    pub imports: &'a [&'a [Name]],
    pub roots: &'a [Name],
    pub options: &'a KVMap,
    pub limits: SourceOleanImportLimits,
    pub program: Option<SourceProgram<'a>>,
}

/// What a caller expects to import, before it knows.
#[derive(Clone, Copy)]
pub struct Expected<'a> {
    pub closure: ImportClosureKey,
    /// The worlds of its `module` files, and the bounds that their declarations are held to.
    pub worlds: &'a [WorldKey],
    pub admission: EngineAdmissionLimits,
}

/// Waits for the image, if one was foreseen. Asked once the key of the closure is known.
pub type Foreseen<'a> = Box<dyn FnOnce() -> Option<ForeseenImage> + 'a>;

impl ForeseenImage {
    /// Open the image of the closure that `expected` names, if the store has a sound one, and
    /// those of its worlds. `ahead` is what reads the tables that take longest.
    pub fn open(
        expected: Expected<'_>,
        options: &KVMap,
        limits: SourceOleanImportLimits,
        reuse: &ReuseVerified<'_>,
        ahead: Option<&Ahead>,
    ) -> Option<Self> {
        if limits.check.admission.policy != VerificationPolicy::Release {
            return None;
        }
        let key = expected.closure;
        let directory = reuse.store.base_image_directory()?;
        let origin = Engine::from_environment(Environment::new());
        let worlds = world_store(directory, key, reuse.checker, limits);
        let (import, worlds) = std::thread::scope(|scope| {
            let readers: Vec<_> = expected
                .worlds
                .iter()
                .map(|world| scope.spawn(|| worlds.open(*world, expected.admission, &origin).ok()))
                .collect();
            let import = Sealed {
                path: &image_file(directory, key),
                key,
                checker: reuse.checker,
                store: reuse.store,
                options,
                limits,
            }
            .open(&origin);
            let worlds: Vec<World> = readers
                .into_iter()
                .filter_map(|reader| reader.join().ok()?)
                .collect();
            (import, worlds)
        });
        let (import, record) = import?;
        let validated = Validated::of(&worlds, import.engine.environment());
        let views: Vec<_> = validated
            .iter()
            .map(|of| View {
                environment: &of.result,
                compiled_in: &of.implementation,
            })
            .collect();
        let tables = Tables::read_with(import.engine.environment(), &views, ahead);
        Some(Self {
            key,
            checker: reuse.checker,
            limits,
            import,
            record,
            opened: Opened { worlds, validated },
            tables,
        })
    }

    /// The import, for a caller whose own closure has this key. The options are part of the key.
    fn confirm(
        self,
        key: ImportClosureKey,
        checker: CheckerIdentity,
        limits: &SourceOleanImportLimits,
    ) -> Option<(SourceOleanImport, RecordLookup, Opened)> {
        let same = self.key == key
            && self.checker == checker
            && super::base_image_cache::same_bounds(&self.limits, limits);
        same.then(|| {
            self.tables.install();
            (self.import, self.record, self.opened)
        })
    }
}

fn world_store(
    directory: &std::path::Path,
    closure: ImportClosureKey,
    checker: CheckerIdentity,
    limits: SourceOleanImportLimits,
) -> WorldStore {
    WorldStore {
        directory: directory.to_path_buf(),
        closure,
        checker,
        limits,
    }
}

impl SourceOleanImport {
    /// An import from an image can be used only with every world that `program` asks for: it does
    /// not hold what another would be made of. `opened` are worlds that are there already.
    fn with_worlds(
        mut self,
        program: Option<&SourceProgram<'_>>,
        store: WorldStore,
        opened: &Opened,
    ) -> Option<Self> {
        let Some(program) = program else {
            return Some(self);
        };
        let needed = self.contexts.worlds_for(program)?;
        let admission = program.limits.source.admission;
        self.contexts.worlds = Some(Worlds::open(store, &needed, admission, opened)?);
        Some(self)
    }

    /// The worlds that the files of this import ask for, for [`Expected`]. The next run finds
    /// them sealed even if this one still has to make them.
    pub fn world_keys(&self) -> &[WorldKey] {
        self.contexts.worlds.as_ref().map_or(&[], Worlds::keys)
    }
}

/// Where the closure with this key may lie sealed, and what is asked of it.
#[derive(Clone, Copy)]
struct Sealed<'a> {
    /// Its own image.
    path: &'a std::path::Path,
    key: ImportClosureKey,
    checker: CheckerIdentity,
    store: &'a dyn ImportReuseStore,
    options: &'a KVMap,
    limits: SourceOleanImportLimits,
}

impl Sealed<'_> {
    /// The sealed modules, which only a store with a directory has.
    fn shelf(&self) -> Option<Shelf<'_>> {
        Some(Shelf {
            directory: self.store.base_image_directory()?,
            checker: self.checker,
            options: self.options,
            limits: &self.limits,
        })
    }

    /// The import from its own image, or from the modules it was put together from before.
    fn open(&self, origin: &Engine) -> Option<(SourceOleanImport, RecordLookup)> {
        if self.path.is_file() {
            let import = super::base_image_cache::try_open_sealed_base_image(
                origin,
                self.path,
                self.key,
                self.checker,
                &self.limits,
                self.options,
                || self.store.load(self.key),
            );
            if let Ok(Some(import)) = import {
                return Some((import, RecordLookup::Hit));
            }
        }
        self.with_record(self.shelf()?.open(self.key, origin).ok()?)
    }

    /// The import put together from these modules, which are all those of the closure.
    fn compose(
        &self,
        origin: &Engine,
        modules: &[ModuleDigests<'_>],
        imports: &[&[Name]],
        roots: &[Name],
    ) -> Option<(SourceOleanImport, RecordLookup)> {
        let import = (self.shelf()?).find(self.key, modules, imports, roots, origin);
        self.with_record(import.ok()?)
    }

    /// An import that was put together does not need the record of its closure. If there is one,
    /// they agree.
    fn with_record(&self, import: SourceOleanImport) -> Option<(SourceOleanImport, RecordLookup)> {
        let record = match self.store.load(self.key) {
            Ok(Some(record)) => ImportReuseRecord::parse(&record).ok()?,
            Ok(None) => return Some((import, RecordLookup::Absent)),
            Err(reason) => return Some((import, RecordLookup::Unreadable(reason))),
        };
        let same = record.key == self.key.0
            && record.checker == self.checker.digest()
            && record.base_root == import.checked.base_logical_root.0
            && record.declaration_root == import.checked.result_logical_root.0
            && record.result_root == import.result_logical_root.0;
        same.then_some((import, RecordLookup::Hit))
    }
}

/// The modules of a closure and what each imports, for one who asks.
type Parts<'a> = &'a dyn Fn(&mut dyn FnMut(&[ModuleDigests<'_>], &[&[Name]]));

/// A [`Sealed`] closure, all that it is made of, and what it is for.
struct SealedImage<'a> {
    sealed: Sealed<'a>,
    parts: Parts<'a>,
    roots: &'a [Name],
    program: Option<&'a SourceProgram<'a>>,
}

/// What a [`SealedImage`] turned out to be.
enum Opening {
    Import(Box<SourceOleanImport>, RecordLookup),
    /// It is sound, but the program asks for a world that nobody has made yet.
    LacksWorlds,
    Unusable,
}

impl SealedImage<'_> {
    /// Open it for `origin`, or take it from `foreseen` if that is the same image.
    fn open(&self, origin: &Engine, foreseen: Option<Foreseen<'_>>) -> Opening {
        let sealed = &self.sealed;
        // Only a store with a directory has worlds.
        let directory = sealed.store.base_image_directory();
        let with_worlds = |import: SourceOleanImport, opened: &Opened| match directory {
            Some(directory) => {
                let store = world_store(directory, sealed.key, sealed.checker, sealed.limits);
                import.with_worlds(self.program, store, opened)
            }
            None => self.program.is_none().then_some(import),
        };
        if directory.is_some()
            && let Some(image) = foreseen.and_then(|image| image())
            && let Some((import, record, opened)) =
                image.confirm(sealed.key, sealed.checker, &sealed.limits)
            && let Some(import) = with_worlds(import, &opened)
        {
            return Opening::Import(Box::new(import), record);
        }
        let mut import = sealed.open(origin);
        if import.is_none() && directory.is_some() {
            (self.parts)(&mut |modules, imports| {
                import = sealed.compose(origin, modules, imports, self.roots);
            });
        }
        let Some((import, record)) = import else {
            return Opening::Unusable;
        };
        match with_worlds(import, &Opened::default()) {
            Some(import) => Opening::Import(Box::new(import), record),
            None => Opening::LacksWorlds,
        }
    }
}

/// Probe a directory-backed image before ordinary discovery. Only complete
/// private consumers on an empty origin can keep this receipt. A miss makes
/// no admission decision. The caller must still verify every registration
/// against the installed partition and recapture user code if selected.
pub fn try_discover_complete_image(
    closure: DigestedClosure<'_>,
    posture: ImportPostureRequest<'_>,
) -> Option<(
    SourceOleanImport,
    ImportPostureReport,
    super::imported::ExtensionCandidates,
)> {
    let ImportPostureRequest::ReuseVerified(reuse) = posture else {
        return None;
    };
    let DigestedClosure {
        modules,
        imports,
        roots,
        options,
        limits,
        program: _,
    } = closure;
    if limits.check.admission.policy != VerificationPolicy::Release
        || modules.is_empty()
        || roots.is_empty()
        || roots.len() > limits.max_roots
    {
        return None;
    }
    let directory = reuse.store.base_image_directory()?;
    let key = ImportClosureKey::of_digests(modules, roots, options, reuse.checker);
    let origin = Engine::from_environment(Environment::new());
    let sealed = Sealed {
        path: &image_file(directory, key),
        key,
        checker: reuse.checker,
        store: reuse.store,
        options,
        limits,
    };
    let (import, record) =
        (sealed.open(&origin)).or_else(|| sealed.compose(&origin, modules, imports, roots))?;
    if import.modules.len() != modules.len() {
        return None;
    }
    let candidates = import.image_candidates(limits).ok()?;
    let report = image_report(key, record, modules.len());
    Some((import, report, candidates))
}

impl Engine {
    /// [`Engine::import_olean_modules_for_source_with_cancel`] under an explicit posture:
    /// [`Admitted::import_olean_modules_with_posture`] on this engine, with `fln`'s
    /// metadata activation as its host.
    ///
    /// `Recheck` is exactly the council import and never touches a store.
    /// `ReuseVerified` looks the closure up by [`ImportClosureKey`]; a found record is
    /// re-proved (rebuilt by the D6 carve-out in `fln_admission::reuse`) and used only if
    /// every root matches; anything else runs the council and records its admission.
    pub fn import_olean_modules_with_posture(
        &self,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: SourceOleanImportLimits,
        posture: ImportPostureRequest<'_>,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> ImportResult<Outcome<(SourceOleanImport, ImportPostureReport)>> {
        let closure = ImportClosure {
            modules,
            roots,
            options,
            limits,
            program: None,
        };
        self.import_olean_closure(closure, posture, None, cancellation)
    }

    /// The import of a closure whose image is sealed, by the digests of its parts alone.
    ///
    /// `None` says only that it cannot be had this way. [`Engine::import_olean_closure`] on the
    /// parts then decides, and digests for itself the bytes that it admits.
    pub fn import_sealed_closure(
        &self,
        closure: DigestedClosure<'_>,
        posture: &ImportPostureRequest<'_>,
        foreseen: Option<Foreseen<'_>>,
    ) -> Option<(SourceOleanImport, ImportPostureReport)> {
        let ImportPostureRequest::ReuseVerified(reuse) = posture else {
            return None;
        };
        let DigestedClosure {
            modules,
            imports,
            roots,
            options,
            limits,
            program,
        } = closure;
        let directory = reuse.store.base_image_directory()?;
        if !self.may_use_a_sealed_image(roots, &limits) {
            return None;
        }
        let key = ImportClosureKey::of_digests(modules, roots, options, reuse.checker);
        let image = SealedImage {
            sealed: Sealed {
                path: &image_file(directory, key),
                key,
                checker: reuse.checker,
                store: reuse.store,
                options,
                limits,
            },
            parts: &|with| with(modules, imports),
            roots,
            program: program.as_ref(),
        };
        match image.open(self, foreseen) {
            Opening::Import(import, record) => {
                Some((*import, image_report(key, record, modules.len())))
            }
            Opening::LacksWorlds | Opening::Unusable => None,
        }
    }

    /// A sealed image replaces the whole environment. Only use or publish one on the empty base
    /// required by `rebuild_reused_olean_set`.
    fn may_use_a_sealed_image(&self, roots: &[Name], limits: &SourceOleanImportLimits) -> bool {
        limits.check.admission.policy == VerificationPolicy::Release
            && self.environment().is_empty()
            && self.imported_modules().is_empty()
            && !roots.is_empty()
            && roots.len() <= limits.max_roots
    }

    /// [`Engine::import_olean_modules_with_posture`] for a caller that may have foreseen the
    /// image this import uses ([`ForeseenImage`]). The result does not depend on that.
    pub fn import_olean_closure(
        &self,
        closure: ImportClosure<'_>,
        posture: ImportPostureRequest<'_>,
        foreseen: Option<Foreseen<'_>>,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> ImportResult<Outcome<(SourceOleanImport, ImportPostureReport)>> {
        let ImportClosure {
            modules,
            roots,
            options,
            limits,
            program,
        } = closure;
        let prepare = || SourceImportHost::prepare(self, modules, roots, limits, cancellation);
        let mut prepared = None;
        let mut digests = Vec::new();
        let base_image = match &posture {
            ImportPostureRequest::ReuseVerified(reuse)
                if self.may_use_a_sealed_image(roots, &limits) =>
            {
                // A custom path lookup can observe the key or access the
                // store. Validate the input before giving it that opportunity.
                let directory = reuse.store.base_image_directory();
                if directory.is_none() {
                    prepared = Some(match prepare()?.non_answer_for() {
                        Ok(stopped) => return Ok(stopped),
                        Err(host) => host,
                    });
                }
                digests = ModuleDigests::of(modules);
                let key = ImportClosureKey::of_digests(&digests, roots, options, reuse.checker);
                let path = match directory {
                    Some(dir) => Some(image_file(dir, key)),
                    None => reuse.store.base_image_path(key),
                };
                path.map(|path| (path, key, reuse.checker, reuse.store))
            }
            _ => None,
        };
        // Fast path: when a cryptographically sealed `fln.baseimg/1` exists for
        // this exact byte-identical closure (`key`) and `cancellation` is None,
        // verify the image's BLAKE3 seal and monotone `SealedImportLimits`
        // BEFORE consulting `store.load(key)`. If any limit in `limits` is
        // tighter than what succeeded at publish time, `try_open_sealed_base_image`
        // returns `Ok(None)` with zero store calls so `SourceImportHost::prepare`
        // below observes and enforces the exact limit.
        let mut sealed = false;
        if cancellation.is_none()
            && let Some((path, key, checker, store)) = &base_image
        {
            let image = SealedImage {
                sealed: Sealed {
                    path,
                    key: *key,
                    checker: *checker,
                    store: *store,
                    options,
                    limits,
                },
                // Who imports what is read only if the closure as a whole is not sealed.
                parts: &|with| {
                    let decode = limits.check.decode;
                    let imports: Result<Vec<_>, _> = modules
                        .iter()
                        .map(|module| olean_module_imports(module.artifact, decode))
                        .collect();
                    if let Ok(imports) = imports {
                        let imports: Vec<_> = imports.iter().map(Vec::as_slice).collect();
                        with(&digests, &imports);
                    }
                },
                roots,
                program: program.as_ref(),
            };
            match image.open(self, foreseen) {
                Opening::Import(import, record) => {
                    let report = image_report(*key, record, modules.len());
                    return Ok(Outcome::Complete((*import, report)));
                }
                // The parts of its imports are needed to make the world, so everything else is
                // done again too.
                Opening::LacksWorlds => sealed = true,
                Opening::Unusable => {}
            }
        }
        // A custom store already paid for preflight. All other misses still
        // have to finish it before the first record lookup.
        let mut host = match prepared {
            Some(host) => host,
            None => match prepare()?.non_answer_for() {
                Ok(stopped) => return Ok(stopped),
                Err(host) => host,
            },
        };
        if matches!(
            &posture,
            ImportPostureRequest::Recheck | ImportPostureRequest::ReuseUnavailable(_)
        ) {
            host.release_prepared();
        }
        let mut outcome = self.admitted().import_olean_modules_with_posture(
            &host,
            modules,
            roots,
            options,
            limits.council_limits(),
            posture,
            cancellation,
        )?;
        if let (Outcome::Complete((import, report)), Some((path, key, checker, store))) =
            (&mut outcome, base_image)
            && (report.record == RecordLookup::Hit || report.record_write == RecordWrite::Stored)
        {
            // Module by module if that is possible. Other imports can then use them too.
            let in_modules = || {
                let shelf = Shelf {
                    directory: store.base_image_directory()?,
                    checker,
                    options,
                    limits: &limits,
                };
                (shelf.publish(key, store, modules, roots, import)).ok()
            };
            if !sealed && in_modules().is_none() {
                let _ = super::base_image_cache::try_publish_sealed_base_image(
                    &path, key, checker, &limits, import,
                );
            }
            // The worlds of these files are made when they are run, and kept then. If they are
            // too many for that, each is still made only once in this run.
            if let Some(directory) = store.base_image_directory()
                && let Some(program) = &program
            {
                let needed = import.contexts.worlds_for(program).unwrap_or_default();
                let store = world_store(directory, key, checker, limits);
                import.contexts.worlds = Some(Worlds::to_be_made(store, &needed));
            }
        }
        Ok(outcome)
    }
}

/// The checked set `record` re-proves for `modules`, for tests elsewhere in the crate
/// that need a second copy of a council-admitted closure without a second council.
#[cfg(test)]
impl Engine {
    pub(super) fn rebuild_for_test(
        &self,
        modules: &[OleanModuleInput<'_>],
        record: &ImportReuseRecord,
    ) -> Option<CheckedOleanSet> {
        match self.admitted().rebuild_reused_olean_set(
            modules,
            &KVMap::new(),
            super::imported::tests::limits(1).check,
            OleanFrontierJobs::SERIAL,
            record,
            None,
        ) {
            Outcome::Complete(Ok(checked)) => {
                Some(checked.map_engine(|engine| self.with_admitted(engine)))
            }
            _ => None,
        }
    }

    /// [`Admitted::compose_recorded_modules_with`] on this engine, for the scheduler
    /// tests: their councils run real admissions on the `Engine` a module's context
    /// converts to, exactly as before the scheduler moved.
    fn compose_recorded_modules_with(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: SourceOleanImportLimits,
        reuse: &ReuseVerified<'_>,
        cancellation: Option<&dyn CancellationProbe>,
        council: &(
             impl Fn(&Name, &Engine, DecodedOlean) -> Result<Outcome<CheckedOlean>, OleanCheckError>
             + Sync
         ),
    ) -> Result<Outcome<Option<ComposedModules<Engine>>>, OleanCheckError> {
        self.admitted()
            .compose_recorded_modules_with(
                modules,
                options,
                limits.council_limits(),
                reuse,
                cancellation,
                &|name: &Name, context: &Admitted, decoded: DecodedOlean| {
                    council(name, &self.with_admitted(context.clone()), decoded).map(|outcome| {
                        outcome
                            .map_complete(|checked| checked.map_engine(|engine| engine.admitted()))
                    })
                },
            )
            .map(|outcome| {
                outcome.map_complete(|composed| {
                    composed
                        .map(|composed| composed.map_engine(|engine| self.with_admitted(engine)))
                })
            })
    }

    /// [`Admitted::reuse_recorded_closure`] on this engine, with `fln`'s activation.
    #[allow(clippy::too_many_arguments)]
    fn reuse_recorded_closure(
        &self,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: SourceOleanImportLimits,
        key: ImportClosureKey,
        checker: CheckerIdentity,
        record: &ImportReuseRecord,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> ImportResult<Outcome<ImportReuse>> {
        self.admitted().reuse_recorded_closure(
            &SourceImportHost::new(self, limits),
            modules,
            roots,
            options,
            limits.council_limits(),
            key,
            checker,
            record,
            cancellation,
        )
    }
}

// What the tests below and in `composed_tests` reach of the moved posture.
#[cfg(test)]
use fln_admission::reuse::{
    ComposedModules, MODULE_RECORD_PREFIX, ModuleReuseRecord, RECORD_SCHEMA, RecordedModule,
    module_reuse_key, seal,
};
#[cfg(test)]
use fln_hash::domain::Domain;
#[cfg(test)]
use std::collections::BTreeMap;

#[cfg(test)]
mod composed_tests;

#[cfg(test)]
pub(super) mod tests {
    use super::super::base_image_cache::{publish_image_of, worlds::HOST};
    use super::super::imported::tests::{closure, inputs, limits, n, on_import_stack, pinned_lib};
    use super::*;
    use std::sync::Mutex;

    /// Records held in memory under the same byte contract as any other store.
    #[derive(Default)]
    pub(super) struct Memory(pub(super) Mutex<BTreeMap<ImportClosureKey, Vec<u8>>>);
    impl ImportReuseStore for Memory {
        fn load(&self, key: ImportClosureKey) -> std::result::Result<Option<Vec<u8>>, String> {
            Ok(self.0.lock().expect("store lock").get(&key).cloned())
        }
        fn save(&self, key: ImportClosureKey, bytes: &[u8]) -> std::result::Result<(), String> {
            self.0
                .lock()
                .expect("store lock")
                .insert(key, bytes.to_vec());
            Ok(())
        }
    }

    pub(in crate::source_check::modules) fn identity(name: &str) -> CheckerIdentity {
        CheckerIdentity::of_executable(name.as_bytes())
    }

    pub(in crate::source_check::modules) fn import_with(
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        posture: ImportPostureRequest<'_>,
    ) -> (SourceOleanImport, ImportPostureReport) {
        Engine::from_environment(Environment::new())
            .import_olean_modules_with_posture(
                modules,
                roots,
                &KVMap::new(),
                limits(1),
                posture,
                None,
            )
            .expect("the pinned closure imports")
            .into_complete()
            .expect("the pinned closure imports completely")
    }

    pub(in crate::source_check::modules) fn reuse<'a>(
        checker: CheckerIdentity,
        store: &'a dyn ImportReuseStore,
    ) -> ImportPostureRequest<'a> {
        ImportPostureRequest::ReuseVerified(ReuseVerified { checker, store })
    }

    /// The decoded declarations of one module's parts.
    fn declarations(
        name: &Name,
        parts: &[Vec<u8>; 3],
    ) -> std::result::Result<Vec<ConstantInfo>, OleanCheckError> {
        let [exported, server, private] = parts;
        crate::decode_olean_module_input(
            &OleanModuleInput {
                name,
                artifact: exported,
                server_artifact: (!server.is_empty()).then_some(server.as_slice()),
                private_artifact: (!private.is_empty()).then_some(private.as_slice()),
            },
            limits(1).check,
        )
        .map(|decoded| decoded.constants)
    }

    /// Change the last byte of the only occurrence of `word` in part `part`.
    fn flip(parts: &mut [Vec<u8>; 3], part: usize, word: &[u8]) {
        let bytes = &mut parts[part];
        let hits: Vec<usize> = bytes
            .windows(word.len())
            .enumerate()
            .filter(|(_, window)| *window == word)
            .map(|(at, _)| at)
            .collect();
        assert_eq!(hits.len(), 1, "{word:?} must occur once in part {part}");
        let last = hits[0] + word.len() - 1;
        bytes[last] = if bytes[last] == b'z' { b'y' } else { b'z' };
    }

    /// Everything the council's checked set and the reused one must share. The fields
    /// that differ are stated, not skipped: the council retains its independent-checker
    /// projection of every admitted declaration, the rebuild retains none; and the
    /// council's decode carries the checker's own reading of each artifact, which the
    /// rebuild never consults and so never makes.
    fn assert_same_closure(council: &SourceOleanImport, reused: &SourceOleanImport) {
        let (left, right) = (&council.checked, &reused.checked);
        assert!(
            left.engine.environment == right.engine.environment,
            "environments"
        );
        assert_eq!(left.engine.imported_modules, right.engine.imported_modules);
        assert!(left.engine.imported_environment == right.engine.imported_environment);
        assert_eq!(
            left.engine.imported_module_dependencies,
            right.engine.imported_module_dependencies
        );
        assert_eq!(left.engine.options, right.engine.options);
        assert_eq!(left.engine.epoch, right.engine.epoch);
        assert_eq!(left.base_logical_root, right.base_logical_root);
        assert_eq!(left.result_logical_root, right.result_logical_root);
        assert_eq!(left.modules.len(), right.modules.len());
        for (left, right) in left.modules.iter().zip(&right.modules) {
            assert_eq!(left.name, right.name);
            assert!(
                matches!(left.decoded.independent, crate::IndependentReading::Read(_)),
                "the council read every artifact itself"
            );
            assert!(
                matches!(
                    right.decoded.independent,
                    crate::IndependentReading::Unread(_)
                ),
                "the rebuild makes no checker reading"
            );
            let mut council_decode = left.decoded.clone();
            council_decode.independent = right.decoded.independent.clone();
            assert!(council_decode == right.decoded, "decoded artifacts");
            assert_eq!(left.base_logical_root, right.base_logical_root);
            assert_eq!(left.result_logical_root, right.result_logical_root);
            assert_eq!(left.declarations, right.declarations, "checker rows");
        }
        assert!(left.engine.checker_environment.is_some());
        assert!(right.engine.checker_environment.is_none());
        assert!(
            council.engine.environment == reused.engine.environment,
            "metadata engines"
        );
        assert_eq!(council.result_logical_root, reused.result_logical_root);
        assert_eq!(council.modules, reused.modules, "metadata reports");
    }

    /// The positive half: a multi-module closure admitted once is rebuilt from its
    /// record into the same closure, says so, and checks source to the same roots.
    #[test]
    fn a_recorded_closure_is_rebuilt_into_the_council_closure_and_says_so() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        let roots = ["Init.Data.Cast", "Init.Data.Option.Coe", "Init.Data.Zero"];
        let closure = closure(&lib, &roots);
        let modules = inputs(&closure);
        let roots: Vec<Name> = roots.iter().map(|root| n(root)).collect();
        on_import_stack(|| {
            let store = Memory::default();
            let checker = identity("checker A");
            let (council, first) = import_with(&modules, &roots, reuse(checker, &store));
            assert_eq!(first.posture, ImportPosture::ReuseVerified);
            assert_eq!(first.admission, ImportAdmission::Council);
            assert_eq!(first.record, RecordLookup::Absent);
            assert_eq!(first.record_write, RecordWrite::Stored);
            let (reused, second) = import_with(&modules, &roots, reuse(checker, &store));
            assert_eq!(second.admission, ImportAdmission::Reused);
            assert_eq!(second.record, RecordLookup::Hit);
            assert_eq!(second.record_write, RecordWrite::NotAttempted);
            assert_eq!(first.key, second.key);
            assert_same_closure(&council, &reused);

            let main = n("Main");
            let source =
                b"prelude\nimport Init.Data.Cast\ntheorem keep (P : Prop) (h : P) : P := h\n";
            let check = |receipt: &SourceOleanImport| {
                receipt
                    .check_source_modules(
                        &[SourceModuleInput {
                            name: &main,
                            source,
                        }],
                        &main,
                        &KVMap::new(),
                        super::super::SourceModuleCheckLimits::new(SourceCheckLimits::new(
                            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
                        )),
                        None,
                    )
                    .expect("source checks against the receipt")
                    .into_complete()
                    .expect("source checks completely")
            };
            let (council, reused) = (check(&council), check(&reused));
            assert_eq!(council.checked.theorems, 1);
            assert_eq!(council.checked.theorems, reused.checked.theorems);
            assert_eq!(
                council.checked.base_logical_root,
                reused.checked.base_logical_root
            );
            assert_eq!(
                council.checked.result_logical_root,
                reused.checked.result_logical_root
            );
            assert!(council.checked.engine.environment == reused.checked.engine.environment);
        });
    }

    /// `recheck` is the council import and says so. A `Recheck` request carries no
    /// store, so there is nothing it could consult; the report must not claim one.
    #[test]
    fn recheck_is_the_council_import_and_reports_no_record() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        let closure = closure(&lib, &["Init.Prelude"]);
        let modules = inputs(&closure);
        let roots = [n("Init.Prelude")];
        on_import_stack(|| {
            let (_, report) = import_with(&modules, &roots, ImportPostureRequest::Recheck);
            assert_eq!(report.posture, ImportPosture::Recheck);
            assert_eq!(report.admission, ImportAdmission::Council);
            assert_eq!(report.record, RecordLookup::NotConsulted);
            assert_eq!(report.record_write, RecordWrite::NotAttempted);
            assert_eq!(report.key, None);
        });
    }

    /// The planted negatives, on the real Prelude.
    ///
    /// 1. One changed byte in a docstring (the `.server` part): the declarations are
    ///    unchanged, so only the KEY can catch it, and it does: the record is not found
    ///    and the council admits again.
    /// 2. A record of another checker identity, planted under this identity's key, is
    ///    refused as such and the council admits again.
    /// 3. A record with one wrong root is refused at that root, while the genuine record
    ///    over the same bytes still re-proves.
    #[test]
    fn changed_bytes_other_checkers_and_forged_records_are_refused() {
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        let prelude = n("Init.Prelude");
        let roots = [prelude.clone()];
        let original = closure(&lib, &["Init.Prelude"]);
        assert_eq!(original.len(), 1);
        let unchanged = declarations(&prelude, &original[0].1).expect("Prelude decodes");

        let mut docstring = original.clone();
        flip(&mut docstring[0].1, 1, b"The identity function");
        assert!(
            declarations(&prelude, &docstring[0].1).expect("still decodes") == unchanged,
            "the docstring flip must leave every declaration as it was"
        );

        on_import_stack(|| {
            let store = Memory::default();
            let checker = identity("checker A");
            let modules = inputs(&original);
            let (_, stored) = import_with(&modules, &roots, reuse(checker, &store));
            assert_eq!(stored.record_write, RecordWrite::Stored);
            let key = stored.key.expect("reuse-verified computes a key");
            let record_bytes = store.load(key).unwrap().expect("the record was stored");
            let record = ImportReuseRecord::parse(&record_bytes).expect("the record parses");

            // 1. A docstring byte: another key, so the council admits again.
            let (_, changed) = import_with(&inputs(&docstring), &roots, reuse(checker, &store));
            assert_ne!(changed.key, Some(key));
            assert_eq!(changed.record, RecordLookup::Absent);
            assert_eq!(changed.admission, ImportAdmission::Council);

            // 2. Another checker identity's record under this identity's key.
            let other = identity("checker B");
            let other_key = ImportClosureKey::compute(&modules, &roots, &KVMap::new(), other);
            assert_ne!(other_key, key, "the identity is part of the key");
            store.save(other_key, &record_bytes).unwrap();
            let (_, refused) = import_with(&modules, &roots, reuse(other, &store));
            assert_eq!(
                refused.record,
                RecordLookup::Refused(ImportReuseRefusal::CheckerIdentity)
            );
            assert_eq!(refused.admission, ImportAdmission::Council);
            assert_eq!(refused.record_write, RecordWrite::Stored);

            let base = Engine::from_environment(Environment::new());
            // 3. The genuine bytes with one wrong root: refused at that root.
            let wrong = record
                .clone()
                .with_declaration_root(fln_hash::domain::hash(Domain::CacheKey, b"planted"));
            let verdict = base
                .reuse_recorded_closure(
                    &modules,
                    &roots,
                    &KVMap::new(),
                    limits(1),
                    key,
                    checker,
                    &wrong,
                    None,
                )
                .expect("a refusal is not an import error")
                .into_complete()
                .expect("the re-proof answers");
            assert!(
                matches!(
                    verdict,
                    ImportReuse::Refused(ImportReuseRefusal::Root {
                        at: "declarations",
                        module: None
                    })
                ),
                "{verdict:?}"
            );
            // The genuine record still re-proves: the refusals above are about the
            // planted differences, not about a rebuild that never succeeds.
            assert!(matches!(
                base.reuse_recorded_closure(
                    &modules,
                    &roots,
                    &KVMap::new(),
                    limits(1),
                    key,
                    checker,
                    &record,
                    None,
                )
                .expect("the genuine record re-proves")
                .into_complete()
                .expect("the re-proof answers"),
                ImportReuse::Reused(_)
            ));
        });
    }

    /// One `.olean` for module `Lib`, written by this toolchain from `source`.
    fn built_lib(source: &str) -> Vec<u8> {
        let lib = n("Lib");
        let built = Engine::builder()
            .build_empty()
            .compile_source_modules(
                &[SourceModuleInput {
                    name: &lib,
                    source: source.as_bytes(),
                }],
                &lib,
                &KVMap::new(),
                super::super::SourceModuleCheckLimits::new(SourceCheckLimits::new(
                    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
                )),
                OleanWriteBudget::default(),
            )
            .expect("Lib builds")
            .into_complete()
            .expect("Lib builds completely");
        assert_eq!(built.artifacts.len(), 1);
        built.artifacts[0].bytes.clone()
    }

    /// The three parts of a `module` file that imports nothing.
    fn built_module(name: &Name, source: &str) -> [Vec<u8>; 3] {
        let built = Engine::builder()
            .build_empty()
            .compile_source_modules(
                &[SourceModuleInput {
                    name,
                    source: source.as_bytes(),
                }],
                name,
                &KVMap::new(),
                source_bounds(),
                OleanWriteBudget::default(),
            )
            .expect("the module builds")
            .into_complete()
            .expect("the module builds completely");
        let artifact = &built.artifacts[0];
        let companions = artifact.companions.as_ref().expect("three parts");
        [
            artifact.bytes.clone(),
            companions.server.clone(),
            companions.private.clone(),
        ]
    }

    fn source_bounds() -> super::super::SourceModuleCheckLimits {
        super::super::SourceModuleCheckLimits::new(SourceCheckLimits::new(
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        ))
    }

    /// The images lie in one known directory.
    pub(in crate::source_check::modules) struct Directory(Images);
    impl Directory {
        pub(in crate::source_check::modules) fn new() -> Self {
            Self(Images::new())
        }
    }
    impl ImportReuseStore for Directory {
        fn base_image_directory(&self) -> Option<&std::path::Path> {
            Some(self.0.dir.path())
        }
        fn load(&self, key: ImportClosureKey) -> Result<Option<Vec<u8>>, String> {
            self.0.load(key)
        }
        fn save(&self, key: ImportClosureKey, bytes: &[u8]) -> Result<(), String> {
            self.0.save(key, bytes)
        }
    }

    /// Whether an import came from an image, and how many worlds it has.
    fn sealed(import: &SourceOleanImport) -> (bool, usize) {
        (
            import.engine.environment().has_base_layer(),
            import.contexts.worlds.as_ref().map_or(0, Worlds::ready),
        )
    }

    pub(super) struct Images {
        records: Memory,
        dir: fln_core::scratch::ScratchRoot,
    }

    impl Images {
        pub(super) fn new() -> Self {
            Self {
                records: Memory::default(),
                dir: fln_core::scratch::ScratchRoot::suite("base-images").unwrap(),
            }
        }
    }

    impl ImportReuseStore for Images {
        fn base_image_path(&self, key: ImportClosureKey) -> Option<std::path::PathBuf> {
            Some(self.dir.join(format!("{}.baseimg", key.to_hex())))
        }

        fn load(&self, key: ImportClosureKey) -> Result<Option<Vec<u8>>, String> {
            self.records.load(key)
        }

        fn save(&self, key: ImportClosureKey, bytes: &[u8]) -> Result<(), String> {
            self.records.save(key, bytes)
        }
    }

    #[test]
    fn a_sealed_image_cannot_replace_the_callers_existing_environment() {
        on_import_stack(|| {
            let store = Images::new();
            let checker = identity("base image");
            let roots = [n("Lib")];
            let data = built_lib("prelude\nnoncomputable def Lib.v (P : Prop) := P\n");
            let previous = built_lib("prelude\nnoncomputable def Other.w (P : Prop) := P\n");
            let input = OleanModuleInput {
                name: &roots[0],
                artifact: &data,
                server_artifact: None,
                private_artifact: None,
            };
            let modules = [input];
            let (_, cold) = import_with(&modules, &roots, reuse(checker, &store));
            assert_eq!(cold.record_write, RecordWrite::Stored);
            let (warm, hit) = import_with(&modules, &roots, reuse(checker, &store));
            assert_eq!(hit.admission, ImportAdmission::Reused);
            assert!(warm.engine.environment().has_base_layer());

            let base = warm.engine.environment();
            let paired = |public: &Environment, private: &Engine| {
                Engine::from_environment(base.clone())
                    .with_checked_runtime_imports(public.clone(), private)
                    .sealed_sorry_dependency(&n("Lib.v"))
            };
            assert_eq!(paired(base, &warm.engine), Some(false));
            assert_eq!(warm.engine.sealed_sorry_dependency(&n("Other.w")), None);

            let (prior, _) = import_with(
                &[OleanModuleInput {
                    artifact: &previous,
                    ..modules[0]
                }],
                &roots,
                ImportPostureRequest::Recheck,
            );
            let engine = Engine::from_environment(prior.engine.environment().clone());
            assert!(engine.environment().contains(&n("Other.w")));
            assert_eq!(paired(engine.environment(), &warm.engine), None);
            assert_eq!(paired(base, &engine), None);
            let (merged, report) = engine
                .import_olean_modules_with_posture(
                    &modules,
                    &roots,
                    &KVMap::new(),
                    limits(1),
                    reuse(checker, &store),
                    None,
                )
                .unwrap()
                .into_complete()
                .unwrap();
            assert!(merged.engine.environment().contains(&n("Other.w")));
            assert!(merged.engine.environment().contains(&n("Lib.v")));
            assert_eq!(
                report.record,
                RecordLookup::Refused(ImportReuseRefusal::NonEmptyBase)
            );
        });
    }

    /// What an image knows beside its declarations was worked out by this crate and those below
    /// it. An image that other code made is not read, and it is made anew.
    #[test]
    fn an_image_that_other_code_made_is_made_anew() {
        on_import_stack(|| {
            let store = Images::new();
            let checker = identity("host");
            let roots = [n("Lib")];
            let data = built_lib("prelude\nnoncomputable def Lib.v (P : Prop) := P\n");
            let modules = [OleanModuleInput {
                name: &roots[0],
                artifact: &data,
                server_artifact: None,
                private_artifact: None,
            }];
            let key = ImportClosureKey::compute(&modules, &roots, &KVMap::new(), checker);
            let path = store.base_image_path(key).unwrap();
            let import = || import_with(&modules, &roots, reuse(checker, &store)).0;
            let is_from_image =
                |import: &SourceOleanImport| import.engine.environment().has_base_layer();
            let cold = import();
            assert!(!is_from_image(&cold));
            assert!(is_from_image(&import()));
            for (host, is_read) in [("other code", false), (HOST, true)] {
                publish_image_of(host, &path, key, checker, &limits(1), &cold).unwrap();
                assert_eq!(is_from_image(&import()), is_read, "{host}");
                assert!(is_from_image(&import()), "{host}");
            }
        });
    }

    #[test]
    fn a_sealed_image_obeys_tighter_metadata_limits_without_consulting_the_store() {
        use std::cell::Cell;
        struct CountingImages {
            inner: Images,
            loads: Cell<usize>,
            fixed_directory: bool,
        }
        impl ImportReuseStore for CountingImages {
            fn base_image_directory(&self) -> Option<&std::path::Path> {
                self.fixed_directory.then_some(self.inner.dir.path())
            }
            fn base_image_path(&self, key: ImportClosureKey) -> Option<std::path::PathBuf> {
                assert!(!self.fixed_directory, "unexpected custom path lookup");
                self.inner.base_image_path(key)
            }
            fn load(&self, key: ImportClosureKey) -> Result<Option<Vec<u8>>, String> {
                self.loads.set(self.loads.get() + 1);
                self.inner.load(key)
            }
            fn save(&self, key: ImportClosureKey, bytes: &[u8]) -> Result<(), String> {
                self.inner.save(key, bytes)
            }
        }
        fn check_limits(fixed_directory: bool) {
            let store = CountingImages {
                inner: Images::new(),
                loads: Cell::new(0),
                fixed_directory,
            };
            let checker = identity("base image limits");
            let roots = [n("Lib")];
            let data = built_lib(
                "prelude\nnamespace SealedLimit\nend SealedLimit\nnoncomputable def Lib.v (P : Prop) := P\n",
            );
            let modules = [OleanModuleInput {
                name: &roots[0],
                artifact: &data,
                server_artifact: None,
                private_artifact: None,
            }];
            let (_, cold) = import_with(&modules, &roots, reuse(checker, &store));
            assert_eq!(cold.record_write, RecordWrite::Stored);

            // Warm hit with equal limits uses the sealed base layer.
            let (warm, hit) = import_with(&modules, &roots, reuse(checker, &store));
            assert_eq!(hit.admission, ImportAdmission::Reused);
            assert!(warm.engine.environment().has_base_layer());

            let digests = ModuleDigests::of(&modules);
            let discover = |bounds, posture| {
                let closure = DigestedClosure {
                    modules: &digests,
                    imports: &[&[]],
                    roots: &roots,
                    options: &KVMap::new(),
                    limits: bounds,
                    program: None,
                };
                try_discover_complete_image(closure, posture)
            };
            let image = discover(limits(1), reuse(checker, &store));
            assert_eq!(image.is_some(), fixed_directory);
            if let Some((receipt, report, candidates)) = image {
                assert!(candidates.is_empty());
                assert_eq!(report, hit);
                assert_eq!(receipt.result_logical_root, warm.result_logical_root);
                let owners = receipt.contexts.declaration_owners().collect::<Vec<_>>();
                assert!(owners.contains(&(&n("Lib.v"), &roots[0])));
            }

            // Tighter metadata limit MUST reject WITHOUT consulting store.load().
            store.loads.set(0);
            let mut tight = limits(1);
            tight.metadata.max_entries = 0;
            assert!(discover(tight, reuse(checker, &store)).is_none());
            assert!(discover(limits(1), ImportPostureRequest::Recheck).is_none());
            assert_eq!(store.loads.get(), 0);
            let err = Engine::builder()
                .build_empty()
                .import_olean_modules_with_posture(
                    &modules,
                    &roots,
                    &KVMap::new(),
                    tight,
                    reuse(checker, &store),
                    None,
                )
                .expect_err("tighter metadata budget must still refuse even with a sealed image");
            assert!(err.metadata_resource_exhausted(), "{err}");
            assert_eq!(
                store.loads.get(),
                0,
                "store.load must not be consulted when sealed-limit subsumption rejects"
            );

            // Adequate limits continue to hit the sealed base image cleanly.
            let (warm_again, hit_again) = import_with(&modules, &roots, reuse(checker, &store));
            assert_eq!(hit_again.admission, ImportAdmission::Reused);
            assert!(warm_again.engine.environment().has_base_layer());
        }
        on_import_stack(|| {
            check_limits(false);
            check_limits(true);
        });
    }

    /// An image opened ahead of time serves the closure it was opened for and no other, and an
    /// import that may not use an image does not even ask for it.
    #[test]
    fn a_foreseen_image_serves_only_its_own_closure() {
        use std::cell::Cell;
        /// The images lie in one known directory, and every record asked for is counted.
        struct Counting(Images, Cell<usize>);
        impl ImportReuseStore for Counting {
            fn base_image_directory(&self) -> Option<&std::path::Path> {
                Some(self.0.dir.path())
            }
            fn load(&self, key: ImportClosureKey) -> Result<Option<Vec<u8>>, String> {
                self.1.set(self.1.get() + 1);
                self.0.load(key)
            }
            fn save(&self, key: ImportClosureKey, bytes: &[u8]) -> Result<(), String> {
                self.0.save(key, bytes)
            }
        }
        on_import_stack(|| {
            let store = Counting(Images::new(), Cell::new(0));
            let checker = identity("foreseen");
            let (roots, options) = ([n("Lib")], KVMap::new());
            let ours = built_lib("prelude\nnoncomputable def Lib.v (P : Prop) := P\n");
            let other = built_lib("prelude\nnoncomputable def Lib.w (P : Prop) := P\n");
            let input = |artifact| {
                [OleanModuleInput {
                    name: &roots[0],
                    artifact,
                    server_artifact: None,
                    private_artifact: None,
                }]
            };
            for artifact in [&ours, &other] {
                let (_, cold) = import_with(&input(artifact), &roots, reuse(checker, &store));
                assert_eq!(cold.record_write, RecordWrite::Stored);
            }
            let (_, hit) = import_with(&input(&ours), &roots, reuse(checker, &store));
            assert_eq!(hit.admission, ImportAdmission::Reused);

            let key =
                |artifact| ImportClosureKey::compute(&input(artifact), &roots, &options, checker);
            let open = |key, bounds: SourceOleanImportLimits| {
                let reuse = ReuseVerified {
                    checker,
                    store: &store,
                };
                let expected = Expected {
                    closure: key,
                    worlds: &[],
                    admission: bounds.check.admission,
                };
                ForeseenImage::open(expected, &options, bounds, &reuse, None)
            };
            let mut tight = limits(1);
            tight.metadata.max_entries = 0;
            assert!(open(key(&ours), tight).is_none(), "beyond its bounds");
            let mut unknown = key(&ours);
            unknown.0.0[0] ^= 1;
            assert!(open(unknown, limits(1)).is_none(), "no such image");

            // Import `ours` into `engine`. How many records were read, and was the image asked for?
            let import = |engine: Engine, bounds, posture, image: Option<ForeseenImage>| {
                let (asked, before) = (Cell::new(false), store.1.get());
                let foreseen: Foreseen<'_> = Box::new(|| {
                    asked.set(true);
                    image
                });
                let closure = ImportClosure {
                    modules: &input(&ours),
                    roots: &roots,
                    options: &options,
                    limits: bounds,
                    program: None,
                };
                let result = engine
                    .import_olean_closure(closure, posture, Some(foreseen), None)
                    .map(|outcome| outcome.into_complete().expect("a whole import"));
                (result, store.1.get() - before, asked.get())
            };
            let empty = || Engine::from_environment(Environment::new());
            let is_ours = |import: &SourceOleanImport| {
                let env = import.engine.environment();
                assert!(env.contains(&n("Lib.v")) && !env.contains(&n("Lib.w")));
            };

            // The right image needs no further look at the store. The image of another closure,
            // or none at all, and the import opens its own.
            for (image, records) in [(Some(&ours), 0), (Some(&other), 1), (None, 1)] {
                let image = image.map(|artifact| open(key(artifact), limits(1)).expect("opens"));
                let (result, read, asked) =
                    import(empty(), limits(1), reuse(checker, &store), image);
                let (imported, report) = result.expect("imports");
                is_ours(&imported);
                assert_eq!((report, read, asked), (hit.clone(), records, true));
            }

            // Bounds of this import that are tighter than those of the open image still refuse.
            let image = open(key(&ours), limits(1));
            assert!(image.is_some());
            let (result, _, _) = import(empty(), tight, reuse(checker, &store), image);
            assert!(result.is_err_and(|error| error.metadata_resource_exhausted()));

            // `Recheck`, and a base that already holds something, have no use for an image.
            let previous = built_lib("prelude\nnoncomputable def Other.u (P : Prop) := P\n");
            let recheck = || ImportPostureRequest::Recheck;
            let (prior, _) = import_with(&input(&previous), &roots, recheck());
            let filled = Engine::from_environment(prior.engine.environment().clone());
            for (engine, posture) in [(empty(), recheck()), (filled, reuse(checker, &store))] {
                let image = open(key(&ours), limits(1));
                let (result, _, asked) = import(engine, limits(1), posture, image);
                let (imported, report) = result.expect("imports");
                is_ours(&imported);
                assert!(!asked);
                assert_eq!(report.admission, ImportAdmission::Council);
            }
        });
    }

    /// A closure whose image is sealed is imported by its digests alone, to the same result as by
    /// its bytes. Without that image there is no answer, and nobody is asked for a record.
    #[test]
    fn a_sealed_closure_is_found_by_its_digests() {
        use std::cell::Cell;
        struct Counting(Images, Cell<usize>);
        impl ImportReuseStore for Counting {
            fn base_image_directory(&self) -> Option<&std::path::Path> {
                Some(self.0.dir.path())
            }
            fn load(&self, key: ImportClosureKey) -> Result<Option<Vec<u8>>, String> {
                self.1.set(self.1.get() + 1);
                self.0.load(key)
            }
            fn save(&self, key: ImportClosureKey, bytes: &[u8]) -> Result<(), String> {
                self.0.save(key, bytes)
            }
        }
        on_import_stack(|| {
            let store = Counting(Images::new(), Cell::new(0));
            let checker = identity("digests");
            let (roots, options) = ([n("Lib")], KVMap::new());
            let ours = built_lib("prelude\nnoncomputable def Lib.v (P : Prop) := P\n");
            let other = built_lib("prelude\nnoncomputable def Lib.w (P : Prop) := P\n");
            let input = |artifact| {
                [OleanModuleInput {
                    name: &roots[0],
                    artifact,
                    server_artifact: None,
                    private_artifact: None,
                }]
            };
            let (council, _) = import_with(&input(&ours), &roots, reuse(checker, &store));
            let (_, hit) = import_with(&input(&ours), &roots, reuse(checker, &store));
            let find = |engine: &Engine, artifact, bounds, posture| {
                let modules = ModuleDigests::of(&input(artifact));
                let before = store.1.get();
                let closure = DigestedClosure {
                    modules: &modules,
                    imports: &[&[]],
                    roots: &roots,
                    options: &options,
                    limits: bounds,
                    program: None,
                };
                let found = engine.import_sealed_closure(closure, &posture, None);
                (found, store.1.get() - before)
            };
            let empty = Engine::from_environment(Environment::new());
            let (found, records) = find(&empty, &ours, limits(1), reuse(checker, &store));
            let (import, report) = found.expect("its image is there");
            assert_eq!((report, records), (hit, 1));
            assert_eq!(import.result_logical_root, council.result_logical_root);
            assert!(import.engine.environment().contains(&n("Lib.v")));

            let mut tight = limits(1);
            tight.metadata.max_entries = 0;
            let filled = Engine::from_environment(council.engine.environment().clone());
            let none = [
                find(&empty, &other, limits(1), reuse(checker, &store)),
                find(&empty, &ours, tight, reuse(checker, &store)),
                find(&empty, &ours, limits(1), ImportPostureRequest::Recheck),
                find(&filled, &ours, limits(1), reuse(checker, &store)),
                find(&empty, &ours, limits(1), reuse(identity("x"), &store)),
            ];
            for (case, (found, records)) in none.into_iter().enumerate() {
                assert!(found.is_none() && records == 0, "case {case}");
            }
        });
    }

    /// A `module` file gets what its imports export from a sealed world, once one was made of
    /// them, and sees there exactly what it sees without. No other file passes for that world.
    #[test]
    fn a_module_file_finds_its_worlds_sealed() {
        const LIB: &str = "module\nprelude\n\
            @[expose] public noncomputable def Lib.shown (P : Prop) : Prop := P\n\
            public noncomputable def Lib.hidden (P : Prop) : Prop := P\n\
            public theorem Lib.fact (P : Prop) (h : P) : P := h\n\
            public inductive Lib.Token where | one\n\
            @[expose] public def Lib.token : Lib.Token := Lib.Token.one\n";
        const SHOWN: &[u8] = b"module\nprelude\nimport Lib\n\
            theorem t (P : Prop) (h : P) : Lib.shown P := h\n";
        const HIDDEN: &[u8] = b"module\nprelude\nimport Lib\n\
            theorem t (P : Prop) (h : P) : Lib.hidden P := h\n";
        const ALL: &[u8] = b"module\nprelude\nimport all Lib\n\
            theorem t (P : Prop) (h : P) : Lib.hidden P := h\n";
        const RUNTIME: &[u8] = b"module\nprelude\nimport Lib\n\
            def x : Lib.Token := Lib.token\n";
        const COMPTIME: &[u8] = b"module\nprelude\nmeta import Lib\n\
            def x : Lib.Token := Lib.token\n";
        const PUBLIC: &[u8] = b"module\nprelude\nimport Lib\n\
            public axiom x : Lib.Token\n";
        on_import_stack(|| {
            let store = Directory(Images::new());
            let checker = identity("worlds");
            let (lib, main, options) = ([n("Lib")], n("Main"), KVMap::new());
            let bounds = source_bounds();
            let input = |name, source| SourceModuleInput { name, source };
            let [exported, server, private] = &built_module(&lib[0], LIB);
            let modules = [OleanModuleInput {
                name: &lib[0],
                artifact: exported,
                server_artifact: Some(server),
                private_artifact: Some(private),
            }];
            let import = |source, posture| {
                let program = [input(&main, source)];
                let closure = ImportClosure {
                    modules: &modules,
                    roots: &lib,
                    options: &options,
                    limits: limits(1),
                    program: Some(SourceProgram {
                        modules: &program,
                        targets: std::slice::from_ref(&main),
                        implicit_init: false,
                        limits: bounds,
                    }),
                };
                let imported = Engine::from_environment(Environment::new())
                    .import_olean_closure(closure, posture, None, None)
                    .expect("imports");
                imported.into_complete().expect("a whole import").0
            };
            // The root and the constants of the checked module, or why it is refused.
            let check = |import: &SourceOleanImport, source| {
                import
                    .check_source_modules(&[input(&main, source)], &main, &options, bounds, None)
                    .map(|outcome| {
                        let checked = outcome.into_complete().expect("a whole check").checked;
                        let constants: BTreeMap<Name, ConstantInfo> = checked
                            .engine
                            .environment()
                            .constants()
                            .map(|(name, info)| (name.clone(), info.clone()))
                            .collect();
                        (checked.engine.logical_root(&options), constants)
                    })
                    .map_err(|error| error.to_string())
            };
            let plain = |source| check(&import(source, ImportPostureRequest::Recheck), source);
            let images = || {
                let files = std::fs::read_dir(store.0.dir.path()).unwrap();
                let mut files: Vec<_> = files.map(|file| file.unwrap().path()).collect();
                files.retain(|file| file.extension().is_some_and(|kind| kind == "baseimg"));
                files.sort();
                files
            };

            // Nothing is sealed at first. The run makes its world, and the next one finds it.
            let expected = plain(SHOWN);
            let (_, constants) = expected.as_ref().expect("an exposed body can be used");
            let is_definition = |name| matches!(constants[&n(name)], ConstantInfo::Defn(_));
            assert!(is_definition("Lib.shown") && !is_definition("Lib.hidden"));
            assert!(!matches!(constants[&n("Lib.fact")], ConstantInfo::Thm(_)));
            let first = import(SHOWN, reuse(checker, &store));
            assert_eq!(sealed(&first), (false, 0));
            assert_eq!(first.world_keys().len(), 1);
            assert_eq!(check(&first, SHOWN), expected);
            assert_eq!(sealed(&first), (false, 1));
            let files = images();
            assert_eq!(files.len(), 2, "the modules and one world");
            let second = import(SHOWN, reuse(checker, &store));
            assert_eq!(sealed(&second), (true, 1));
            assert_eq!(second.world_keys(), first.world_keys());
            assert_eq!(check(&second, SHOWN), expected);

            // What the import does not export is as absent from the sealed world.
            let refused = plain(HIDDEN);
            assert!(refused.is_err());
            let same_world = import(HIDDEN, reuse(checker, &store));
            assert_eq!(sealed(&same_world), (true, 1));
            assert_eq!(check(&same_world, HIDDEN), refused);

            // `import all` sees everything, which is the closure itself.
            let whole = import(ALL, reuse(checker, &store));
            assert_eq!(sealed(&whole), (true, 0));
            assert_eq!(whole.world_keys(), []);
            let everything = check(&whole, ALL);
            assert!(everything.is_ok());
            assert_eq!(everything, plain(ALL));
            assert_eq!(images(), files);

            // An image knows which of its names have code and whether that may run, and which
            // types the importers of this file will not see.
            let program = super::super::execution::SourceProgramLimits::new(
                EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
            );
            // What `lean` says of the file. A command that fails does not end the run.
            let run = |import: &SourceOleanImport, source| {
                import
                    .execute_source_modules_with_presentation(
                        &[input(&main, source)],
                        &main,
                        &options,
                        program,
                        None,
                        crate::EvaluationPresentation::Lean,
                    )
                    .map(|outcome| {
                        let run = outcome.into_complete().expect("a whole run");
                        (run.modules.iter())
                            .flat_map(|module| &module.commands.warnings)
                            .map(|message| message.message.clone())
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_else(|error| vec![format!("{error:?}")])
            };
            let plain = |source| run(&import(source, ImportPostureRequest::Recheck), source);
            assert!(plain(RUNTIME).is_empty());
            for (source, reason) in [
                (COMPTIME, "imported as `meta`; consider adding `import Lib`"),
                (PUBLIC, "PrivatelyImported"),
            ] {
                let refused = plain(source);
                assert!(refused.concat().contains(reason), "{refused:?}");
                let import = import(source, reuse(checker, &store));
                assert!(sealed(&import).0);
                assert_eq!(run(&import, source), refused);
            }

            // Neither image passes for the other, and a changed one passes for nothing. The run
            // makes that image again and gives the same answer.
            let world = format!("{}.baseimg", first.world_keys()[0].0);
            let world = store.0.dir.join(world);
            let closure = files.iter().find(|path| **path != world).unwrap();
            let of_world = std::fs::read(&world).unwrap();
            let of_closure = std::fs::read(closure).unwrap();
            let mut changed = of_world.clone();
            let middle = changed.len() / 2;
            changed[middle] ^= 1;
            for (file, right, wrong) in [
                (&world, &of_world, &of_closure[..]),
                (&world, &of_world, &changed[..]),
                (&world, &of_world, &of_world[..middle]),
                (closure, &of_closure, &of_world[..]),
            ] {
                std::fs::write(file, wrong).unwrap();
                let again = import(SHOWN, reuse(checker, &store));
                assert!(!sealed(&again).0);
                assert_eq!(check(&again, SHOWN), expected);
                assert!(std::fs::read(file).unwrap() == *right, "sealed again");
            }
        });
    }

    /// The files of a program import modules from outside and each other, in any order. They are
    /// checked and compiled over sealed worlds to the same results as without them, also where a
    /// module from outside comes after a file of the program.
    #[test]
    fn a_program_finds_the_worlds_of_its_files_sealed() {
        use super::super::{SourceModuleCacheLimits, SourceModuleSession};
        let library = |name: &str| {
            format!(
                "module\nprelude\n\
                 @[expose, reducible] public noncomputable def {name}.same (P : Prop) : Prop := P\n\
                 public noncomputable def {name}.hidden (P : Prop) : Prop := P\n"
            )
        };
        const PLAIN: [&str; 3] = [
            "prelude\nimport First\n\
             @[reducible] noncomputable def A.same (P : Prop) : Prop := First.same P\n\
             theorem A.open (P : Prop) (h : P) : First.hidden P := h\n",
            "prelude\nimport Second\n\
             @[reducible] noncomputable def B.same (P : Prop) : Prop := Second.same P\n",
            "prelude\nimport A\nimport B\n\
             theorem t (P : Prop) (h : P) : A.same (B.same P) := h\n",
        ];
        const MODULES: [&str; 3] = [
            "module\nprelude\npublic import First\n\
             @[expose, reducible] public noncomputable def A.same (P : Prop) : Prop := First.same P\n\
             public noncomputable def A.hidden (P : Prop) : Prop := P\n",
            "module\nprelude\npublic import Second\n\
             @[expose, reducible] public noncomputable def B.same (P : Prop) : Prop := Second.same P\n",
            "module\nprelude\nimport A\nimport B\n\
             theorem t (P : Prop) (h : P) : A.same (B.same P) := h\n",
        ];
        const REFUSED: &str = "module\nprelude\nimport A\nimport B\n\
             theorem t (P : Prop) (h : P) : A.same (Second.hidden P) := h\n";
        on_import_stack(|| {
            let (options, bounds) = (KVMap::new(), source_bounds());
            let roots = [n("First"), n("Second")];
            let parts = [
                built_module(&roots[0], &library("First")),
                built_module(&roots[1], &library("Second")),
            ];
            let modules: Vec<_> = (roots.iter().zip(&parts))
                .map(|(name, [exported, server, private])| OleanModuleInput {
                    name,
                    artifact: exported,
                    server_artifact: Some(server),
                    private_artifact: Some(private),
                })
                .collect();
            let names = [n("A"), n("B"), n("Main")];
            let stores = [(); 3].map(|()| Directory(Images::new()));
            let import = |sources: &[&str; 3], targets: &[Name], posture| {
                let program: Vec<_> = program(&names, sources);
                let closure = ImportClosure {
                    modules: &modules,
                    roots: &roots,
                    options: &options,
                    limits: limits(1),
                    program: Some(SourceProgram {
                        modules: &program[..if targets.contains(&names[2]) { 3 } else { 2 }],
                        targets,
                        implicit_init: true,
                        limits: bounds,
                    }),
                };
                let imported = Engine::from_environment(Environment::new())
                    .import_olean_closure(closure, posture, None, None)
                    .expect("imports");
                imported.into_complete().expect("a whole import").0
            };
            // Everything that checking the program gives, or why it is refused.
            let check = |import: &SourceOleanImport, sources| {
                import
                    .check_source_modules(
                        &program(&names, sources),
                        &names[2],
                        &options,
                        bounds,
                        None,
                    )
                    .map(|outcome| {
                        let result = outcome.into_complete().expect("a whole check");
                        (
                            result.checked.engine.environment().clone(),
                            result.checked.engine.logical_root(&options),
                            result.entry_imported_logical_root,
                            result.entry_exported_declarations,
                        )
                    })
                    .map_err(|error| error.to_string())
            };
            // The files that a build of `targets`, one after the other, writes.
            let build = |import: SourceOleanImport, sources, targets: &[Name]| {
                let retention = SourceModuleCacheLimits::default();
                let mut session = SourceModuleSession::from_lean_imports(
                    import,
                    options.clone(),
                    bounds,
                    retention,
                );
                let program = program(&names, sources);
                let mut files = Vec::new();
                for target in targets {
                    // A target is given with what it imports, and with nothing else.
                    let needed: Vec<_> = (program.iter().copied())
                        .filter(|input| *target == names[2] || input.name == target)
                        .collect();
                    let built = session
                        .compile(&needed, target, OleanWriteBudget::default())
                        .expect("builds");
                    let built = built.into_complete().expect("builds completely");
                    files.extend(built.artifacts.into_iter().map(|artifact| {
                        let parts = artifact
                            .companions
                            .map(|parts| (parts.server, parts.private));
                        (artifact.name, artifact.bytes, parts)
                    }));
                }
                files
            };
            let recheck = || ImportPostureRequest::Recheck;
            let checker = identity("programs");
            let programs = [(&PLAIN, 2, 2), (&MODULES, 5, 4)];
            for ((sources, worlds, without_main), store) in programs.into_iter().zip(&stores) {
                let main = &names[2..];
                let expected = check(&import(sources, main, recheck()), sources);
                let (environment, ..) = expected.as_ref().expect("a sound program");
                assert!(environment.contains(&n("Second.same")));

                let first = import(sources, main, reuse(checker, store));
                assert_eq!(sealed(&first), (false, 0));
                assert_eq!(first.world_keys().len(), worlds);
                assert!(check(&first, sources) == expected);
                let second = import(sources, main, reuse(checker, store));
                assert_eq!(sealed(&second), (true, worlds));
                assert!(check(&second, sources) == expected);

                // The two files alone are other targets, and need no other worlds.
                for (targets, worlds) in [(main, worlds), (&names[..2], without_main)] {
                    let expected = build(import(sources, targets, recheck()), sources, targets);
                    assert_eq!(expected.len(), if targets.len() == 1 { 3 } else { 2 });
                    let import = import(sources, targets, reuse(checker, store));
                    assert_eq!(sealed(&import), (true, worlds));
                    assert!(build(import, sources, targets) == expected);
                }
            }

            // What a module from outside does not export is as absent.
            let refused = [MODULES[0], MODULES[1], REFUSED];
            let expected = check(&import(&refused, &names[2..], recheck()), &refused);
            assert!(expected.is_err());
            for _ in 0..2 {
                let import = import(&refused, &names[2..], reuse(checker, &stores[2]));
                assert!(check(&import, &refused) == expected);
            }
        });
        fn program<'a>(names: &'a [Name; 3], sources: &[&'a str; 3]) -> Vec<SourceModuleInput<'a>> {
            let of = |(name, source): (&'a Name, &&'a str)| SourceModuleInput {
                name,
                source: source.as_bytes(),
            };
            names.iter().zip(sources).map(of).collect()
        }
    }

    /// Tables read on other threads say what the elaborating thread would have read itself.
    #[test]
    fn tables_handed_over_are_the_tables_of_the_import() {
        use fln_elab::{
            csimp, eliminator_tags, externs, implemented_by, instances, protected_names,
            reducibility,
        };
        let Some(lib) = pinned_lib() else {
            eprintln!("SKIP: pinned Reference lib/lean absent");
            return;
        };
        let roots = ["Init.Data.Cast", "Init.Data.Option.Coe", "Init.Data.Zero"];
        let closure = closure(&lib, &roots);
        let modules = inputs(&closure);
        let roots: Vec<Name> = roots.iter().map(|root| n(root)).collect();
        on_import_stack(|| {
            let (import, _) = import_with(&modules, &roots, ImportPostureRequest::Recheck);
            let env = import.engine.environment();
            // Each on a thread of its own, which has kept nothing from before.
            let all = |hand_over: bool| {
                on_import_stack(|| {
                    if hand_over {
                        Tables::read(env).install();
                    }
                    (
                        instances::InstanceRegistry::read_arc(env).unwrap(),
                        reducibility::table(env).unwrap(),
                        eliminator_tags::read_arc(env, eliminator_tags::TagKind::ElabAsElim)
                            .unwrap(),
                        implemented_by::ImplementedByTable::read(env).unwrap(),
                        externs::ExternTable::read(env).unwrap(),
                        protected_names::ProtectedNames::read(env).unwrap(),
                        // These have no equality of their own.
                        format!(
                            "{:?} {:?}",
                            csimp::read_arc(env).unwrap(),
                            csimp::read_imported_arc(env).unwrap()
                        ),
                    )
                })
            };
            let (own, handed_over) = (all(false), all(true));
            assert!(own == handed_over);
            let empty = instances::InstanceRegistry::default();
            assert!(*own.0 != empty, "this library declares instances");
        });
    }

    /// The key is not the only guard. A record whose key is forged onto another closure
    /// (here: the same module name, a different declaration, both genuine artifacts that
    /// decode) is refused by the ROOTS at that module, through the store and the posture
    /// door, and the council admits the real closure instead.
    #[test]
    fn a_record_forged_onto_other_declarations_is_refused_by_the_roots() {
        let lib = n("Lib");
        let roots = [lib.clone()];
        let first =
            built_lib("prelude\nnoncomputable def Lib.v.{u} {A : Sort u} (x : A) : A := x\n");
        let other =
            built_lib("prelude\nnoncomputable def Lib.w.{u} {A : Sort u} (x : A) : A := x\n");
        assert_ne!(first, other);
        let input = |artifact: &'static [u8]| -> Vec<OleanModuleInput<'static>> {
            let name: &'static Name = Box::leak(Box::new(n("Lib")));
            vec![OleanModuleInput {
                name,
                artifact,
                server_artifact: None,
                private_artifact: None,
            }]
        };
        let first: &'static [u8] = Box::leak(first.into_boxed_slice());
        let other: &'static [u8] = Box::leak(other.into_boxed_slice());
        on_import_stack(|| {
            let store = Memory::default();
            let checker = identity("checker A");
            let (_, stored) = import_with(&input(first), &roots, reuse(checker, &store));
            assert_eq!(stored.record_write, RecordWrite::Stored);
            let record = ImportReuseRecord::parse(
                &store
                    .load(stored.key.expect("a key"))
                    .unwrap()
                    .expect("the record was stored"),
            )
            .expect("the record parses");

            let other_key =
                ImportClosureKey::compute(&input(other), &roots, &KVMap::new(), checker);
            store
                .save(other_key, &record.clone().with_key(other_key).to_bytes())
                .unwrap();
            let (admitted, refused) = import_with(&input(other), &roots, reuse(checker, &store));
            assert_eq!(
                refused.record,
                RecordLookup::Refused(ImportReuseRefusal::Root {
                    at: "module-result",
                    module: Some(lib.clone()),
                })
            );
            assert_eq!(refused.admission, ImportAdmission::Council);
            assert!(admitted.engine.environment.contains(&n("Lib.w")));
            assert!(!admitted.engine.environment.contains(&n("Lib.v")));
        });
    }

    /// The record format is strict and never panics: a round trip is exact, and every
    /// truncation and every single-byte change of a real record is refused.
    #[test]
    fn records_round_trip_and_every_damaged_record_is_refused() {
        let record = ImportReuseRecord {
            key: fln_hash::domain::hash(Domain::CacheKey, b"key"),
            checker: fln_hash::domain::hash(Domain::CacheKey, b"checker"),
            base_root: fln_hash::domain::hash(Domain::CacheKey, b"base"),
            declaration_root: fln_hash::domain::hash(Domain::CacheKey, b"declarations"),
            result_root: fln_hash::domain::hash(Domain::CacheKey, b"result"),
            modules: vec![
                RecordedModule {
                    name: n("A.B").to_canonical_bytes(),
                    base_root: fln_hash::domain::hash(Domain::CacheKey, b"a0"),
                    result_root: fln_hash::domain::hash(Domain::CacheKey, b"a1"),
                    rows: vec![
                        (
                            1,
                            CheckerAgreement {
                                schema: "fln-checker/v1",
                                ground: CheckerAdmissionGround::BodyCheckedAgainstDeclaredType,
                            },
                        ),
                        (
                            0,
                            CheckerAgreement {
                                schema: fln_checker::admit::ADMISSION_SCHEMA,
                                ground: CheckerAdmissionGround::AxiomPreamble,
                            },
                        ),
                        (
                            12,
                            CheckerAgreement {
                                schema: "fln-checker/v1",
                                ground: CheckerAdmissionGround::PartialQuarantine,
                            },
                        ),
                    ],
                },
                RecordedModule {
                    name: n("C").to_canonical_bytes(),
                    base_root: fln_hash::domain::hash(Domain::CacheKey, b"a1"),
                    result_root: fln_hash::domain::hash(Domain::CacheKey, b"a1"),
                    rows: Vec::new(),
                },
            ],
        };
        let bytes = record.to_bytes();
        assert_eq!(ImportReuseRecord::parse(&bytes), Ok(record));
        for end in 0..bytes.len() {
            assert!(
                ImportReuseRecord::parse(&bytes[..end]).is_err(),
                "prefix {end}"
            );
        }
        for at in 0..bytes.len() {
            let mut damaged = bytes.clone();
            damaged[at] ^= 0x01;
            assert!(ImportReuseRecord::parse(&damaged).is_err(), "byte {at}");
        }
        assert!(ImportReuseRecord::parse(b"").is_err());
        assert!(ImportReuseRecord::parse(&[0xff; 64]).is_err());

        // A pre-Merkle record differs only in its schema line and is correctly sealed,
        // so it is refused for its format, not for damage.
        let text = String::from_utf8(bytes).expect("records are UTF-8");
        let body_end = text
            .trim_end_matches('\n')
            .rfind('\n')
            .expect("a seal line")
            + 1;
        let old_body = text[..body_end].replacen(RECORD_SCHEMA, "fln.import-reuse-record/1", 1);
        assert_ne!(old_body, text[..body_end]);
        let old = format!("{old_body}seal {}\n", seal(old_body.as_bytes()).to_hex());
        assert_eq!(
            ImportReuseRecord::parse(old.as_bytes()),
            Err(ImportReuseRefusal::Malformed("unknown schema"))
        );
    }
}
