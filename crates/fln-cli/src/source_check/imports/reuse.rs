//! The on-disk record store and checker identity behind the `reuse-verified` import
//! posture (bead `fln-uyuz`). The key, the record and the re-proof live in
//! `fln::source_check::modules::reuse`; this file only decides where records are
//! kept and who is checking, so moving the store elsewhere changes no trust semantics.
use super::*;
use fln::source_check::modules::imported::SourceOleanImportLimits;
use fln::source_check::modules::persisted::{
    ModuleDecision, ModuleProvenance, ModuleRecordWrite, PersistedModules, SourceModuleKey,
    SourceModuleStore,
};
use fln::source_check::modules::reuse::{
    Ahead, CheckerIdentity, Expected, ForeseenImage, ImportClosureKey, ImportPosture,
    ImportPostureReport, ImportPostureRequest, ImportReuseStore, RecordLookup, RecordWrite,
    ReuseVerified, WorldKey,
};
use fln_hash::domain::{Digest, Domain, DomainHasher};
use std::sync::{Arc, OnceLock};

/// The largest record read back. `Init`'s is well under a megabyte.
const MAX_RECORD_BYTES: usize = 64 * 1024 * 1024;
/// The largest executable hashed for the source module records' identity.
const MAX_EXECUTABLE_BYTES: usize = 1 << 30;

/// Records as files named by their key, in one directory: `FLN_IMPORT_REUSE_DIR`,
/// else `$XDG_CACHE_HOME/fln/import-reuse`, else `$HOME/.cache/fln/import-reuse`.
pub(in crate::source_check) struct RecordDirectory {
    dir: PathBuf,
    base_image_enabled: bool,
}

/// Scoped CLI import overrides (`--no-base-image`, `lean --import-posture`).
/// Thread-local so parallel in-process CLI tests never interfere with one another,
/// and explicitly propagated across `fln-source-check` / `fln-imported-source-run`
/// worker thread boundaries.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct CliImportOverrides {
    pub(crate) no_base_image: bool,
    pub(crate) posture_override: Option<ImportPosture>,
}

thread_local! {
    static CLI_IMPORT_OVERRIDES: std::cell::Cell<CliImportOverrides> =
        const { std::cell::Cell::new(CliImportOverrides { no_base_image: false, posture_override: None }) };
}

pub(crate) fn current_cli_import_overrides() -> CliImportOverrides {
    CLI_IMPORT_OVERRIDES.with(std::cell::Cell::get)
}

pub(crate) fn with_cli_import_overrides<T>(
    overrides: CliImportOverrides,
    f: impl FnOnce() -> T,
) -> T {
    struct ResetGuard(CliImportOverrides);
    impl Drop for ResetGuard {
        fn drop(&mut self) {
            CLI_IMPORT_OVERRIDES.with(|cell| cell.set(self.0));
        }
    }
    let previous = CLI_IMPORT_OVERRIDES.with(|cell| cell.replace(overrides));
    let _guard = ResetGuard(previous);
    f()
}

fn env_disables_base_image() -> bool {
    std::env::var_os("FLN_NO_BASE_IMAGE").is_some_and(|v| {
        matches!(
            v.to_string_lossy().trim().to_ascii_lowercase().as_str(),
            "1" | "true" | "yes" | "on"
        )
    })
}

impl RecordDirectory {
    pub(in crate::source_check) fn from_environment() -> Result<Self, String> {
        let directory = std::env::var_os("FLN_IMPORT_REUSE_DIR")
            .filter(|value| !value.is_empty())
            .map(PathBuf::from)
            .or_else(|| {
                std::env::var_os("XDG_CACHE_HOME")
                    .filter(|value| !value.is_empty())
                    .map(|cache| PathBuf::from(cache).join("fln/import-reuse"))
            })
            .or_else(|| {
                std::env::var_os("HOME")
                    .filter(|value| !value.is_empty())
                    .map(|home| PathBuf::from(home).join(".cache/fln/import-reuse"))
            })
            .ok_or("no FLN_IMPORT_REUSE_DIR, XDG_CACHE_HOME or HOME names a record directory")?;
        if !directory.is_absolute() {
            return Err(format!(
                "the record directory {} is not absolute",
                directory.display()
            ));
        }
        Ok(Self {
            dir: directory,
            base_image_enabled: !env_disables_base_image()
                && !current_cli_import_overrides().no_base_image,
        })
    }

    pub(in crate::source_check) fn with_base_image(mut self, allow: bool) -> Self {
        self.base_image_enabled = self.base_image_enabled && allow;
        self
    }

    fn path(&self, key: ImportClosureKey) -> PathBuf {
        self.dir.join(format!("{}.record", key.to_hex()))
    }
}

impl ImportReuseStore for RecordDirectory {
    fn load(&self, key: ImportClosureKey) -> Result<Option<Vec<u8>>, String> {
        let path = self.path(key);
        match std::fs::symlink_metadata(&path) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(format!("{}: {error}", path.display())),
            Ok(_) => {}
        }
        read_bounded(&path, MAX_RECORD_BYTES, "import reuse record")
            .map(Some)
            .map_err(|error| error.to_string())
    }

    fn save(&self, key: ImportClosureKey, bytes: &[u8]) -> Result<(), String> {
        std::fs::create_dir_all(&self.dir)
            .map_err(|error| format!("{}: {error}", self.dir.display()))?;
        let path = self.path(key);
        fln::publish_file_atomic(bytes, &path)
            .map_err(|error| format!("{}: {error}", path.display()))
    }

    fn base_image_directory(&self) -> Option<&std::path::Path> {
        self.base_image_enabled.then_some(self.dir.as_path())
    }
}

/// Which closure the same imports stood for last time, one small file per list of imports.
///
/// The file is a guess about what to prepare while the closure is still being read and hashed.
/// It is never evidence: whatever it says, an import uses only what its own key names
/// ([`ForeseenImage`]). A missing, damaged or outdated file costs that head start, nothing else.
struct LastClosure {
    path: PathBuf,
    /// The key of the closure, then those of the worlds that `module` files made of it.
    keys: Vec<[u8; 32]>,
}

/// More than a closure and the worlds that are kept for one program.
const MAX_LAST_KEYS: usize = 32;

/// What source files import.
#[derive(Clone, Copy)]
pub(in crate::source_check) struct Imports<'a> {
    pub(in crate::source_check) roots: &'a [Name],
    /// The files and the text of their headers, where it matters how modules are imported.
    pub(in crate::source_check) headers: &'a [(&'a Name, &'a [u8])],
}

impl LastClosure {
    fn of(
        directory: &RecordDirectory,
        checker: CheckerIdentity,
        imports: Imports<'_>,
    ) -> Option<Self> {
        let directory = directory.base_image_directory()?;
        let mut hash = DomainHasher::new(Domain::CacheKey);
        let mut field = |bytes: &[u8]| {
            hash.update(&(bytes.len() as u64).to_le_bytes());
            hash.update(bytes);
        };
        field(b"fln.last-closure/3");
        field(&checker.digest().0);
        field(&(imports.headers.len() as u64).to_le_bytes());
        for (name, header) in imports.headers {
            field(&fln_hash::canon::Canonical::to_canonical_bytes(*name));
            field(header);
        }
        for root in imports.roots {
            field(&fln_hash::canon::Canonical::to_canonical_bytes(root));
        }
        for library in olean_search_path() {
            field(library.as_os_str().as_encoded_bytes());
        }
        let path = directory.join(format!("{}.last", hash.finalize()));
        let bytes = read_bounded(&path, 32 * MAX_LAST_KEYS, "last closure").unwrap_or_default();
        let (keys, rest) = bytes.as_chunks::<32>();
        let keys = if rest.is_empty() {
            keys.to_vec()
        } else {
            Vec::new()
        };
        Some(Self { path, keys })
    }

    fn remember(&self, closure: ImportClosureKey, worlds: &[WorldKey]) {
        let keys: Vec<[u8; 32]> = std::iter::once(closure.0.0)
            .chain(worlds.iter().map(|world| world.0.0))
            .collect();
        if self.keys != keys {
            // The next run only misses its head start if this fails.
            let _ = fln::publish_file_atomic(keys.as_flattened(), &self.path);
        }
    }
}

/// The image of the closure these imports stood for last time, being opened on another thread.
pub(in crate::source_check) struct Foresight {
    last: LastClosure,
    image: Option<std::thread::JoinHandle<Option<ForeseenImage>>>,
    /// Still being read when the import is done.
    _ahead: Arc<Ahead>,
}

impl Foresight {
    /// Nothing is foreseen where no sealed image could be used. `mentions` says whether one of
    /// some words is in the source.
    pub(in crate::source_check) fn start(
        posture: ImportPosture,
        imports: Imports<'_>,
        limits: SourceOleanImportLimits,
        admission: fln::EngineAdmissionLimits,
        mentions: impl Fn(&[&str]) -> bool,
    ) -> Option<Self> {
        let Resolved::Reuse(checker, directory) = Resolved::new_with_base_image(posture, true)
        else {
            return None;
        };
        let last = LastClosure::of(&directory, checker, imports)?;
        let ahead = Arc::new(Ahead::new(
            mentions(&["simp"]),
            mentions(&["structure", "class", "inductive"]),
        ));
        let tables = Arc::clone(&ahead);
        let image = last.keys.split_first().and_then(|(closure, worlds)| {
            let closure = ImportClosureKey(Digest(*closure));
            let worlds: Vec<_> = worlds.iter().map(|key| WorldKey(Digest(*key))).collect();
            std::thread::Builder::new()
                .name("fln-foreseen-image".to_owned())
                .stack_size(limits.jobs.worker_stack_bytes)
                .spawn(move || {
                    let store = &directory;
                    let reuse = ReuseVerified { checker, store };
                    let expected = Expected {
                        closure,
                        worlds: &worlds,
                        admission,
                    };
                    ForeseenImage::open(expected, &fln::KVMap::new(), limits, &reuse, Some(&tables))
                })
                .ok()
        });
        Some(Self {
            last,
            image,
            _ahead: ahead,
        })
    }

    /// Wait for the image. A reader that failed has foreseen nothing.
    pub(in crate::source_check) fn image(&mut self) -> Option<ForeseenImage> {
        self.image.take()?.join().ok()?
    }

    /// Keep the keys for the next run, if something is sealed under the first of them.
    pub(in crate::source_check) fn settle(
        &self,
        report: &ImportPostureReport,
        worlds: &[WorldKey],
    ) {
        let sealed = report.record == RecordLookup::Hit
            || report.record_write == RecordWrite::Stored
            // Put together from the modules of another import, which left a list of them.
            || (report.council_modules == 0 && report.record_write == RecordWrite::NotAttempted);
        if let Some(key) = report.key.filter(|_| sealed) {
            self.last.remember(key, worlds);
        }
    }
}

impl Drop for Foresight {
    fn drop(&mut self) {
        let _ = self.image();
    }
}

/// Source module records (bead `franken_lean-z8j.1.1`) sit beside the import records,
/// one directory down, under the same trust boundary and checker identity.
impl SourceModuleStore for RecordDirectory {
    fn load(&self, key: SourceModuleKey) -> Result<Option<Vec<u8>>, String> {
        let path = self.module_path(key);
        match std::fs::symlink_metadata(&path) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(format!("{}: {error}", path.display())),
            Ok(_) => {}
        }
        read_bounded(&path, MAX_RECORD_BYTES, "source module record")
            .map(Some)
            .map_err(|error| error.to_string())
    }

    fn save(&self, key: SourceModuleKey, bytes: &[u8]) -> Result<(), String> {
        let directory = self.dir.join("source-modules");
        std::fs::create_dir_all(&directory)
            .map_err(|error| format!("{}: {error}", directory.display()))?;
        let path = self.module_path(key);
        fln::publish_file_atomic(bytes, &path)
            .map_err(|error| format!("{}: {error}", path.display()))
    }
}

impl RecordDirectory {
    fn module_path(&self, key: SourceModuleKey) -> PathBuf {
        self.dir
            .join("source-modules")
            .join(format!("{}.record", key.to_hex()))
    }
}

/// Where a build's source module records come from, resolved against this host:
/// nowhere under `recheck`, the import record directory's `source-modules/` under
/// `reuse-verified`, or nowhere with a reason when that cannot be established.
pub(crate) struct ModuleRecords {
    posture: ImportPosture,
    resolved: OnceLock<Resolved>,
    headers_captured: bool,
}

impl ModuleRecords {
    pub(crate) fn new(posture: ImportPosture, parallel: bool, headers_captured: bool) -> Self {
        let records = Self {
            posture,
            resolved: OnceLock::new(),
            headers_captured,
        };
        if !parallel || posture == ImportPosture::Recheck || EXECUTABLE_IDENTITY.get().is_some() {
            records.resolve();
        }
        records
    }

    // Command and automatic macro builds can skip native library preflight.
    // All consumers use the same resolution even on those paths.
    fn resolve(&self) -> &Resolved {
        self.resolve_with_jobs(1)
    }

    fn resolve_with_jobs(&self, jobs: usize) -> &Resolved {
        self.resolved
            .get_or_init(|| Resolved::with(self.posture, || executable_identity(jobs)))
    }

    /// The executable digest is independent of parsing. Keep the parser on
    /// its original stack and join before preflight returns, even on error.
    pub(in crate::source_check) fn with_preflight<T>(
        &self,
        jobs: std::num::NonZeroUsize,
        mut header_warmup: Option<HeaderWarmup>,
        parse: impl FnOnce(usize) -> T,
    ) -> T {
        if jobs.get() == 1 || self.resolved.get().is_some() {
            drop(header_warmup);
            self.resolve();
            return parse(jobs.get());
        }
        let digest_jobs = if jobs.get() >= 4
            && let Some(warmup) = &mut header_warmup
        {
            // Reuse the census worker's slot. Leave one for the builtin
            // grammar and one for the caller until both warmups have joined.
            warmup._extensions.drain();
            2
        } else {
            1
        };
        std::thread::scope(|scope| {
            if std::thread::Builder::new()
                .spawn_scoped(scope, || self.resolve_with_jobs(digest_jobs))
                .is_err()
            {
                self.resolve();
            }
            // The digest can start while the embedded grammar is still
            // loading. Return those jobs before any further parser work.
            drop(header_warmup);
            // Mixed queries can capture headers before the artifact plan
            // exists. Only then is the table still eligible for a helper.
            let table =
                (self.headers_captured && jobs.get() >= 3).then(HeaderWarmup::builtin_table);
            // Count the caller as a parser. Reserve the digest slots and
            // only reserve a table slot for the mixed query above. Keep
            // the partition independent of when either helper finishes.
            parse(jobs.get() - digest_jobs - usize::from(table.is_some()))
        })
    }

    pub(crate) fn persisted(&self) -> Option<PersistedModules<'_>> {
        match self.resolve() {
            Resolved::Reuse(checker, directory) => Some(PersistedModules {
                checker: *checker,
                store: directory,
            }),
            Resolved::Recheck | Resolved::Unavailable(_) => None,
        }
    }

    /// Only a successful source re-admission may consume an editor record.
    /// The module key already binds the full executable (including the editor
    /// limits), options, base and dependency roots. Also bind the actual result,
    /// import world and all local source positions, even in dependencies.
    pub(in crate::source_check) fn ilean_record(
        &self,
        row: &ModuleProvenance,
        world: Digest,
        sources: Digest,
    ) -> Option<IleanRecord> {
        let Resolved::Reuse(_, directory) = self.resolve() else {
            return None;
        };
        let read = match row.decision {
            ModuleDecision::Cached => true,
            ModuleDecision::Elaborated if row.record_write == ModuleRecordWrite::Stored => false,
            _ => return None,
        };
        let mut hash = DomainHasher::new(Domain::CacheKey);
        hash.update(b"fln.lake-ilean-record/1\0");
        hash.update(&row.key?.digest().0);
        hash.update(&row.result_root.0.0);
        hash.update(&world.0);
        hash.update(&sources.0);
        let key = hash.finalize();
        Some(IleanRecord {
            path: directory
                .dir
                .join("source-ilean")
                .join(format!("{key}.record")),
            key,
            read,
        })
    }

    /// The report's `"module_records"` value.
    pub(crate) fn state(&self) -> &'static str {
        match self.resolve() {
            Resolved::Recheck => "off",
            Resolved::Reuse(..) => "on",
            Resolved::Unavailable(_) => "unavailable",
        }
    }

    /// Why records are unavailable, when they are.
    pub(crate) fn unavailable(&self) -> Option<&str> {
        match self.resolve() {
            Resolved::Unavailable(reason) => Some(reason),
            Resolved::Recheck | Resolved::Reuse(..) => None,
        }
    }
}

/// The per-user source store binds a past observation to the source. The
/// checksum detects damage and misplaced records. It cannot authenticate a
/// writer with access to that store. No editor byte ever enters admission.
pub(in crate::source_check) struct IleanRecord {
    path: PathBuf,
    key: Digest,
    read: bool,
}

impl IleanRecord {
    // Bound transient JSON expansion independently of the artifact allowance.
    // Larger observations still use the normal source and encoder limits.
    const MAX_BYTES: usize = 4 * 1024 * 1024;

    fn seal(&self, payload: &[u8]) -> Digest {
        let mut hash = DomainHasher::new(Domain::ArtifactProduct);
        hash.update(b"fln.lake-ilean-seal/1\0");
        hash.update(&self.key.0);
        hash.update(payload);
        hash.finalize()
    }

    pub(in crate::source_check) fn load(
        &self,
        entry: &Name,
        max_bytes: usize,
        pending: &mut PendingWorker,
    ) -> Option<Vec<u8>> {
        if !self.read {
            return None;
        }
        pending.drain();
        if !std::fs::symlink_metadata(self.path.parent()?)
            .ok()?
            .is_dir()
            || !std::fs::symlink_metadata(&self.path).ok()?.is_file()
        {
            return None;
        }
        let budget = fln::IleanBudget {
            max_bytes: max_bytes.min(Self::MAX_BYTES),
            max_values: 512 * 1024,
            ..Default::default()
        };
        let bytes = read_bounded(&self.path, budget.max_bytes + 32, "editor record").ok()?;
        let (payload, seal) = bytes.split_last_chunk::<32>()?;
        if self.seal(payload).0 != *seal {
            return None;
        }
        let metadata = fln::decode_ilean(payload, budget).ok()?;
        let name =
            fln_core::name::identifier::to_identifier_string(entry, budget.max_bytes).ok()?;
        if metadata.module != name {
            return None;
        }
        let canonical = fln::encode_ilean(&metadata, budget).ok()?;
        (canonical == payload).then_some(canonical)
    }

    pub(in crate::source_check) fn save(
        self,
        bytes: &[u8],
        overlap: bool,
    ) -> Option<std::thread::JoinHandle<()>> {
        let directory = self.path.parent()?;
        if bytes.len() > Self::MAX_BYTES
            || std::fs::create_dir_all(directory).is_err()
            || !std::fs::symlink_metadata(directory).is_ok_and(|dir| dir.is_dir())
            || std::fs::symlink_metadata(&self.path).is_ok_and(|file| !file.is_file())
        {
            return None;
        }
        let mut record = Vec::with_capacity(bytes.len() + 32);
        record.extend_from_slice(bytes);
        record.extend_from_slice(&self.seal(bytes).0);
        // Keep the same sealed bytes available for a synchronous fallback
        // without copying another payload if spawning the worker fails.
        let record = std::sync::Arc::new(record);
        let publish = move || {
            // A failed optional write leaves the checked product available to Lake.
            let _ = fln::publish_file_atomic(&record, &self.path);
        };
        if overlap && let Ok(worker) = std::thread::Builder::new().spawn(publish.clone()) {
            return Some(worker);
        }
        publish();
        None
    }
}

static EXECUTABLE_IDENTITY: OnceLock<Result<CheckerIdentity, String>> = OnceLock::new();

/// The digest of this process's own executable bytes, read once. `/proc/self/exe`
/// names the running image even if its path was replaced since it started.
///
/// Source module records keep this identity, not the admission authority import
/// records use: re-admission re-proves a recorded module's declarations but not that
/// its source elaborates to them, so any rebuild, the elaborator's included, must miss.
fn executable_identity(jobs: usize) -> Result<CheckerIdentity, String> {
    EXECUTABLE_IDENTITY
        .get_or_init(|| {
            let running = PathBuf::from("/proc/self/exe");
            let path = if running.exists() {
                running
            } else {
                std::env::current_exe().map_err(|error| format!("current executable: {error}"))?
            };
            let describe = |error| format!("{}: {error}", path.display());
            let file = std::fs::File::open(&path).map_err(describe)?;
            let len =
                usize::try_from(file.metadata().map_err(describe)?.len()).unwrap_or(usize::MAX);
            if len > MAX_EXECUTABLE_BYTES {
                return Err("the executable is too large to identify".to_owned());
            }
            CheckerIdentity::read_executable_with_jobs(file, len, jobs).map_err(describe)
        })
        .clone()
}

/// What a front door was asked for, resolved against this host.
pub(in crate::source_check) enum Resolved {
    Recheck,
    Reuse(CheckerIdentity, RecordDirectory),
    Unavailable(String),
}

impl Resolved {
    /// Import records, keyed by the admission authority this binary was built with
    /// (`fln_admission::AUTHORITY`, digested at build time over the council's crate
    /// closure and toolchain): every step of an import admission and of its re-proof runs
    /// inside that closure, so a rebuild that changes none of it keeps its records.
    pub(in crate::source_check) fn new_with_base_image(
        posture: ImportPosture,
        allow_base_image: bool,
    ) -> Self {
        let overrides = current_cli_import_overrides();
        let effective_posture = overrides.posture_override.unwrap_or(posture);
        let effective_base_image = allow_base_image && !overrides.no_base_image;
        match Self::with(effective_posture, || {
            Ok(CheckerIdentity::admission_authority())
        }) {
            Resolved::Reuse(id, dir) => {
                Resolved::Reuse(id, dir.with_base_image(effective_base_image))
            }
            other => other,
        }
    }

    fn with(
        posture: ImportPosture,
        identity: impl FnOnce() -> Result<CheckerIdentity, String>,
    ) -> Self {
        match posture {
            ImportPosture::Recheck => Resolved::Recheck,
            ImportPosture::ReuseVerified => {
                match (identity(), RecordDirectory::from_environment()) {
                    (Ok(identity), Ok(directory)) => Resolved::Reuse(identity, directory),
                    (Err(reason), _) | (_, Err(reason)) => Resolved::Unavailable(reason),
                }
            }
        }
    }

    pub(in crate::source_check) fn request(&self) -> ImportPostureRequest<'_> {
        match self {
            Resolved::Recheck => ImportPostureRequest::Recheck,
            Resolved::Reuse(checker, store) => ImportPostureRequest::ReuseVerified(ReuseVerified {
                checker: *checker,
                store,
            }),
            Resolved::Unavailable(reason) => ImportPostureRequest::ReuseUnavailable(reason.clone()),
        }
    }
}

/// The posture fields every import-bearing output carries, as JSON members after an
/// opening brace: `"trust"` (the posture), `"admission"` (whether the council ran in
/// this run), and under `reuse-verified` the closure key and the record's fate.
pub(in crate::source_check) fn json_fields(report: &ImportPostureReport) -> String {
    let mut fields = format!(
        "\"trust\":{},\"admission\":{},\"reusedModules\":{},\"councilModules\":{}",
        json_string(report.posture.as_str()),
        json_string(report.admission.as_str()),
        report.reused_modules,
        report.council_modules,
    );
    if let Some(key) = report.key {
        fields.push_str(&format!(",\"closureKey\":{}", json_string(&key.to_hex())));
    }
    if let Some(record) = report.record.code() {
        fields.push_str(&format!(",\"record\":{}", json_string(&record)));
    }
    if let Some(write) = report.record_write.code() {
        fields.push_str(&format!(",\"recordWrite\":{}", json_string(write)));
    }
    fields
}

/// One human sentence naming the posture and what it did.
pub(in crate::source_check) fn sentence(report: &ImportPostureReport) -> String {
    let key = report.key.map_or(String::new(), |key| {
        format!("; closure key {}", key.to_hex())
    });
    let record = match &report.record {
        RecordLookup::NotConsulted => String::new(),
        RecordLookup::Unavailable(reason) => format!("; no record store ({reason})"),
        RecordLookup::Absent => "; no record yet".to_owned(),
        RecordLookup::Unreadable(reason) => format!("; record unreadable ({reason})"),
        RecordLookup::Refused(refusal) => format!("; record refused ({refusal})"),
        RecordLookup::Hit => String::new(),
    };
    let write = match &report.record_write {
        RecordWrite::NotAttempted => String::new(),
        RecordWrite::Stored => "; admission recorded".to_owned(),
        RecordWrite::Failed(reason) => format!("; admission not recorded ({reason})"),
        RecordWrite::Unrecordable(refusal) => format!("; admission not recordable ({refusal})"),
    };
    let how = match report.admission {
        fln::source_check::modules::reuse::ImportAdmission::Council => {
            "each admitted by K1 and the independent checker in this run"
        }
        fln::source_check::modules::reuse::ImportAdmission::Reused => {
            "reused from an earlier K1 and independent-checker admission of the identical bytes by this admission authority, re-proved by logical root"
        }
        fln::source_check::modules::reuse::ImportAdmission::Composed => {
            "composed from re-proved module admissions and modules checked by K1 and the independent checker in this run"
        }
    };
    format!(
        "{how}; {} modules reused, {} modules checked; trust: {}{key}{record}{write}",
        report.reused_modules,
        report.council_modules,
        report.posture.as_str(),
    )
}
