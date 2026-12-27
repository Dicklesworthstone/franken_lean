//! The `reuse-verified` import posture: D6's single named exception (bead `fln-uyuz`).
//!
//! # What D6 says, and what this file does instead
//!
//! D6: nothing but the kernel may admit a constant. The `recheck` posture honours that
//! literally: every declaration of an imported `.olean` closure passes K1 and the
//! independent checker on every run. For the pinned `Init` closure that is 65,404
//! declarations, about 84 CPU-minutes per invocation, so an interactive door with an
//! implicit `import Init` gives no verdict at all.
//!
//! `reuse-verified` is a cache over PRIOR council admissions of identical inputs:
//!
//! * **Keyed** by [`ImportClosureKey`], one `Domain::CacheKey` digest over every byte of
//!   every imported part (exported, server and private), the ordered import roots, the
//!   options, and the [`CheckerIdentity`] of the admission authority whose council
//!   admitted it (a digest of this crate's dependency closure, not of the executable).
//! * **Re-proved on every use.** The closure is decoded from the very bytes the key
//!   hashed and its declarations are placed into an empty environment by
//!   `Engine::rebuild_reused_olean_set` — the one place outside `fln-kernel` that calls
//!   `Environment::plan_add_decl` — and the result must reach exactly the logical roots
//!   the council's admission reached: the base root, every module's base and result root,
//!   the declaration root, and, after the shared metadata activation, the result root.
//!   A logical root covers declarations, extension deltas and options (plan §7.1), so a
//!   rebuilt environment that differs from the admitted one in any constant refuses the
//!   record, and the caller re-admits through the council.
//! * **Composable.** On an exact-closure miss, module records bind each artifact's
//!   complete bytes and ordered dependency keys. Their councils ran against only the
//!   module's declared import closure. Every use re-proves that context's base and
//!   result roots, all decoded declaration content (including subsuming repeats), and
//!   complete checker-row coverage. Reused and newly checked modules are assembled in
//!   the original deterministic order before the shared metadata activation runs once.
//!   Legacy whole-closure records never manufacture these narrower-context records.
//! * **Checkpointed after the council.** A complete composition stores its valid
//!   module admissions before metadata activation. Later activation failure or
//!   cancellation never publishes a whole-closure success record. Retries re-prove
//!   each checkpoint and activate metadata under their own limits; checkpoints
//!   grant no metadata or initialization authority.
//! * **Reported.** [`ImportPostureReport`] names the posture, whether the council ran,
//!   the key, and what happened to the record; every front door prints it.
//!
//! # Where it may be used, and where it may not
//!
//! The interactive doors (`fln check-source`, `lake build`) default to it. `recheck`
//! stays the only posture of `fln check-olean`, its frontier, its receipts and anything
//! G1 evidence is drawn from: those doors call [`Engine::check_olean_modules`] and its
//! siblings, which never consult a record. A record is evidence that a council ran once;
//! it is never evidence for G1.
//!
//! # What a record is trusted for
//!
//! The root comparison proves the rebuilt environment is the one the record describes.
//! It cannot prove the record describes a council admission: whoever can write the record
//! store can write a record. The store is a per-user cache with the same standing as the
//! user's own `.olean` files, which the Reference trusts outright, so this posture is
//! still strictly stronger than the Reference's own. Kernel receipts (plan B3, bead
//! route 2) are the hardening that removes that trust; they must keep this key and these
//! report fields. `trust-producer` is not implemented.
//!
//! # The record does not depend on its storage
//!
//! [`ImportReuseStore`] is a byte store keyed by [`ImportClosureKey`]. The key, the
//! record bytes and the re-proof are defined here and nowhere else, so moving the store
//! to frankensqlite changes neither the trust semantics nor any key.
use crate::*;
use fln_env::environment::{
    DeclarationCommitted, DeclarationMerkleAccumulator, DeclarationPlan, MeasuredDeclaration,
};
use fln_hash::domain::{Digest, Domain, DomainHasher};
use std::collections::{BTreeMap, BTreeSet};

// ---- The host boundary (bead `fln-import-reuse-composes-4ngt`) -------------------------
//
// Everything that decides WHETHER and WHAT to record, and every re-proof, is in this
// module. The host (`fln`) supplies exactly two things: the metadata activation that
// runs strictly after the council (`ImportHost::activate`), whose only effect on a
// record is the result root that every reuse compares, and the record store, which is
// untrusted by design. Neither can widen what this module admits.

/// The limits this module's orchestration reads: the council's, how many roots a
/// request may name, and the council and read thread counts. The host owns every
/// limit of its own metadata activation.
#[derive(Debug, Clone, Copy)]
pub struct ImportCouncilLimits {
    pub check: OleanCheckLimits,
    pub max_roots: usize,
    /// How many closure modules the council checks at once.
    pub jobs: OleanFrontierJobs,
    /// How many threads run the import's work that is not a council.
    pub read_jobs: OleanFrontierJobs,
}

/// The refusals this module raises itself. The host's error carries each of them.
#[derive(Debug)]
pub enum ImportCouncilError {
    Check(Box<OleanCheckError>),
    EmptyRoots,
    Limit(&'static str),
}

/// What a host's completed import must expose for a record to be made of it: the
/// council's checked set, and the root after the host's activation.
pub trait AdmittedImport {
    type Engine;
    fn checked(&self) -> &CheckedOleanSet<Self::Engine>;
    fn result_logical_root(&self) -> LogicalRoot;
}

/// The host of an `.olean` import: it activates metadata over a checked closure.
pub trait ImportHost {
    type Import: AdmittedImport;
    type Error: From<ImportCouncilError>;
    /// Activate the host's metadata over `checked`, which this module either had the
    /// council admit or rebuilt and re-proved. The host grants no declaration authority.
    fn activate(
        &self,
        checked: CheckedOleanSet,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> std::result::Result<Outcome<Self::Import>, Self::Error>;
}

/// How a front door obtains the environment of its imported `.olean` closure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportPosture {
    /// Every declaration passes K1 and the independent checker in this run.
    Recheck,
    /// A council admission recorded earlier by this binary for these exact bytes is
    /// rebuilt and re-proved by logical root; otherwise the council runs and is recorded.
    ReuseVerified,
}

impl ImportPosture {
    /// The stable spelling every output uses.
    pub const fn as_str(self) -> &'static str {
        match self {
            ImportPosture::Recheck => "recheck",
            ImportPosture::ReuseVerified => "reuse-verified",
        }
    }

    /// The command-line spelling, or why it is refused. `trust-producer` is a
    /// named posture of plan §7.2 that D6 does not permit here.
    pub fn parse(text: &str) -> std::result::Result<Self, String> {
        match text {
            "recheck" => Ok(ImportPosture::Recheck),
            "reuse-verified" => Ok(ImportPosture::ReuseVerified),
            "trust-producer" => Err(
                "import posture `trust-producer` is not implemented: D6 permits `recheck` and the `reuse-verified` carve-out only"
                    .to_owned(),
            ),
            other => Err(format!(
                "unknown import posture `{other}` (expected `recheck` or `reuse-verified`)"
            )),
        }
    }
}

/// The identity of the admission authority whose council admitted a closure.
///
/// A record names the identity whose council admitted the closure, and a binary with
/// any other identity refuses it, so a changed kernel, checker, decoder, council or
/// record code never inherits an earlier verdict. The front doors use
/// [`Self::admission_authority`]: everything that decides an admission, produces a
/// record or re-proves one is this crate or its dependency closure, which
/// [`crate::AUTHORITY`] digests. A rebuild that changes only the elaborator, compiler or
/// runtime keeps its records; metadata activation, which lives above this crate, is
/// re-proved on every reuse by the result root.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckerIdentity(Digest);

const EXECUTABLE_BUFFER_BYTES: usize = 256 * 1024;
const PARALLEL_EXECUTABLE_BUFFER_BYTES: usize = 4 * 1024 * 1024;

impl CheckerIdentity {
    /// The identity of this build's admission authority ([`crate::AUTHORITY`]).
    pub fn admission_authority() -> Self {
        Self::of_authority(crate::AUTHORITY)
    }

    /// The identity named by an authority digest. Its domain differs from
    /// [`Self::of_executable`]'s, so a record keyed by one is never found by the other.
    pub fn of_authority(authority: &str) -> Self {
        let mut hasher = DomainHasher::new(Domain::CacheKey);
        hasher.update(b"fln.checker-identity/2\0");
        hasher.update(
            &u64::try_from(authority.len())
                .unwrap_or(u64::MAX)
                .to_le_bytes(),
        );
        hasher.update(authority.as_bytes());
        CheckerIdentity(hasher.finalize())
    }

    fn executable_hasher(len: usize) -> DomainHasher {
        let mut hasher = DomainHasher::new(Domain::CacheKey);
        hasher.update(b"fln.checker-identity/1\0");
        hasher.update(&u64::try_from(len).unwrap_or(u64::MAX).to_le_bytes());
        hasher
    }

    /// The identity of a binary whose executable bytes are `executable`.
    pub fn of_executable(executable: &[u8]) -> Self {
        let mut hasher = Self::executable_hasher(executable.len());
        hasher.update(executable);
        CheckerIdentity(hasher.finalize())
    }

    /// Stream the same identity as [`Self::of_executable`] with bounded memory.
    /// The length precedes the bytes in the digest, so require exactly that
    /// many bytes followed by EOF before returning an identity.
    pub fn read_executable(reader: impl std::io::Read, len: usize) -> std::io::Result<Self> {
        Self::read_executable_with_jobs(reader, len, 1)
    }

    /// Hash the same byte stream with a caller-supplied worker allowance.
    /// Only fully read windows are split. The reader stays on this thread.
    pub fn read_executable_with_jobs(
        mut reader: impl std::io::Read,
        len: usize,
        jobs: usize,
    ) -> std::io::Result<Self> {
        use std::io::ErrorKind;

        let mut hasher = Self::executable_hasher(len);
        let mut buffer = Vec::new();
        let larger = len.min(PARALLEL_EXECUTABLE_BUFFER_BYTES);
        let capacity = if jobs > 1
            && larger > EXECUTABLE_BUFFER_BYTES
            && buffer.try_reserve_exact(larger).is_ok()
        {
            larger
        } else {
            let capacity = len.min(EXECUTABLE_BUFFER_BYTES);
            buffer.try_reserve_exact(capacity)?;
            capacity
        };
        buffer.resize(capacity, 0);
        let mut remaining = len;
        while remaining != 0 {
            let count = remaining.min(buffer.len());
            let chunk = &mut buffer[..count];
            reader.read_exact(chunk)?;
            hasher.update_parallel_with_limit(chunk, jobs);
            remaining -= count;
        }
        loop {
            match reader.read(&mut [0]) {
                Ok(0) => return Ok(CheckerIdentity(hasher.finalize())),
                Ok(_) => {
                    return Err(std::io::Error::new(
                        ErrorKind::InvalidData,
                        "executable grew while being read",
                    ));
                }
                Err(error) if error.kind() == ErrorKind::Interrupted => continue,
                Err(error) => return Err(error),
            }
        }
    }

    pub fn digest(self) -> Digest {
        self.0
    }
}

/// What one file of a module holds, as [`ImportClosureKey`] sees it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PartDigest {
    bytes: u64,
    digest: Digest,
}

impl PartDigest {
    pub fn of(bytes: &[u8]) -> Self {
        let mut hasher = PartHasher::default();
        hasher.update(bytes);
        hasher.finish()
    }

    /// How many bytes were digested.
    pub fn byte_len(self) -> u64 {
        self.bytes
    }

    pub fn digest(self) -> Digest {
        self.digest
    }
}

/// Makes the [`PartDigest`] of a file that is read in pieces. How it is cut does not matter.
pub struct PartHasher {
    hasher: DomainHasher,
    bytes: u64,
}

impl Default for PartHasher {
    fn default() -> Self {
        let mut hasher = DomainHasher::new(Domain::ArtifactClosureComponent);
        hasher.update(b"fln.olean-part/1\0");
        Self { hasher, bytes: 0 }
    }
}

impl PartHasher {
    pub fn update(&mut self, piece: &[u8]) {
        self.hasher.update(piece);
        self.bytes += piece.len() as u64;
    }

    pub fn finish(self) -> PartDigest {
        PartDigest {
            bytes: self.bytes,
            digest: self.hasher.finalize(),
        }
    }
}

/// An [`OleanModuleInput`] by what its parts hold.
#[derive(Debug, Clone, Copy)]
pub struct ModuleDigests<'a> {
    pub name: &'a Name,
    pub exported: PartDigest,
    pub server: Option<PartDigest>,
    pub private: Option<PartDigest>,
}

impl<'a> ModuleDigests<'a> {
    /// The digests of modules whose bytes are at hand.
    pub fn of(modules: &[OleanModuleInput<'a>]) -> Vec<Self> {
        let parts: Vec<&[u8]> = modules
            .iter()
            .flat_map(|module| {
                [
                    Some(module.artifact),
                    module.server_artifact,
                    module.private_artifact,
                ]
            })
            .flatten()
            .collect();
        let mut digests = digest_parts(&parts).into_iter();
        let mut next = || digests.next().expect("invariant: every part has a digest");
        modules
            .iter()
            .map(|module| Self {
                name: module.name,
                exported: next(),
                server: module.server_artifact.map(|_| next()),
                private: module.private_artifact.map(|_| next()),
            })
            .collect()
    }
}

/// The digest of each part, in their order. A closure of a few hundred megabytes is worth
/// several threads, and the largest parts are begun first so that none of them is left for last.
fn digest_parts(parts: &[&[u8]]) -> Vec<PartDigest> {
    use std::sync::OnceLock;
    use std::sync::atomic::{AtomicUsize, Ordering};
    const WORTH_A_THREAD: usize = 1 << 20;

    let bytes: usize = parts.iter().map(|part| part.len()).sum();
    let threads = std::thread::available_parallelism()
        .map_or(1, usize::from)
        .min(16)
        .min(bytes / WORTH_A_THREAD + 1);
    if threads == 1 {
        return parts.iter().map(|part| PartDigest::of(part)).collect();
    }
    let mut order: Vec<usize> = (0..parts.len()).collect();
    order.sort_by_key(|part| std::cmp::Reverse(parts[*part].len()));
    let next = AtomicUsize::new(0);
    let digests: Vec<OnceLock<PartDigest>> = parts.iter().map(|_| OnceLock::new()).collect();
    let take_part = || {
        while let Some(part) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
            digests[*part].get_or_init(|| PartDigest::of(parts[*part]));
        }
    };
    std::thread::scope(|scope| {
        for _ in 1..threads {
            let started = std::thread::Builder::new()
                .name("fln-part-digest".to_owned())
                .spawn_scoped(scope, take_part);
            // Those that there are, and this thread, go on until all is done.
            if started.is_err() {
                break;
            }
        }
        take_part();
    });
    digests
        .into_iter()
        .zip(parts)
        .map(|(digest, part)| digest.into_inner().unwrap_or_else(|| PartDigest::of(part)))
        .collect()
}

/// The `Domain::CacheKey` digest a record is stored and found under.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ImportClosureKey(pub Digest);

impl ImportClosureKey {
    /// Over every byte of every part of every module (sorted by module name, so the
    /// discovery order of the caller's loader does not matter), the ordered roots
    /// (metadata replay order depends on them), the options, and the checker identity.
    /// Every field is length-prefixed, so no two distinct inputs share an encoding.
    pub fn compute(
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        checker: CheckerIdentity,
    ) -> Self {
        Self::of_digests(&ModuleDigests::of(modules), roots, options, checker)
    }

    /// [`Self::compute`] for a reader that has digested the parts and no longer holds them. It
    /// is the key of the bytes that were digested, whatever the files hold by now.
    pub fn of_digests(
        modules: &[ModuleDigests<'_>],
        roots: &[Name],
        options: &KVMap,
        checker: CheckerIdentity,
    ) -> Self {
        fn count(encoded: &mut Vec<u8>, count: usize) {
            encoded.extend_from_slice(&u64::try_from(count).unwrap_or(u64::MAX).to_le_bytes());
        }
        fn field(encoded: &mut Vec<u8>, bytes: &[u8]) {
            count(encoded, bytes.len());
            encoded.extend_from_slice(bytes);
        }
        let mut encoded = b"fln.import-closure-key/2\0".to_vec();
        encoded.extend_from_slice(&checker.0.0);
        field(&mut encoded, &options.to_canonical_bytes());
        count(&mut encoded, roots.len());
        for root in roots {
            field(&mut encoded, &root.to_canonical_bytes());
        }
        let mut sorted: Vec<(Vec<u8>, &ModuleDigests<'_>)> = modules
            .iter()
            .map(|module| (module.name.to_canonical_bytes(), module))
            .collect();
        sorted.sort_by(|left, right| left.0.cmp(&right.0));
        count(&mut encoded, sorted.len());
        for (name, module) in sorted {
            field(&mut encoded, &name);
            for part in [Some(module.exported), module.server, module.private] {
                match part {
                    Some(part) => {
                        encoded.push(1);
                        encoded.extend_from_slice(&part.bytes.to_le_bytes());
                        encoded.extend_from_slice(&part.digest.0);
                    }
                    None => encoded.push(0),
                }
            }
        }
        ImportClosureKey(fln_hash::domain::hash(Domain::CacheKey, &encoded))
    }

    pub fn digest(self) -> Digest {
        self.0
    }

    pub fn to_hex(self) -> String {
        self.0.to_hex()
    }
}

/// Bytes keyed by [`ImportClosureKey`]. The store holds no trust of its own: whatever it
/// returns is parsed strictly, bound to the key and checker identity, and re-proved.
pub trait ImportReuseStore {
    /// The bytes stored under `key`, `Ok(None)` when there are none.
    fn load(&self, key: ImportClosureKey) -> std::result::Result<Option<Vec<u8>>, String>;
    /// Store `bytes` under `key`, replacing what was there.
    fn save(&self, key: ImportClosureKey, bytes: &[u8]) -> std::result::Result<(), String>;
    /// Fixed directory for sealed `<key>.baseimg` files. This is configuration
    /// only. It must perform no I/O or lookup. A reader may probe this directory
    /// before metadata preflight, but must verify the seal and limits before
    /// loading the record. Stores with custom naming should leave this unset.
    fn base_image_directory(&self) -> Option<&std::path::Path> {
        None
    }
    /// Custom path for a sealed `fln.baseimg/1` image. Only consulted after
    /// metadata preflight, when no fixed directory is configured. Returning
    /// `None` for both options disables base images.
    fn base_image_path(&self, _key: ImportClosureKey) -> Option<std::path::PathBuf> {
        None
    }
}

/// Why a record was not used. Each refusal leaves the caller to re-admit through the
/// council; none is a verdict about the imported declarations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImportReuseRefusal {
    /// The bytes are not a well-formed record of this schema.
    Malformed(&'static str),
    /// The record's seal does not match its body: truncated or corrupted.
    Seal,
    /// The record was found under a key it does not carry.
    Key,
    /// The record was made by a binary with another checker identity.
    CheckerIdentity,
    /// The base engine is not empty; records describe admission into an empty base.
    NonEmptyBase,
    /// The closure no longer decodes under this run's limits.
    Decode(Box<OleanCheckError>),
    /// The record's modules are not this closure's modules in its checking order.
    ModuleInventory,
    /// The record's checker rows do not cover each module's declarations exactly once.
    Rows,
    /// A rebuilt logical root differs from the admitted one.
    Root {
        at: &'static str,
        module: Option<Name>,
    },
    /// A council admission that cannot be written as a record.
    Unrecordable(&'static str),
}

impl ImportReuseRefusal {
    /// A short stable code for reports.
    pub fn code(&self) -> String {
        match self {
            ImportReuseRefusal::Malformed(_) => "malformed".to_owned(),
            ImportReuseRefusal::Seal => "seal".to_owned(),
            ImportReuseRefusal::Key => "key".to_owned(),
            ImportReuseRefusal::CheckerIdentity => "checker-identity".to_owned(),
            ImportReuseRefusal::NonEmptyBase => "non-empty-base".to_owned(),
            ImportReuseRefusal::Decode(_) => "decode".to_owned(),
            ImportReuseRefusal::ModuleInventory => "module-inventory".to_owned(),
            ImportReuseRefusal::Rows => "rows".to_owned(),
            ImportReuseRefusal::Root { at, .. } => format!("root-{at}"),
            ImportReuseRefusal::Unrecordable(_) => "unrecordable".to_owned(),
        }
    }
}

impl std::fmt::Display for ImportReuseRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ImportReuseRefusal::Malformed(reason) => write!(f, "malformed record: {reason}"),
            ImportReuseRefusal::Seal => f.write_str("record seal does not match its body"),
            ImportReuseRefusal::Key => f.write_str("record carries another closure key"),
            ImportReuseRefusal::CheckerIdentity => {
                f.write_str("record was made by another checker identity")
            }
            ImportReuseRefusal::NonEmptyBase => {
                f.write_str("records describe admission into an empty base")
            }
            ImportReuseRefusal::Decode(error) => write!(f, "closure does not decode: {error}"),
            ImportReuseRefusal::ModuleInventory => {
                f.write_str("record modules differ from the closure's checking order")
            }
            ImportReuseRefusal::Rows => {
                f.write_str("record checker rows do not cover the declarations exactly once")
            }
            ImportReuseRefusal::Root { at, module } => match module {
                Some(module) => write!(
                    f,
                    "rebuilt {at} logical root of {} differs from the admitted one",
                    module.to_display_string()
                ),
                None => write!(f, "rebuilt {at} logical root differs from the admitted one"),
            },
            ImportReuseRefusal::Unrecordable(reason) => {
                write!(f, "admission cannot be recorded: {reason}")
            }
        }
    }
}

/// Version 2: the recorded roots are over Merkle `DeclContent` digests
/// ("decl-content-dag/1", bead fln-merkle-decl-digest-80ni). A version-1 record's roots
/// are over the retired tree digests, so it is refused by its schema line rather than
/// left to fail on a root comparison.
pub const RECORD_SCHEMA: &str = "fln.import-reuse-record/2";
const RECORD_SEAL_PREFIX: &[u8] = b"fln.import-reuse-record-seal/1\0";
/// The checker-row schemas a record can carry, one letter each: the `.olean` council's
/// own and the independent checker's admission observation. An admission with a row of
/// any other schema is not recordable, so a new schema is never stored as an old one.
const CHECKER_ROW_SCHEMAS: [(char, &str); 2] = [
    ('v', "fln-checker/v1"),
    ('k', fln_checker::admit::ADMISSION_SCHEMA),
];

fn schema_code(schema: &str) -> Option<char> {
    CHECKER_ROW_SCHEMAS
        .iter()
        .find(|(_, known)| *known == schema)
        .map(|(code, _)| *code)
}

fn schema_of(code: char) -> Option<&'static str> {
    CHECKER_ROW_SCHEMAS
        .iter()
        .find(|(known, _)| *known == code)
        .map(|(_, schema)| *schema)
}

/// What the council's admission of one closure reached, as the re-proof needs it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportReuseRecord {
    pub key: Digest,
    pub checker: Digest,
    pub base_root: Digest,
    pub declaration_root: Digest,
    pub result_root: Digest,
    pub modules: Vec<RecordedModule>,
}

/// A record before metadata activation: every field but the result root, which only the
/// activated import can supply ([`ImportReuseRecord::draft`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordDraft(ImportReuseRecord);

impl RecordDraft {
    pub fn complete(self, result_root: LogicalRoot) -> ImportReuseRecord {
        ImportReuseRecord {
            result_root: result_root.0,
            ..self.0
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedModule {
    /// Canonical bytes of the module name.
    pub name: Vec<u8>,
    pub base_root: Digest,
    pub result_root: Digest,
    /// The council's checker rows in its order: an index into the module's decoded
    /// declaration table, and the agreement (schema and admission ground) it reported.
    pub rows: Vec<(usize, CheckerAgreement)>,
}

/// One letter per admission ground. Exhaustive in both directions, so a new ground
/// fails to compile here rather than being recorded as an old one.
fn ground_code(ground: CheckerAdmissionGround) -> char {
    match ground {
        CheckerAdmissionGround::AxiomPreamble => 'a',
        CheckerAdmissionGround::BodyCheckedAgainstDeclaredType => 'b',
        CheckerAdmissionGround::QuotientPrimitiveChecked => 'q',
        CheckerAdmissionGround::InductiveNonrecursiveChecked => 'i',
        CheckerAdmissionGround::UnsafeQuarantine => 'u',
        CheckerAdmissionGround::PartialQuarantine => 'p',
    }
}

fn ground_of(code: char) -> Option<CheckerAdmissionGround> {
    Some(match code {
        'a' => CheckerAdmissionGround::AxiomPreamble,
        'b' => CheckerAdmissionGround::BodyCheckedAgainstDeclaredType,
        'q' => CheckerAdmissionGround::QuotientPrimitiveChecked,
        'i' => CheckerAdmissionGround::InductiveNonrecursiveChecked,
        'u' => CheckerAdmissionGround::UnsafeQuarantine,
        'p' => CheckerAdmissionGround::PartialQuarantine,
        _ => return None,
    })
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        out.push(char::from_digit(u32::from(byte >> 4), 16).unwrap_or('0'));
        out.push(char::from_digit(u32::from(byte & 0xf), 16).unwrap_or('0'));
    }
    out
}

fn unhex(text: &str) -> Option<Vec<u8>> {
    let digit = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let (pairs, odd) = text.as_bytes().as_chunks::<2>();
    if !odd.is_empty() {
        return None;
    }
    pairs
        .iter()
        .map(|&[high, low]| Some((digit(high)? << 4) | digit(low)?))
        .collect()
}

fn digest_of(text: &str) -> Option<Digest> {
    let bytes = unhex(text)?;
    Some(Digest(bytes.try_into().ok()?))
}

pub fn seal(body: &[u8]) -> Digest {
    let mut hasher = DomainHasher::new(Domain::CacheKey);
    hasher.update(RECORD_SEAL_PREFIX);
    hasher.update(body);
    hasher.finalize()
}

/// A separate key space for one module and its declared import closure. Dependency
/// keys are in the artifact's import order and already bind their own dependencies,
/// so each raw artifact is hashed once rather than once per importing module.
pub fn module_reuse_key(
    module: &OleanModuleInput<'_>,
    dependencies: &[ImportClosureKey],
    options: &KVMap,
    checker: CheckerIdentity,
) -> ImportClosureKey {
    let mut hasher = DomainHasher::new(Domain::CacheKey);
    hasher.update(b"fln.import-module-reuse-key/1\0");
    hasher.update(&checker.0.0);
    let mut field = |bytes: &[u8]| {
        hasher.update(&u64::try_from(bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
        hasher.update(bytes);
    };
    field(&options.to_canonical_bytes());
    field(&module.name.to_canonical_bytes());
    field(module.artifact);
    for part in [module.server_artifact, module.private_artifact] {
        match part {
            Some(bytes) => {
                field(&[1]);
                field(bytes);
            }
            None => field(&[0]),
        }
    }
    field(
        &u64::try_from(dependencies.len())
            .unwrap_or(u64::MAX)
            .to_le_bytes(),
    );
    for dependency in dependencies {
        field(&dependency.0.0);
    }
    ImportClosureKey(hasher.finalize())
}

/// Module records deliberately cannot be parsed as whole-closure records. Their
/// base/result roots describe the module's OWN import closure, not its position in
/// a larger request. The inner declaration root covers every decoded constant,
/// including a subsuming repeat whose body is not retained in the environment.
pub const MODULE_RECORD_PREFIX: &[u8] = b"fln.import-module-reuse-record/1\n";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleReuseRecord(pub ImportReuseRecord);

impl ModuleReuseRecord {
    fn from_checked(
        name: &Name,
        checked: &CheckedOlean,
        key: ImportClosureKey,
        checker: CheckerIdentity,
        content_root: LogicalRoot,
    ) -> std::result::Result<Self, ImportReuseRefusal> {
        check_environment_recordable(&checked.engine.environment)?;
        let module = RecordedModule::from_checked(
            name,
            &checked.decoded,
            &checked.declarations,
            checked.base_logical_root,
            checked.result_logical_root,
        )?;
        Ok(Self(ImportReuseRecord {
            key: key.0,
            checker: checker.0,
            base_root: checked.base_logical_root.0,
            declaration_root: content_root.0,
            result_root: checked.result_logical_root.0,
            modules: vec![module],
        }))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = MODULE_RECORD_PREFIX.to_vec();
        bytes.extend(self.0.to_bytes());
        bytes
    }

    pub fn parse(bytes: &[u8]) -> std::result::Result<Self, ImportReuseRefusal> {
        let body = bytes
            .strip_prefix(MODULE_RECORD_PREFIX)
            .ok_or(ImportReuseRefusal::Malformed("module record schema"))?;
        let record = ImportReuseRecord::parse(body)?;
        let [module] = record.modules.as_slice() else {
            return Err(ImportReuseRefusal::ModuleInventory);
        };
        if module.base_root != record.base_root || module.result_root != record.result_root {
            return Err(ImportReuseRefusal::Malformed("module context roots"));
        }
        Ok(Self(record))
    }
}

impl RecordedModule {
    fn from_checked(
        name: &Name,
        decoded: &DecodedOlean,
        declarations: &[OleanCheckedDeclaration],
        base: LogicalRoot,
        result: LogicalRoot,
    ) -> std::result::Result<Self, ImportReuseRefusal> {
        let mut index = BTreeMap::new();
        for (at, constant) in decoded.constants.iter().enumerate() {
            if index.insert(constant.name(), at).is_some() {
                return Err(ImportReuseRefusal::Unrecordable(
                    "a module declares one name twice",
                ));
            }
        }
        let mut rows = Vec::with_capacity(declarations.len());
        let mut seen = BTreeSet::new();
        for row in declarations {
            let Some(agreement) = row.checker else {
                return Err(ImportReuseRefusal::Unrecordable(
                    "a policy-skipped declaration cannot be recorded for import reuse",
                ));
            };
            if row
                .policy_decision
                .is_some_and(|decision| decision.policy != VerificationPolicy::Release)
            {
                return Err(ImportReuseRefusal::Unrecordable(
                    "only release-policy admissions can be recorded for import reuse",
                ));
            }
            if schema_code(agreement.schema).is_none() {
                return Err(ImportReuseRefusal::Unrecordable(
                    "a checker row carries an unknown schema",
                ));
            }
            let Some(&at) = index.get(&row.name) else {
                return Err(ImportReuseRefusal::Unrecordable(
                    "a checker row names no declaration of its module",
                ));
            };
            if !seen.insert(at) {
                return Err(ImportReuseRefusal::Unrecordable(
                    "two checker rows name one declaration",
                ));
            }
            rows.push((at, agreement));
        }
        if rows.len() != decoded.constants.len() {
            return Err(ImportReuseRefusal::Unrecordable(
                "checker rows do not cover every declaration",
            ));
        }
        Ok(Self {
            name: name.to_canonical_bytes(),
            base_root: base.0,
            result_root: result.0,
            rows,
        })
    }
}

fn release_policy_decisions(
    before: &Environment,
    after: &Environment,
    decoded: &DecodedOlean,
) -> Option<BTreeMap<Name, Option<CheckerSelectionDecision>>> {
    let mut decisions = BTreeMap::new();
    let mut new_constants = Vec::new();
    let mut owners = BTreeMap::new();
    for info in &decoded.constants {
        if let Some(existing) = before.find(info.name()) {
            let decision = if *existing == *info {
                None
            } else {
                match info {
                    ConstantInfo::Thm(theorem) => Some(CheckerPolicyV1.decide(
                        VerificationPolicy::Release,
                        declaration_content_digest(&Declaration::Thm(theorem.clone())),
                        CheckerRiskProfile::none(),
                    )),
                    ConstantInfo::Axiom(_) => None,
                    _ => return None,
                }
            };
            decisions.insert(info.name().clone(), decision);
            continue;
        }
        owners.insert(info.name().clone(), new_constants.len());
        new_constants.push(info.clone());
    }
    let (units, _) = build_olean_declaration_units(&new_constants, &owners).ok()?;
    for unit in units {
        let decision = CheckerPolicyV1.decide(
            VerificationPolicy::Release,
            published_declaration_content_digest(after, &unit.declaration),
            CheckerRiskProfile::none(),
        );
        for name in unit.names {
            decisions.insert(name, Some(decision));
        }
    }
    Some(decisions)
}

/// `measured` are the measurements of the constants in their order ([`measure_closure`]).
fn module_content_root(
    decoded: &DecodedOlean,
    measured: &[Outcome<MeasuredDeclaration>],
    options: &KVMap,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<LogicalRoot> {
    let mut pairs = Vec::with_capacity(decoded.constants.len());
    for (index, info) in decoded.constants.iter().enumerate() {
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Outcome::Inconclusive(Inconclusive::cancelled("import-reuse/module-content"));
        }
        let digest = match measured.get(index) {
            Some(Outcome::Complete(measured)) => measured.content_digest(),
            _ => Environment::decl_content_digest(info),
        };
        pairs.push((info.name().to_canonical_bytes(), digest));
    }
    pairs.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    Outcome::Complete(fln_hash::root::declaration_root(
        pairs.len(),
        pairs.iter().map(|(name, digest)| (name.as_slice(), digest)),
        Some(options),
    ))
}

/// Environment projection checked by the import-reuse writer so an
/// assumption-bearing environment can never be serialized into a reuse record
/// (bead `fln-provisional-frontier-vf32`, FL-INV-02).
pub trait CheckedEnvironment {
    fn environment_ref(&self) -> &Environment;
}

impl CheckedEnvironment for Admitted {
    fn environment_ref(&self) -> &Environment {
        &self.environment
    }
}

/// Refuse any assumption-bearing environment at the import-reuse writer boundary
/// (not only in callers).
pub fn check_environment_recordable(
    environment: &Environment,
) -> std::result::Result<(), ImportReuseRefusal> {
    if environment.has_assumptions() {
        return Err(ImportReuseRefusal::Unrecordable(
            "assumption-bearing environment cannot be recorded for import reuse",
        ));
    }
    Ok(())
}

impl ImportReuseRecord {
    /// The record of a council admission that has just completed under `key`.
    ///
    /// Refused when the admission is not over an empty base, carries provisional
    /// assumptions, or when a checker row cannot be bound to exactly one
    /// declaration of its module.
    pub fn from_admission<I: AdmittedImport>(
        key: ImportClosureKey,
        checker: CheckerIdentity,
        options: &KVMap,
        import: &I,
    ) -> std::result::Result<Self, ImportReuseRefusal>
    where
        I::Engine: CheckedEnvironment,
    {
        Ok(Self::draft(key, checker, options, import.checked())?
            .complete(import.result_logical_root()))
    }

    /// Everything a record says about the council's admission, read from the checked set
    /// this module produced, before the host activates metadata over it. Only the result
    /// root, which a reuse re-proves against the host's own activation, is left to the host:
    /// a host never supplies what a record attests about declarations.
    pub fn draft<E: CheckedEnvironment>(
        key: ImportClosureKey,
        checker: CheckerIdentity,
        options: &KVMap,
        checked: &CheckedOleanSet<E>,
    ) -> std::result::Result<RecordDraft, ImportReuseRefusal> {
        check_environment_recordable(checked.engine.environment_ref())?;
        if checked.base_logical_root != Environment::new().logical_root(options) {
            return Err(ImportReuseRefusal::Unrecordable(
                "the admission was not over an empty base",
            ));
        }
        let mut modules = Vec::with_capacity(checked.modules.len());
        for module in &checked.modules {
            modules.push(RecordedModule::from_checked(
                &module.name,
                &module.decoded,
                &module.declarations,
                module.base_logical_root,
                module.result_logical_root,
            )?);
        }
        Ok(RecordDraft(ImportReuseRecord {
            key: key.0,
            checker: checker.0,
            base_root: checked.base_logical_root.0,
            declaration_root: checked.result_logical_root.0,
            // Replaced by `RecordDraft::complete`; a draft is never stored.
            result_root: checked.result_logical_root.0,
            modules,
        }))
    }

    pub fn key(&self) -> ImportClosureKey {
        ImportClosureKey(self.key)
    }

    /// Line-oriented ASCII, sealed by a digest over everything before the seal line.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut body = String::new();
        let mut line = |text: String| {
            body.push_str(&text);
            body.push('\n');
        };
        line(RECORD_SCHEMA.to_owned());
        line(format!("key {}", self.key.to_hex()));
        line(format!("checker {}", self.checker.to_hex()));
        line(format!("base-root {}", self.base_root.to_hex()));
        line(format!(
            "declaration-root {}",
            self.declaration_root.to_hex()
        ));
        line(format!("result-root {}", self.result_root.to_hex()));
        line(format!("modules {}", self.modules.len()));
        for module in &self.modules {
            // Rows were admitted to a record only with a known schema, so the
            // placeholder never appears in a record `from_admission` made.
            let rows = if module.rows.is_empty() {
                "-".to_owned()
            } else {
                module
                    .rows
                    .iter()
                    .map(|(at, agreement)| {
                        format!(
                            "{at}{}{}",
                            schema_code(agreement.schema).unwrap_or('?'),
                            ground_code(agreement.ground)
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(",")
            };
            line(format!(
                "module {} {} {} {} {rows}",
                hex(&module.name),
                module.base_root.to_hex(),
                module.result_root.to_hex(),
                module.rows.len(),
            ));
        }
        let sealed = seal(body.as_bytes());
        body.push_str(&format!("seal {}\n", sealed.to_hex()));
        body.into_bytes()
    }

    /// Strict inverse of [`Self::to_bytes`]: every line, count, digest and row is
    /// checked, and the seal must match the body. Never panics on any input.
    pub fn parse(bytes: &[u8]) -> std::result::Result<Self, ImportReuseRefusal> {
        let malformed = ImportReuseRefusal::Malformed;
        let text = std::str::from_utf8(bytes).map_err(|_| malformed("not UTF-8"))?;
        let body_end = text
            .strip_suffix('\n')
            .and_then(|without| without.rfind('\n'))
            .map(|at| at + 1)
            .ok_or(malformed("no seal line"))?;
        let (body, seal_line) = text.split_at(body_end);
        let sealed = seal_line
            .strip_prefix("seal ")
            .and_then(|rest| rest.strip_suffix('\n'))
            .and_then(digest_of)
            .ok_or(malformed("bad seal line"))?;
        if seal(body.as_bytes()) != sealed {
            return Err(ImportReuseRefusal::Seal);
        }
        let mut lines = body.lines();
        let mut next = |what: &'static str| lines.next().ok_or(malformed(what));
        if next("schema")? != RECORD_SCHEMA {
            return Err(malformed("unknown schema"));
        }
        let digest_line = |line: &str, name: &'static str| {
            line.strip_prefix(name)
                .and_then(|rest| rest.strip_prefix(' '))
                .and_then(digest_of)
                .ok_or(malformed(name))
        };
        let key = digest_line(next("key")?, "key")?;
        let checker = digest_line(next("checker")?, "checker")?;
        let base_root = digest_line(next("base-root")?, "base-root")?;
        let declaration_root = digest_line(next("declaration-root")?, "declaration-root")?;
        let result_root = digest_line(next("result-root")?, "result-root")?;
        let count: usize = next("modules")?
            .strip_prefix("modules ")
            .and_then(|count| count.parse().ok())
            .ok_or(malformed("modules"))?;
        if count > bytes.len() {
            return Err(malformed("module count exceeds the record"));
        }
        let mut modules = Vec::with_capacity(count);
        for _ in 0..count {
            let line = next("module")?;
            let fields: Vec<&str> = line.split(' ').collect();
            let [tag, name, base, result, rows_count, rows] = fields.as_slice() else {
                return Err(malformed("module line"));
            };
            if *tag != "module" {
                return Err(malformed("module line"));
            }
            let name = unhex(name).ok_or(malformed("module name"))?;
            let base_root = digest_of(base).ok_or(malformed("module base root"))?;
            let result_root = digest_of(result).ok_or(malformed("module result root"))?;
            let rows_count: usize = rows_count.parse().map_err(|_| malformed("row count"))?;
            let rows: Vec<(usize, CheckerAgreement)> = if *rows == "-" {
                Vec::new()
            } else {
                rows.split(',')
                    .map(|row| {
                        let ground = row.chars().last()?;
                        let row = row.strip_suffix(ground)?;
                        let schema = row.chars().last()?;
                        let at = row.strip_suffix(schema)?;
                        if at.is_empty() || !at.bytes().all(|b| b.is_ascii_digit()) {
                            return None;
                        }
                        Some((
                            at.parse().ok()?,
                            CheckerAgreement {
                                schema: schema_of(schema)?,
                                ground: ground_of(ground)?,
                            },
                        ))
                    })
                    .collect::<Option<_>>()
                    .ok_or(malformed("checker row"))?
            };
            if rows.len() != rows_count {
                return Err(malformed("row count"));
            }
            modules.push(RecordedModule {
                name,
                base_root,
                result_root,
                rows,
            });
        }
        if next("end").is_ok() {
            return Err(malformed("trailing lines"));
        }
        Ok(ImportReuseRecord {
            key,
            checker,
            base_root,
            declaration_root,
            result_root,
            modules,
        })
    }

    /// Plant a different value in one root, for the negative tests of the re-proof.
    pub fn with_declaration_root(mut self, root: Digest) -> Self {
        self.declaration_root = root;
        self
    }

    pub fn with_key(mut self, key: ImportClosureKey) -> Self {
        self.key = key.0;
        self
    }
}

/// How the closure's environment was obtained.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportAdmission {
    /// K1 and the independent checker admitted every declaration in this run.
    Council,
    /// A record of an earlier council admission was rebuilt and re-proved.
    Reused,
    /// Some modules were re-proved from records and the council checked the rest.
    Composed,
}

impl ImportAdmission {
    pub const fn as_str(self) -> &'static str {
        match self {
            ImportAdmission::Council => "council",
            ImportAdmission::Reused => "reused",
            ImportAdmission::Composed => "composed",
        }
    }
}

/// What the store had for the key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordLookup {
    /// `recheck`: the store is never consulted.
    NotConsulted,
    /// `reuse-verified` was asked for, but no checker identity or store exists.
    Unavailable(String),
    /// Nothing is stored under the key.
    Absent,
    /// The store could not be read.
    Unreadable(String),
    /// A record was found and refused; the council ran instead.
    Refused(ImportReuseRefusal),
    /// A record was found, rebuilt and re-proved.
    Hit,
}

impl RecordLookup {
    /// `None` when the store was not consulted.
    pub fn code(&self) -> Option<String> {
        match self {
            RecordLookup::NotConsulted => None,
            RecordLookup::Unavailable(_) => Some("unavailable".to_owned()),
            RecordLookup::Absent => Some("absent".to_owned()),
            RecordLookup::Unreadable(_) => Some("unreadable".to_owned()),
            RecordLookup::Refused(refusal) => Some(format!("refused:{}", refusal.code())),
            RecordLookup::Hit => Some("hit".to_owned()),
        }
    }
}

/// What happened to the record of a council admission made under `reuse-verified`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordWrite {
    /// Nothing to write: `recheck`, or the record was reused.
    NotAttempted,
    Stored,
    Failed(String),
    Unrecordable(ImportReuseRefusal),
}

impl RecordWrite {
    pub fn code(&self) -> Option<&'static str> {
        match self {
            RecordWrite::NotAttempted => None,
            RecordWrite::Stored => Some("stored"),
            RecordWrite::Failed(_) => Some("failed"),
            RecordWrite::Unrecordable(_) => Some("unrecordable"),
        }
    }
}

/// Every output of a front door that imports `.olean` modules carries this.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportPostureReport {
    pub posture: ImportPosture,
    pub admission: ImportAdmission,
    /// Present whenever `reuse-verified` was established.
    pub key: Option<ImportClosureKey>,
    pub record: RecordLookup,
    pub record_write: RecordWrite,
    /// Modules whose earlier council admission was re-proved in this run.
    pub reused_modules: usize,
    /// Modules handed to K1 and the independent checker in this run.
    pub council_modules: usize,
}

/// What `reuse-verified` needs: who is checking, and where records live.
pub struct ReuseVerified<'a> {
    pub checker: CheckerIdentity,
    pub store: &'a dyn ImportReuseStore,
}

/// The posture a front door asks for.
pub enum ImportPostureRequest<'a> {
    Recheck,
    ReuseVerified(ReuseVerified<'a>),
    /// `reuse-verified` was asked for, but no checker identity or store could be
    /// established. The council runs, and the report says why.
    ReuseUnavailable(String),
}

/// A reused closure, or why its record was refused.
#[derive(Debug)]
pub enum ImportReuse<I> {
    Reused(Box<I>),
    Refused(ImportReuseRefusal),
}

type ImportResult<T, E> = std::result::Result<T, E>;

pub struct ComposedModules<E = Admitted> {
    pub checked: CheckedOleanSet<E>,
    pub records: Vec<(ImportClosureKey, ModuleReuseRecord)>,
    pub unrecordable: Option<ImportReuseRefusal>,
    pub reused: usize,
}

impl<E> ComposedModules<E> {
    /// The same composition around another representation of its successor engine.
    pub fn map_engine<F>(self, map: impl FnOnce(E) -> F) -> ComposedModules<F> {
        ComposedModules {
            checked: self.checked.map_engine(map),
            records: self.records,
            unrecordable: self.unrecordable,
            reused: self.reused,
        }
    }
}

/// A module keeps only its declared import world while its council is running.
/// Record storage stays on the coordinator; workers never need a shared store.
struct ComposedModuleContext {
    index: usize,
    name: Name,
    engine: Admitted,
    key: ImportClosureKey,
    content_root: LogicalRoot,
}

struct ComposedCouncilJob<'a> {
    context: ComposedModuleContext,
    decoded: DecodedOlean,
    parts: Vec<&'a [u8]>,
}

type ComposedCouncilResult = Result<Outcome<CheckedOlean>, OleanCheckError>;

struct ComposedModuleDone {
    context: ComposedModuleContext,
    result: ComposedCouncilResult,
    reused: bool,
}

struct ComposedModuleAdmission {
    scheduled: ScheduledOleanModule,
    engine: Admitted,
    record: Option<Result<(ImportClosureKey, ModuleReuseRecord), ImportReuseRefusal>>,
}

impl ComposedModuleContext {
    fn retain(
        self,
        checked: CheckedOlean,
        reused: bool,
        checker: CheckerIdentity,
        limits: OleanCheckLimits,
    ) -> Result<ComposedModuleAdmission, OleanCheckError> {
        let record = (!reused).then(|| {
            ModuleReuseRecord::from_checked(
                &self.name,
                &checked,
                self.key,
                checker,
                self.content_root,
            )
            .map(|record| (self.key, record))
        });
        let mut admitted = Vec::new();
        let mut closure_digests = Vec::with_capacity(checked.decoded.constants.len());
        for info in &checked.decoded.constants {
            let Some(entry) = checked.engine.environment.entry(info.name()) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "a checked module reuse constant has no environment entry",
                });
            };
            closure_digests.push(Some(entry.digest()));
            if !self.engine.environment.contains(info.name()) {
                admitted.push(entry);
            }
        }
        let checker_entries = if reused {
            BTreeMap::new()
        } else {
            frontier_checker_entries(&checked.engine, &admitted, limits)
        };
        let mut engine = checked.engine;
        let mut imported = (*engine.imported_modules).clone();
        imported.insert(self.name.clone());
        engine.imported_modules = std::sync::Arc::new(imported);
        let module = std::sync::Arc::new(FrontierAccepted {
            index: self.index,
            position: self.index,
            name: self.name,
            admitted,
        });
        Ok(ComposedModuleAdmission {
            scheduled: ScheduledOleanModule {
                module,
                decoded: checked.decoded,
                declarations: checked.declarations,
                closure_digests,
                checker_entries: Some(checker_entries),
            },
            engine,
            record,
        })
    }
}

/// Dispatch a bounded ready batch before joining any worker. Joining in dispatch
/// order does not choose the import's answer: a later ready module can fail before
/// an earlier dependent module is ready, so the coordinator retains that failure.
fn run_composed_councils(
    jobs: Vec<ComposedCouncilJob<'_>>,
    limits: ImportCouncilLimits,
    council: &(impl Fn(&Name, &Admitted, DecodedOlean) -> ComposedCouncilResult + Sync),
) -> Result<Vec<ComposedModuleDone>, OleanCheckError> {
    let check = |job: ComposedCouncilJob<'_>| {
        let ComposedCouncilJob {
            context,
            mut decoded,
            parts,
        } = job;
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // The independent seat reads the original bytes itself only for
            // misses. A primary decode never stands in for that reading.
            decoded.independent = super::checker_reading(
                &parts,
                &decoded.module,
                limits.check.decode,
                CheckerReading::Read,
            )
            .map_err(|error| OleanCheckError::ModuleDecode {
                module: context.name.clone(),
                error,
            })?;
            council(&context.name, &context.engine, decoded)
        }))
        .unwrap_or_else(|payload| Err(frontier_unwound(payload)));
        ComposedModuleDone {
            context,
            result,
            reused: false,
        }
    };
    if limits.jobs.threads.get() == 1 {
        return Ok(jobs.into_iter().map(check).collect());
    }
    std::thread::scope(|scope| {
        let mut workers = Vec::with_capacity(jobs.len());
        for job in jobs {
            let check = &check;
            workers.push(
                std::thread::Builder::new()
                    .name(format!("fln-import-reuse-{}", job.context.index))
                    .stack_size(limits.jobs.worker_stack_bytes)
                    .spawn_scoped(scope, move || check(job))
                    .map_err(|_| OleanCheckError::InternalInvariant {
                        detail: "could not start a module reuse council worker",
                    })?,
            );
        }
        workers
            .into_iter()
            .map(|worker| worker.join().map_err(frontier_unwound))
            .collect()
    })
}

impl Admitted {
    /// [`Engine::import_olean_modules_for_source_with_cancel`] under an explicit posture.
    ///
    /// `Recheck` is exactly the council import and never touches a store.
    /// `ReuseVerified` looks the closure up by [`ImportClosureKey`]; a found record is
    /// re-proved (rebuilt by the D6 carve-out in this module) and used only if every
    /// root matches; anything else runs the council and records its admission.
    #[allow(clippy::too_many_arguments)]
    pub fn import_olean_modules_with_posture<H: ImportHost>(
        &self,
        host: &H,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: ImportCouncilLimits,
        posture: ImportPostureRequest<'_>,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> ImportResult<Outcome<(H::Import, ImportPostureReport)>, H::Error> {
        let council = |report: ImportPostureReport| -> ImportResult<
            Outcome<(H::Import, ImportPostureReport)>,
            H::Error,
        > {
            Ok(self
                .import_olean_modules_for_source_with_cancel(
                    host,
                    modules,
                    roots,
                    options,
                    limits,
                    cancellation,
                )?
                .map_complete(|import| (import, report)))
        };
        let reuse = match posture {
            ImportPostureRequest::Recheck => {
                return council(ImportPostureReport {
                    posture: ImportPosture::Recheck,
                    admission: ImportAdmission::Council,
                    key: None,
                    record: RecordLookup::NotConsulted,
                    record_write: RecordWrite::NotAttempted,
                    reused_modules: 0,
                    council_modules: modules.len(),
                });
            }
            ImportPostureRequest::ReuseUnavailable(reason) => {
                return council(ImportPostureReport {
                    posture: ImportPosture::ReuseVerified,
                    admission: ImportAdmission::Council,
                    key: None,
                    record: RecordLookup::Unavailable(reason),
                    record_write: RecordWrite::NotAttempted,
                    reused_modules: 0,
                    council_modules: modules.len(),
                });
            }
            ImportPostureRequest::ReuseVerified(reuse) => reuse,
        };
        if roots.is_empty() {
            return Err(ImportCouncilError::EmptyRoots.into());
        }
        if roots.len() > limits.max_roots {
            return Err(ImportCouncilError::Limit("import roots").into());
        }
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "import-reuse/before-key",
            )));
        }
        let key = ImportClosureKey::compute(modules, roots, options, reuse.checker);
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "import-reuse/after-key",
            )));
        }
        let record = match reuse.store.load(key) {
            Ok(None) => RecordLookup::Absent,
            Err(error) => RecordLookup::Unreadable(error),
            Ok(Some(bytes)) => match ImportReuseRecord::parse(&bytes) {
                Err(refusal) => RecordLookup::Refused(refusal),
                Ok(record) => match self.reuse_recorded_closure(
                    host,
                    modules,
                    roots,
                    options,
                    limits,
                    key,
                    reuse.checker,
                    &record,
                    cancellation,
                )? {
                    Outcome::Complete(ImportReuse::Reused(import)) => {
                        return Ok(Outcome::Complete((
                            *import,
                            ImportPostureReport {
                                posture: ImportPosture::ReuseVerified,
                                admission: ImportAdmission::Reused,
                                key: Some(key),
                                record: RecordLookup::Hit,
                                record_write: RecordWrite::NotAttempted,
                                reused_modules: modules.len(),
                                council_modules: 0,
                            },
                        )));
                    }
                    Outcome::Complete(ImportReuse::Refused(refusal)) => {
                        RecordLookup::Refused(refusal)
                    }
                    Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                    Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                },
            },
        };
        let composed = match self
            .compose_recorded_modules(modules, options, limits, &reuse, cancellation)
            .map_err(|error| H::Error::from(ImportCouncilError::Check(Box::new(error))))?
        {
            Outcome::Complete(composed) => composed,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        // The whole-closure record is drafted here, from the set this module checked or
        // composed, before the host sees it; only the result root comes from activation.
        let (checked, module_records, unrecordable, reused_modules) = match composed {
            Some(composed) => (
                composed.checked,
                composed.records,
                composed.unrecordable,
                composed.reused,
            ),
            None => match self.council_checked(modules, roots, options, limits, cancellation)? {
                Outcome::Complete(checked) => (checked, Vec::new(), None, 0),
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            },
        };
        let draft = ImportReuseRecord::draft(key, reuse.checker, options, &checked);
        // Module records certify only the completed council in each module's own
        // declared import world. A later activation failure does not invalidate
        // those admissions: retrying re-proves them and activates metadata again.
        // Nothing is stored when composition fails or falls back to an ambient
        // legacy council, which cannot supply these narrower records.
        let mut module_write_failure = None;
        for (module_key, made) in module_records {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "import-reuse/module-record",
                )));
            }
            if let Err(error) = reuse.store.save(module_key, &made.to_bytes()) {
                module_write_failure = Some(error);
            }
        }
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "import-reuse/activate",
            )));
        }
        let admitted = host.activate(checked, modules, roots, options, cancellation)?;
        let import = match admitted {
            Outcome::Complete(import) => import,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "import-reuse/record",
            )));
        }
        // Only complete metadata activation can publish the whole-closure record
        // and its result root. Module checkpoints above make no such claim.
        // Storage is optional; failures do not change the import's logical result.
        let mut record_write = match draft {
            Err(refusal) => RecordWrite::Unrecordable(refusal),
            Ok(draft) => {
                let made = draft.complete(import.result_logical_root());
                match reuse.store.save(key, &made.to_bytes()) {
                    Ok(()) => RecordWrite::Stored,
                    Err(error) => RecordWrite::Failed(error),
                }
            }
        };
        if let Some(error) = module_write_failure {
            record_write = RecordWrite::Failed(error);
        }
        if let Some(refusal) = unrecordable
            && !matches!(record_write, RecordWrite::Failed(_))
        {
            record_write = RecordWrite::Unrecordable(refusal);
        }
        let council_modules = modules.len().saturating_sub(reused_modules);
        let admission = match (reused_modules, council_modules) {
            (0, _) => ImportAdmission::Council,
            (_, 0) => ImportAdmission::Reused,
            _ => ImportAdmission::Composed,
        };
        Ok(Outcome::Complete((
            import,
            ImportPostureReport {
                posture: ImportPosture::ReuseVerified,
                admission,
                key: Some(key),
                record,
                record_write,
                reused_modules,
                council_modules,
            },
        )))
    }

    /// Populate/reuse module records only from checks against the declared import
    /// closure. A legacy whole-closure record cannot supply that authority: its
    /// council may have seen unrelated earlier modules in the request.
    fn compose_recorded_modules(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: ImportCouncilLimits,
        reuse: &ReuseVerified<'_>,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<Option<ComposedModules>>, OleanCheckError> {
        self.compose_recorded_modules_with(
            modules,
            options,
            limits,
            reuse,
            cancellation,
            &|_, context, decoded| context.check_decoded_olean(decoded, options, limits.check),
        )
    }

    /// The supplied council is the actual module admission operation. Keeping the
    /// scheduler separate lets its tests synchronize real councils at entry without
    /// substituting an admission or adding timing assumptions to their assertions.
    pub fn compose_recorded_modules_with(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: ImportCouncilLimits,
        reuse: &ReuseVerified<'_>,
        cancellation: Option<&dyn CancellationProbe>,
        council: &(impl Fn(&Name, &Admitted, DecodedOlean) -> ComposedCouncilResult + Sync),
    ) -> Result<Outcome<Option<ComposedModules>>, OleanCheckError> {
        if self.environment != Environment::new() || !self.imported_modules.is_empty() {
            return Ok(Outcome::Complete(None));
        }
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "import-reuse/modules",
            )));
        }
        let ordered = self.decode_olean_module_set(
            modules,
            limits.check,
            CheckerReading::Skip,
            limits.read_jobs,
        )?;
        let count = ordered.len();
        let inputs: BTreeMap<_, _> = modules.iter().map(|module| (module.name, module)).collect();
        let positions: BTreeMap<_, _> = ordered
            .iter()
            .enumerate()
            .map(|(index, (name, _))| (name.clone(), index))
            .collect();
        let mut dependencies = Vec::with_capacity(count);
        let mut closures = Vec::with_capacity(count);
        let mut keys = Vec::with_capacity(count);
        for (index, (name, decoded)) in ordered.iter().enumerate() {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "import-reuse/module-key",
                )));
            }
            let mut imports = BTreeSet::new();
            let mut dependency_keys = Vec::new();
            for import in &decoded.module.imports {
                let Some(&dependency) = positions.get(&import.module).filter(|i| **i < index)
                else {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "a module reuse dependency is not before its importer",
                    });
                };
                imports.insert(dependency);
                dependency_keys.push(keys[dependency]);
            }
            closures.push(ImportClosure::new(index, &imports, &closures));
            let Some(input) = inputs.get(name) else {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "a decoded reuse module has no artifact input",
                });
            };
            keys.push(module_reuse_key(
                input,
                &dependency_keys,
                options,
                reuse.checker,
            ));
            dependencies.push(imports);
        }
        // As for an exact record: what a declaration measures does not depend on where it
        // is published, so all of them are measured at once.
        let mut measured = match measure_closure(&ordered, limits.read_jobs, cancellation) {
            Outcome::Complete(measured) => measured,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut engines = FrontierEngines::new(
            (0..count)
                .map(|index| {
                    frontier_base_by_size(&dependencies, |i| closures[i].len(), |i| i, index)
                })
                .collect(),
        );
        let mut accepted: Vec<Option<std::sync::Arc<FrontierAccepted>>> = vec![None; count];
        let mut scheduled: Vec<Option<ScheduledOleanModule>> = (0..count).map(|_| None).collect();
        let mut module_records = (0..count).map(|_| None).collect::<Vec<_>>();
        let mut reused = 0;
        let names: Vec<Name> = ordered.iter().map(|(name, _)| name.clone()).collect();
        let mut artifacts: Vec<_> = ordered
            .into_iter()
            .map(|(_, artifact)| Some(artifact))
            .collect();
        let mut decided = vec![false; count];
        let mut stop_at = count;
        let mut stopped: Option<ComposedModuleDone> = None;
        let mut cancelled = false;
        loop {
            cancelled |= cancellation.is_some_and(CancellationProbe::is_cancelled);
            if cancelled || decided[..stop_at].iter().all(|done| *done) {
                break;
            }
            let mut cold = Vec::new();
            let mut completed = Vec::new();
            // Only accepted dependencies make a module ready. A warm hit takes a
            // batch slot too, bounding retained contexts before they are released.
            for index in 0..stop_at {
                if cold.len() + completed.len() >= limits.jobs.threads.get() {
                    break;
                }
                if decided[index]
                    || !dependencies[index]
                        .iter()
                        .all(|dependency| accepted[*dependency].is_some())
                {
                    continue;
                }
                let Some(artifact) = artifacts[index].take() else {
                    return Err(OleanCheckError::InternalInvariant {
                        detail: "a ready reuse module has no decoded artifact",
                    });
                };
                let base = engines.release_indexed(index, &closures, true)?;
                let closure = closures[index]
                    .iter()
                    .filter(|member| *member != index)
                    .filter_map(|member| accepted[member].clone())
                    .collect();
                let job = FrontierJob {
                    index,
                    position: index,
                    name: names[index].clone(),
                    artifact,
                    base,
                    closure,
                    retain: true,
                    retain_checker_entries: true,
                };
                let engine = self.frontier_closure_engine(&job)?;
                let decoded = job.artifact;
                let measured = std::mem::take(&mut measured[index]);
                let content_root =
                    match module_content_root(&decoded, &measured, options, cancellation) {
                        Outcome::Complete(root) => root,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    };
                let key = keys[index];
                let record = if limits.check.admission.policy == VerificationPolicy::Release {
                    reuse
                        .store
                        .load(key)
                        .ok()
                        .flatten()
                        .and_then(|bytes| ModuleReuseRecord::parse(&bytes).ok())
                } else {
                    None
                };
                if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                    return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                        "import-reuse/module-lookup",
                    )));
                }
                let hit = match record {
                    Some(record) => match engine.rebuild_recorded_module(
                        &names[index],
                        &decoded,
                        measured,
                        key,
                        reuse.checker,
                        &record,
                        content_root,
                        options,
                        cancellation,
                    ) {
                        Outcome::Complete(Ok(checked)) => Some(checked),
                        Outcome::Complete(Err(_)) => None,
                        Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                        Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
                    },
                    None => None,
                };
                let context = ComposedModuleContext {
                    index,
                    name: names[index].clone(),
                    engine,
                    key,
                    content_root,
                };
                if let Some(checked) = hit {
                    completed.push(ComposedModuleDone {
                        context,
                        result: Ok(Outcome::Complete(checked)),
                        reused: true,
                    });
                } else {
                    let input = inputs[&names[index]];
                    let mut parts = vec![input.artifact];
                    parts.extend(input.server_artifact);
                    parts.extend(input.private_artifact);
                    cold.push(ComposedCouncilJob {
                        context,
                        decoded,
                        parts,
                    });
                }
            }
            if cold.is_empty() && completed.is_empty() {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "the module reuse schedule stalled with modules undecided",
                });
            }
            completed.extend(run_composed_councils(cold, limits, council)?);
            completed.sort_by_key(|done| done.context.index);
            for done in completed {
                let ComposedModuleDone {
                    context,
                    result,
                    reused: from_record,
                } = done;
                let index = context.index;
                decided[index] = true;
                match result {
                    Ok(Outcome::Complete(checked)) => {
                        let kept =
                            context.retain(checked, from_record, reuse.checker, limits.check)?;
                        accepted[index] = Some(std::sync::Arc::clone(&kept.scheduled.module));
                        engines.keep(index, Some(kept.engine));
                        scheduled[index] = Some(kept.scheduled);
                        module_records[index] = kept.record;
                        reused += usize::from(from_record);
                    }
                    result => {
                        if index < stop_at {
                            stop_at = index;
                            stopped = Some(ComposedModuleDone {
                                context,
                                result,
                                reused: from_record,
                            });
                        }
                    }
                }
            }
        }
        if !decided[..stop_at].iter().all(|done| *done) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "import-reuse/module",
            )));
        }
        if let Some(stopped) = stopped {
            return match stopped.result {
                Err(error @ OleanCheckError::MissingConstants { .. }) => {
                    let OleanCheckError::MissingConstants { names, .. } = &error else {
                        unreachable!();
                    };
                    // Only canonical predecessors can justify the established
                    // serial fallback, never a later sibling that finished early.
                    let mut ambient = self.environment.clone();
                    for scheduled in scheduled[..stop_at].iter().flatten() {
                        for entry in &scheduled.module.admitted {
                            ambient = merge_frontier_entry(ambient, entry)?;
                        }
                    }
                    if !names.is_empty()
                        && names.iter().all(|name| {
                            ambient.contains(name)
                                && !stopped.context.engine.environment.contains(name)
                        })
                    {
                        // No record from this abandoned composition is published.
                        Ok(Outcome::Complete(None))
                    } else {
                        Err(error)
                    }
                }
                Err(error) => Err(error),
                Ok(Outcome::Inconclusive(reason)) => Ok(Outcome::Inconclusive(reason)),
                Ok(Outcome::InternalFault(fault)) => Ok(Outcome::InternalFault(fault)),
                Ok(Outcome::Complete(_)) => Err(OleanCheckError::InternalInvariant {
                    detail: "a stopped module reuse council retained a successful result",
                }),
            };
        }
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "import-reuse/assemble",
            )));
        }
        let scheduled = scheduled.into_iter().collect::<Option<Vec<_>>>().ok_or(
            OleanCheckError::InternalInvariant {
                detail: "a completed module reuse schedule lost an accepted module",
            },
        )?;
        let checked = if reused == 0 {
            self.reassemble_olean_module_set(names, scheduled, true, options, limits.check)?
        } else {
            match self.reassemble_reused_modules(scheduled, options, limits, cancellation)? {
                Outcome::Complete(checked) => checked,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        };
        let mut records = Vec::new();
        let mut unrecordable = None;
        for record in module_records.into_iter().flatten() {
            match record {
                Ok(record) => records.push(record),
                Err(refusal) => unrecordable = Some(refusal),
            }
        }
        Ok(Outcome::Complete(Some(ComposedModules {
            checked,
            records,
            unrecordable,
            reused,
        })))
    }

    /// The module form of the D6 carve-out, confined to this same file. It starts
    /// from a re-proved import context and requires both that context's root and
    /// the complete decoded content before publishing any declaration.
    #[allow(clippy::too_many_arguments)]
    fn rebuild_recorded_module(
        &self,
        name: &Name,
        decoded: &DecodedOlean,
        measured: Vec<Outcome<MeasuredDeclaration>>,
        key: ImportClosureKey,
        checker: CheckerIdentity,
        record: &ModuleReuseRecord,
        content_root: LogicalRoot,
        options: &KVMap,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Outcome<std::result::Result<CheckedOlean, ImportReuseRefusal>> {
        let refuse = |reason| Outcome::Complete(Err(reason));
        let record = &record.0;
        if record.checker != checker.0 {
            return refuse(ImportReuseRefusal::CheckerIdentity);
        }
        if record.key != key.0 {
            return refuse(ImportReuseRefusal::Key);
        }
        let [module] = record.modules.as_slice() else {
            return refuse(ImportReuseRefusal::ModuleInventory);
        };
        if module.name != name.to_canonical_bytes() {
            return refuse(ImportReuseRefusal::ModuleInventory);
        }
        let base = self.logical_root(options);
        if base.0 != record.base_root || module.base_root != record.base_root {
            return refuse(ImportReuseRefusal::Root {
                at: "module-base",
                module: Some(name.clone()),
            });
        }
        if content_root.0 != record.declaration_root {
            return refuse(ImportReuseRefusal::Root {
                at: "module-content",
                module: Some(name.clone()),
            });
        }
        let mut covered = vec![false; decoded.constants.len()];
        for &(at, _) in &module.rows {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Outcome::Inconclusive(Inconclusive::cancelled("import-reuse/module-rows"));
            }
            match covered.get_mut(at) {
                Some(slot) if !*slot => *slot = true,
                _ => return refuse(ImportReuseRefusal::Rows),
            }
        }
        if covered.iter().any(|covered| !covered) {
            return refuse(ImportReuseRefusal::Rows);
        }
        let mut environment = self.environment.clone();
        let mut admitted_any = false;
        let mut measured = measured.into_iter();
        for info in &decoded.constants {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Outcome::Inconclusive(Inconclusive::cancelled(
                    "import-reuse/module-declaration",
                ));
            }
            let Some(measured) = measured.next() else {
                return Outcome::InternalFault(InternalFault::new(
                    "import reuse",
                    "a decoded declaration has no measurement",
                ));
            };
            if environment.contains(info.name()) {
                // Both the effective context root and this copy's complete content
                // are bound above. The council keeps the already-present copy.
                continue;
            }
            let measured = match measured {
                Outcome::Complete(measured) => measured,
                Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
            };
            let plan = match environment.plan_measured_decl(measured, CollisionBudget::UNBOUNDED) {
                Outcome::Complete(DeclarationPlan::Prepared(plan)) => plan,
                Outcome::Complete(DeclarationPlan::DuplicateName { .. }) => {
                    return Outcome::InternalFault(InternalFault::new(
                        "import reuse",
                        "an absent module constant was planned as a duplicate",
                    ));
                }
                Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
            };
            environment = match plan.commit(&environment, cancellation) {
                Outcome::Complete(DeclarationCommitted::Published(published)) => {
                    published.environment
                }
                Outcome::Complete(DeclarationCommitted::DuplicateName { .. }) => {
                    return Outcome::InternalFault(InternalFault::new(
                        "import reuse",
                        "an absent module constant was published as a duplicate",
                    ));
                }
                Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
            };
            admitted_any = true;
        }
        let root = environment.logical_root(options);
        if root.0 != record.result_root || module.result_root != record.result_root {
            return refuse(ImportReuseRefusal::Root {
                at: "module-result",
                module: Some(name.clone()),
            });
        }
        let Some(policy_decisions) =
            release_policy_decisions(&self.environment, &environment, decoded)
        else {
            return refuse(ImportReuseRefusal::Rows);
        };
        let mut declarations = Vec::with_capacity(module.rows.len());
        for &(at, checker) in &module.rows {
            let decl_name = decoded.constants[at].name();
            declarations.push(OleanCheckedDeclaration {
                name: decl_name.clone(),
                checker: Some(checker),
                policy_decision: policy_decisions.get(decl_name).copied().flatten(),
                k1_step_floor: false,
            });
        }
        let mut engine = self.clone();
        engine.environment = environment;
        engine.checker_environment = None;
        if admitted_any {
            engine.options = options.clone();
        }
        Outcome::Complete(Ok(CheckedOlean {
            engine,
            decoded: decoded.clone(),
            base_logical_root: base,
            result_logical_root: root,
            declarations,
        }))
    }

    /// Reassemble own-context admissions in the requested set's canonical order.
    /// As on an exact record hit, the independent projection is absent; a later
    /// council projects the dependencies it actually reaches. Metadata is activated
    /// only by the caller, after the complete declaration world has been assembled.
    fn reassemble_reused_modules(
        &self,
        scheduled: Vec<ScheduledOleanModule>,
        options: &KVMap,
        limits: ImportCouncilLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Result<Outcome<CheckedOleanSet>, OleanCheckError> {
        let base = self.logical_root(options);
        let mut environment = self.environment.clone();
        let mut deltas = Vec::with_capacity(scheduled.len());
        let mut pending = Vec::with_capacity(scheduled.len());
        for scheduled in scheduled {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "import-reuse/assemble-module",
                )));
            }
            let ScheduledOleanModule {
                module,
                decoded,
                declarations,
                closure_digests,
                ..
            } = scheduled;
            if closure_digests.len() != decoded.constants.len() {
                return Err(OleanCheckError::InternalInvariant {
                    detail: "a reused module's context digests do not cover its declarations",
                });
            }
            let own: BTreeSet<&Name> = module
                .admitted
                .iter()
                .map(|entry| entry.declaration().name())
                .collect();
            let repeats = decoded
                .constants
                .iter()
                .zip(&closure_digests)
                .any(|(info, copy)| {
                    environment.entry(info.name()).is_some_and(|present| {
                        own.contains(info.name())
                            || copy.is_none_or(|copy| copy != present.digest())
                    })
                });
            let declarations = if repeats {
                serial_olean_rows(&environment, &decoded, declarations, limits.check)?
            } else {
                declarations
            };
            let mut delta = Vec::new();
            for entry in &module.admitted {
                if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                    return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                        "import-reuse/assemble-declaration",
                    )));
                }
                if !environment.contains(entry.declaration().name()) {
                    delta.push((entry.declaration().name().clone(), entry.digest()));
                }
                environment = merge_frontier_entry(environment, entry)?;
            }
            deltas.push(delta);
            pending.push((module.name.clone(), decoded, declarations));
        }
        let roots = match module_roots(base, &deltas, options, limits.read_jobs, cancellation) {
            Outcome::Complete(roots) => roots,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let mut previous = base;
        let mut checked_modules = Vec::with_capacity(pending.len());
        for ((name, decoded, declarations), root) in pending.into_iter().zip(roots) {
            checked_modules.push(CheckedOleanModule {
                name,
                decoded,
                declarations,
                base_logical_root: previous,
                result_logical_root: root,
            });
            previous = root;
        }
        let result_root = environment.logical_root(options);
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "import-reuse/assemble-result",
            )));
        }
        if result_root != previous {
            return Ok(Outcome::InternalFault(InternalFault::new(
                "import reuse",
                "composed module roots differ from the assembled environment",
            )));
        }
        let imported = checked_modules
            .iter()
            .map(|module| module.name.clone())
            .collect();
        let dependencies = checked_modules
            .iter()
            .map(|module| {
                (
                    module.name.clone(),
                    module
                        .decoded
                        .module
                        .imports
                        .iter()
                        .map(|import| import.module.clone())
                        .collect(),
                )
            })
            .collect();
        let admitted_any = deltas.iter().any(|delta| !delta.is_empty());
        let engine = Admitted {
            environment: environment.clone(),
            checker_environment: None,
            imported_modules: std::sync::Arc::new(imported),
            imported_environment: Some(environment),
            imported_module_dependencies: std::sync::Arc::new(dependencies),
            executable_opaques: std::sync::Arc::default(),
            runtime_initializers: std::sync::Arc::default(),
            options: if admitted_any {
                options.clone()
            } else {
                self.options.clone()
            },
        };
        Ok(Outcome::Complete(CheckedOleanSet {
            engine,
            base_logical_root: base,
            result_logical_root: previous,
            modules: checked_modules,
        }))
    }

    /// Rebuild the closure `record` describes and keep it only if it re-proves.
    ///
    /// The record must carry `key` (the caller computed it from these very `modules`)
    /// and `checker`; the rebuild must reach every root the record names; and after the
    /// shared metadata activation the result root must match too. Any failure is a
    /// [`ImportReuse::Refused`], never an error about the closure: the council decides
    /// that. Metadata errors are returned as the council path would return them.
    #[allow(clippy::too_many_arguments)]
    pub fn reuse_recorded_closure<H: ImportHost>(
        &self,
        host: &H,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: ImportCouncilLimits,
        key: ImportClosureKey,
        checker: CheckerIdentity,
        record: &ImportReuseRecord,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> ImportResult<Outcome<ImportReuse<H::Import>>, H::Error> {
        if limits.check.admission.policy != VerificationPolicy::Release {
            return Ok(Outcome::Complete(ImportReuse::Refused(
                ImportReuseRefusal::Unrecordable(
                    "import reuse requires release verification policy",
                ),
            )));
        }
        // Identity before key: a record planted under this key by another binary is
        // named as what it is.
        if record.checker != checker.0 {
            return Ok(Outcome::Complete(ImportReuse::Refused(
                ImportReuseRefusal::CheckerIdentity,
            )));
        }
        if record.key != key.0 {
            return Ok(Outcome::Complete(ImportReuse::Refused(
                ImportReuseRefusal::Key,
            )));
        }
        let checked = match self.rebuild_reused_olean_set(
            modules,
            options,
            limits.check,
            limits.read_jobs,
            record,
            cancellation,
        ) {
            Outcome::Complete(Ok(checked)) => checked,
            Outcome::Complete(Err(refusal)) => {
                return Ok(Outcome::Complete(ImportReuse::Refused(refusal)));
            }
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let import = match host.activate(checked, modules, roots, options, cancellation)? {
            Outcome::Complete(import) => import,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                "import-reuse/after-activation",
            )));
        }
        if import.result_logical_root().0 != record.result_root {
            return Ok(Outcome::Complete(ImportReuse::Refused(
                ImportReuseRefusal::Root {
                    at: "result",
                    module: None,
                },
            )));
        }
        Ok(Outcome::Complete(ImportReuse::Reused(Box::new(import))))
    }

    /// **THE D6 CARVE-OUT.** The only production code outside `fln-kernel` that places a
    /// constant into an environment without the kernel checking it in this run
    /// (structure-guard FLN-STRUCT-039 names this file, and only this file, beside the
    /// two kernel call sites).
    ///
    /// It decodes the closure exactly as the council's serial door does
    /// ([`Engine::decode_olean_module_set`], the same planner and order), inserts each
    /// module's declarations under the council's rule for a repeated name (the copy
    /// already present is kept), and refuses unless it reaches the record's base root,
    /// every module's base and result root, and the declaration root. The checker rows
    /// are the record's, bound to declaration-table indices and required to cover each
    /// module exactly once. The independent checker's retained projection is left empty:
    /// a later admission projects what it reaches, as it does for any projected import
    /// world ([`super::contexts`]).
    pub fn rebuild_reused_olean_set(
        &self,
        modules: &[OleanModuleInput<'_>],
        options: &KVMap,
        limits: OleanCheckLimits,
        jobs: OleanFrontierJobs,
        record: &ImportReuseRecord,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> Outcome<std::result::Result<CheckedOleanSet, ImportReuseRefusal>> {
        let refuse = |refusal| Outcome::Complete(Err(refusal));
        if !self.environment.is_empty() || !self.imported_modules.is_empty() {
            return refuse(ImportReuseRefusal::NonEmptyBase);
        }
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Outcome::Inconclusive(Inconclusive::cancelled("import-reuse/before-decode"));
        }
        let decoded =
            self.decode_olean_module_set(modules, limits, crate::CheckerReading::Skip, jobs);
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Outcome::Inconclusive(Inconclusive::cancelled("import-reuse/after-decode"));
        }
        let ordered = match decoded {
            Ok(ordered) => ordered,
            Err(error) => return refuse(ImportReuseRefusal::Decode(Box::new(error))),
        };
        if ordered.len() != record.modules.len()
            || ordered
                .iter()
                .zip(&record.modules)
                .any(|((name, _), recorded)| name.to_canonical_bytes() != recorded.name)
        {
            return refuse(ImportReuseRefusal::ModuleInventory);
        }
        let base_logical_root = self.logical_root(options);
        if base_logical_root.0 != record.base_root {
            return refuse(ImportReuseRefusal::Root {
                at: "base",
                module: None,
            });
        }
        let mut environment = self.environment.clone();
        // Every module's root is the incremental `pmap-merkle/2` logical root of the
        // environment after it. With Merkle-augmented HAMT nodes, `Environment::logical_root`
        // recomputes only the O(log_32 N) modified spine instead of re-sorting every prior
        // declaration per module, so each module's root is exact and O(log_32 N) directly.
        let mut roots: Vec<LogicalRoot> = Vec::with_capacity(ordered.len());
        let mut current_root = base_logical_root;
        let mut admitted_any = false;
        let mut pending = Vec::with_capacity(ordered.len());
        // Each declaration's digest and preflight read only the declaration, so they
        // are measured for the whole closure at once; publication stays in order.
        let mut measured = match measure_closure(&ordered, jobs, cancellation) {
            Outcome::Complete(measured) => measured.into_iter(),
            Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        };
        for (name, decoded) in ordered {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Outcome::Inconclusive(Inconclusive::cancelled("import-reuse/module"));
            }
            let Some(mut module_measured) = measured.next().map(Vec::into_iter) else {
                return Outcome::InternalFault(InternalFault::new(
                    "import reuse",
                    "a decoded module has no measurements",
                ));
            };
            let before_env = environment.clone();
            let mut module_admitted = false;
            for info in &decoded.constants {
                let Some(measurement) = module_measured.next() else {
                    return Outcome::InternalFault(InternalFault::new(
                        "import reuse",
                        "a decoded declaration has no measurement",
                    ));
                };
                if environment.contains(info.name()) {
                    // An identical or subsuming repeat: the council keeps the copy
                    // already present. A difference here is caught by the roots.
                    continue;
                }
                let content = match measurement {
                    Outcome::Complete(content) => content,
                    Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                    Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                };
                let plan = match environment.plan_measured_decl(content, CollisionBudget::UNBOUNDED)
                {
                    Outcome::Complete(DeclarationPlan::Prepared(plan)) => plan,
                    Outcome::Complete(DeclarationPlan::DuplicateName { .. }) => {
                        return Outcome::InternalFault(InternalFault::new(
                            "import reuse",
                            "an absent name was planned as a duplicate",
                        ));
                    }
                    Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                    Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                };
                environment = match plan.commit(&environment, cancellation) {
                    Outcome::Complete(DeclarationCommitted::Published(published)) => {
                        module_admitted = true;
                        published.environment
                    }
                    Outcome::Complete(DeclarationCommitted::DuplicateName { .. }) => {
                        return Outcome::InternalFault(InternalFault::new(
                            "import reuse",
                            "an absent name was published as a duplicate",
                        ));
                    }
                    Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                    Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                };
            }
            let Some(policy_decisions) =
                release_policy_decisions(&before_env, &environment, &decoded)
            else {
                return refuse(ImportReuseRefusal::Rows);
            };
            if module_admitted {
                admitted_any = true;
                current_root = environment.logical_root(options);
            }
            // Exact hits compute roots inline. Observe cancellation here just
            // as the composed path does, even for a repeated or empty module.
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Outcome::Inconclusive(Inconclusive::cancelled("import-reuse/module-roots"));
            }
            roots.push(current_root);
            pending.push((name, decoded, policy_decisions));
        }
        let mut checked_modules = Vec::with_capacity(pending.len());
        let mut module_base_root = base_logical_root;
        for (((name, decoded, policy_decisions), recorded), root) in
            pending.into_iter().zip(&record.modules).zip(roots)
        {
            if module_base_root.0 != recorded.base_root {
                return refuse(ImportReuseRefusal::Root {
                    at: "module-base",
                    module: Some(name),
                });
            }
            if root.0 != recorded.result_root {
                return refuse(ImportReuseRefusal::Root {
                    at: "module-result",
                    module: Some(name),
                });
            }
            let mut covered = vec![false; decoded.constants.len()];
            let mut declarations = Vec::with_capacity(recorded.rows.len());
            for &(at, checker) in &recorded.rows {
                match covered.get_mut(at) {
                    Some(slot) if !*slot => *slot = true,
                    _ => return refuse(ImportReuseRefusal::Rows),
                }
                let decl_name = decoded.constants[at].name();
                declarations.push(OleanCheckedDeclaration {
                    name: decl_name.clone(),
                    checker: Some(checker),
                    policy_decision: policy_decisions.get(decl_name).copied().flatten(),
                    k1_step_floor: false,
                });
            }
            if covered.iter().any(|covered| !covered) {
                return refuse(ImportReuseRefusal::Rows);
            }
            checked_modules.push(CheckedOleanModule {
                name,
                decoded,
                base_logical_root: module_base_root,
                result_logical_root: root,
                declarations,
            });
            module_base_root = root;
        }
        let root = module_base_root;
        if root.0 != record.declaration_root {
            return refuse(ImportReuseRefusal::Root {
                at: "declarations",
                module: None,
            });
        }
        // The accumulated roots stand in for `Environment::logical_root`; if they
        // ever disagree that is a defect here, never a property of the record.
        let result_root = environment.logical_root(options);
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Outcome::Inconclusive(Inconclusive::cancelled("import-reuse/result"));
        }
        if result_root != root {
            return Outcome::InternalFault(InternalFault::new(
                "import reuse",
                "the accumulated logical root differs from the environment's",
            ));
        }
        let mut imported = (*self.imported_modules).clone();
        imported.extend(checked_modules.iter().map(|module| module.name.clone()));
        let mut dependencies = (*self.imported_module_dependencies).clone();
        for module in &checked_modules {
            dependencies.insert(
                module.name.clone(),
                module
                    .decoded
                    .module
                    .imports
                    .iter()
                    .map(|import| import.module.clone())
                    .collect(),
            );
        }
        let engine = Admitted {
            environment: environment.clone(),
            checker_environment: None,
            imported_modules: std::sync::Arc::new(imported),
            // The base is empty, so the imports alone produced this environment.
            imported_environment: Some(environment),
            imported_module_dependencies: std::sync::Arc::new(dependencies),
            executable_opaques: std::sync::Arc::default(),
            runtime_initializers: std::sync::Arc::default(),
            options: if admitted_any {
                options.clone()
            } else {
                self.options.clone()
            },
        };
        Outcome::Complete(Ok(CheckedOleanSet {
            engine,
            base_logical_root,
            result_logical_root: root,
            modules: checked_modules,
        }))
    }
}

/// Run independent reconstruction jobs while retaining the caller's potentially
/// non-`Sync` probe on the coordinator. Workers receive only a shared stop flag.
/// All workers drain before cancellation returns; incomplete slots never rerun work.
fn rebuild_in_order<T: Send>(
    count: usize,
    jobs: OleanFrontierJobs,
    cancellation: Option<&dyn CancellationProbe>,
    at: &'static str,
    work: impl Fn(usize, &dyn CancellationProbe) -> Option<T> + Sync,
) -> Outcome<Vec<T>> {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::mpsc::{RecvTimeoutError, sync_channel};
    use std::time::Duration;

    let stopped = AtomicBool::new(false);
    let cancel = || {
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            stopped.store(true, Ordering::Relaxed);
        }
        stopped.load(Ordering::Relaxed)
    };
    if cancel() {
        return Outcome::Inconclusive(Inconclusive::cancelled(at));
    }
    let threads = jobs.threads.get().min(count);
    if threads <= 1 {
        let probe = cancellation.unwrap_or(&stopped);
        let mut results = Vec::with_capacity(count);
        for index in 0..count {
            if cancel() {
                return Outcome::Inconclusive(Inconclusive::cancelled(at));
            }
            let Some(result) = work(index, probe) else {
                return Outcome::Inconclusive(Inconclusive::cancelled(at));
            };
            results.push(result);
        }
        return if cancel() {
            Outcome::Inconclusive(Inconclusive::cancelled(at))
        } else {
            Outcome::Complete(results)
        };
    }
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let (sender, receiver) = sync_channel(threads);
        for _ in 0..threads {
            let sender = sender.clone();
            let work = &work;
            let stopped = &stopped;
            let next = &next;
            scope.spawn(move || {
                loop {
                    if stopped.load(Ordering::Relaxed) {
                        break;
                    }
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    if index >= count {
                        break;
                    }
                    let result = work(index, stopped);
                    if result.is_none() {
                        stopped.store(true, Ordering::Relaxed);
                    }
                    if sender.send((index, result)).is_err() {
                        break;
                    }
                }
            });
        }
        drop(sender);
        let mut slots: Vec<Option<T>> = (0..count).map(|_| None).collect();
        loop {
            cancel();
            let result = if cancellation.is_some() {
                receiver.recv_timeout(Duration::from_millis(10))
            } else {
                receiver.recv().map_err(|_| RecvTimeoutError::Disconnected)
            };
            match result {
                Ok((index, result)) => slots[index] = result,
                Err(RecvTimeoutError::Timeout) => continue,
                Err(RecvTimeoutError::Disconnected) => break,
            }
        }
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled(at));
        }
        let mut results = Vec::with_capacity(count);
        for slot in slots {
            let Some(result) = slot else {
                return Outcome::InternalFault(InternalFault::new(
                    "import reuse",
                    "a completed reconstruction job has no result",
                ));
            };
            results.push(result);
        }
        Outcome::Complete(results)
    })
}

/// `Environment::measure_declaration` for every declaration in module/table order.
/// A running declaration's Merkle hash completes before its existing preflight
/// observes cancellation; no subsequent declaration starts after the stop is seen.
///
/// Flattens declarations across modules into deterministic chunks so even a single
/// large module (e.g. `Init.Prelude` with 2,352 declarations) or a skewed closure
/// scales across all `jobs.threads` workers without straggler tails (FL-INV-01).
fn measure_closure(
    ordered: &[(Name, DecodedOlean)],
    jobs: OleanFrontierJobs,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<Vec<Vec<Outcome<MeasuredDeclaration>>>> {
    const DECLS_PER_CHUNK: usize = 32;
    let total_decls: usize = ordered.iter().map(|(_, d)| d.constants.len()).sum();
    if jobs.threads.get() <= 1 || total_decls < DECLS_PER_CHUNK * 2 {
        return rebuild_in_order(
            ordered.len(),
            jobs,
            cancellation,
            "import-reuse/measure-declaration",
            |index, probe| {
                let decoded = &ordered[index].1;
                let mut measured = Vec::with_capacity(decoded.constants.len());
                for info in &decoded.constants {
                    if probe.is_cancelled() {
                        return None;
                    }
                    let measurement = Environment::measure_declaration(
                        info.clone(),
                        DeclarationBudget::UNBOUNDED,
                        Some(probe),
                    );
                    if matches!(&measurement, Outcome::Inconclusive(reason)
                        if matches!(&reason.cause, fln_core::outcome::InconclusiveCause::Cancelled { .. }))
                    {
                        return None;
                    }
                    measured.push(measurement);
                }
                Some(measured)
            },
        );
    }

    // Build deterministic per-module chunk slices `(mod_idx, start..end)`.
    let mut chunks: Vec<(usize, usize, usize)> = Vec::new();
    for (mod_idx, (_, decoded)) in ordered.iter().enumerate() {
        let len = decoded.constants.len();
        let mut start = 0usize;
        while start < len {
            let end = (start + DECLS_PER_CHUNK).min(len);
            chunks.push((mod_idx, start, end));
            start = end;
        }
    }
    let chunk_results = match rebuild_in_order(
        chunks.len(),
        jobs,
        cancellation,
        "import-reuse/measure-declaration",
        |chunk_idx, probe| {
            let (mod_idx, start, end) = chunks[chunk_idx];
            let slice = &ordered[mod_idx].1.constants[start..end];
            let mut measured = Vec::with_capacity(slice.len());
            for info in slice {
                if probe.is_cancelled() {
                    return None;
                }
                let measurement = Environment::measure_declaration(
                    info.clone(),
                    DeclarationBudget::UNBOUNDED,
                    Some(probe),
                );
                if matches!(&measurement, Outcome::Inconclusive(reason)
                    if matches!(&reason.cause, fln_core::outcome::InconclusiveCause::Cancelled { .. }))
                {
                    return None;
                }
                measured.push(measurement);
            }
            Some(measured)
        },
    ) {
        Outcome::Complete(res) => res,
        Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
        Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
    };

    let mut per_module: Vec<Vec<Outcome<MeasuredDeclaration>>> = ordered
        .iter()
        .map(|(_, d)| Vec::with_capacity(d.constants.len()))
        .collect();
    for ((mod_idx, _, _), measured) in chunks.into_iter().zip(chunk_results) {
        per_module[mod_idx].extend(measured);
    }
    Outcome::Complete(per_module)
}

/// The logical root after each module of a rebuilt closure: module `k`'s root is the
/// root over every pair published by modules `0..=k`, and `base` while none has
/// published anything. Cancellation never exposes a digest of an incomplete stream.
fn module_roots(
    base: LogicalRoot,
    deltas: &[Vec<(Name, Digest)>],
    options: &KVMap,
    jobs: OleanFrontierJobs,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<Vec<LogicalRoot>> {
    // Reassembly starts from the empty environment and precedes extension
    // activation. Independently rebuild its declaration map, snapshotting
    // each prefix by sharing unchanged branches. The sorted v1 stream used
    // for record content is not the environment's pmap-merkle/2 root.
    let mut published = DeclarationMerkleAccumulator::new();
    let mut prefixes = Vec::with_capacity(deltas.len());
    for delta in deltas {
        if cancellation.is_some_and(CancellationProbe::is_cancelled) {
            return Outcome::Inconclusive(Inconclusive::cancelled("import-reuse/module-roots"));
        }
        for (name, digest) in delta {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Outcome::Inconclusive(Inconclusive::cancelled("import-reuse/module-roots"));
            }
            published = published.insert(name.clone(), *digest);
        }
        prefixes.push(published.clone());
    }
    rebuild_in_order(
        prefixes.len(),
        jobs,
        cancellation,
        "import-reuse/module-roots",
        |module, probe| {
            let prefix = &prefixes[module];
            if prefix.is_empty() {
                return Some(base);
            }
            let root = prefix.declaration_root(Some(options));
            (!probe.is_cancelled()).then_some(root)
        },
    )
}

impl Admitted {
    /// Checks cancellation before the council, between capture/replay steps and
    /// before publication, and, when [`Engine::check_olean_modules_scheduled`]
    /// schedules the council (`limits.jobs` above one, empty base), also as each
    /// closure module is decided. A module's council is not interrupted mid-call.
    pub fn import_olean_modules_for_source_with_cancel<H: ImportHost>(
        &self,
        host: &H,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: ImportCouncilLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> ImportResult<Outcome<H::Import>, H::Error> {
        match self.council_checked(modules, roots, options, limits, cancellation)? {
            Outcome::Complete(checked) => {
                host.activate(checked, modules, roots, options, cancellation)
            }
            Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        }
    }

    /// The council's admission of the closure, before any metadata activation.
    fn council_checked<Error: From<ImportCouncilError>>(
        &self,
        modules: &[OleanModuleInput<'_>],
        roots: &[Name],
        options: &KVMap,
        limits: ImportCouncilLimits,
        cancellation: Option<&dyn CancellationProbe>,
    ) -> ImportResult<Outcome<CheckedOleanSet>, Error> {
        if roots.is_empty() {
            return Err(ImportCouncilError::EmptyRoots.into());
        }
        if roots.len() > limits.max_roots {
            return Err(ImportCouncilError::Limit("import roots").into());
        }
        macro_rules! cancelled {
            ($at:literal) => {
                if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                    return Ok(Outcome::Inconclusive(Inconclusive::cancelled($at)));
                }
            };
        }
        cancelled!("source-olean/before-council");
        let checked = match self
            .check_olean_modules_scheduled(
                modules,
                options,
                limits.check,
                limits.jobs,
                cancellation,
            )
            .map_err(|e| Error::from(ImportCouncilError::Check(Box::new(e))))?
        {
            Outcome::Complete(checked) => checked,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        Ok(Outcome::Complete(checked))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::outcome::InconclusiveCause;
    use fln_env::environment::PmapMerkleRootBuilder;
    use std::cell::Cell;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn a_closure_has_one_key_whoever_digests_its_parts() {
        let names = ["A", "B", "C"].map(|name| Name::from_components([name]));
        let (large, small) = (vec![7_u8; 5 << 20], b"small".to_vec());
        let module = |name: usize, server, private| OleanModuleInput {
            name: &names[name],
            artifact: &small,
            server_artifact: server,
            private_artifact: private,
        };
        let modules = [
            module(0, None, Some(&large[..])),
            module(1, Some(&b"server"[..]), Some(&large[..3 << 20])),
            module(2, Some(&b""[..]), None),
        ];
        let checker = CheckerIdentity::of_executable(b"a checker");
        let options = KVMap::new();
        let key = |modules: &[OleanModuleInput<'_>], roots: &[Name]| {
            ImportClosureKey::compute(modules, roots, &options, checker)
        };
        let expected = key(&modules, &names[..2]);

        // Read in pieces, and found in another order.
        let in_pieces = |bytes: &[u8]| {
            let mut hasher = PartHasher::default();
            for piece in bytes.chunks(65_537) {
                hasher.update(piece);
            }
            let digest = hasher.finish();
            assert_eq!(digest.byte_len(), bytes.len() as u64);
            digest
        };
        let mut digests: Vec<_> = modules
            .iter()
            .map(|module| ModuleDigests {
                name: module.name,
                exported: in_pieces(module.artifact),
                server: module.server_artifact.map(in_pieces),
                private: module.private_artifact.map(in_pieces),
            })
            .collect();
        digests.reverse();
        let of_digests = ImportClosureKey::of_digests(&digests, &names[..2], &options, checker);
        assert_eq!(of_digests, expected);

        // Whatever is different gives another key.
        assert_ne!(key(&modules, &names[1..]), expected);
        assert_ne!(key(&modules[..2], &names[..2]), expected);
        for change in 0..6 {
            let mut modules = modules;
            match change {
                0 => modules[0].artifact = b"smalL",
                1 => {
                    modules[0].server_artifact = modules[0].private_artifact.take();
                }
                2 => modules[2].server_artifact = None,
                3 => modules[2].private_artifact = Some(b""),
                4 => modules[1].private_artifact = Some(&large[..(3 << 20) - 1]),
                _ => {
                    modules[1].name = &names[2];
                    modules[2].name = &names[1];
                }
            }
            assert_ne!(key(&modules, &names[..2]), expected, "change {change}");
        }
    }

    #[test]
    fn executable_stream_matches_one_shot_across_hash_and_read_boundaries() {
        let buffer = EXECUTABLE_BUFFER_BYTES;
        let bytes: Vec<_> = (0..2 * buffer + 1).map(|i| (i % 251) as u8).collect();
        let tag = b"fln.checker-identity/1\0";
        let prefix = tag.len() + 8;
        for boundary in [
            1,
            64 - prefix,
            1024 - prefix,
            8192 - prefix,
            buffer,
            2 * buffer,
        ] {
            for len in boundary - 1..=boundary + 1 {
                let input = &bytes[..len];
                let expected = CheckerIdentity::of_executable(input);
                let mut frame = tag.to_vec();
                frame.extend_from_slice(&(len as u64).to_le_bytes());
                frame.extend_from_slice(input);
                let framed = fln_hash::domain::hash(Domain::CacheKey, &frame);
                let streamed = CheckerIdentity::read_executable(input, len).unwrap();
                assert_eq!(expected.digest(), framed, "length {len}");
                assert_eq!(streamed, expected, "length {len}");
            }
        }
    }

    #[test]
    fn parallel_executable_identity_preserves_framing_and_end_of_stream() {
        use std::io::ErrorKind;

        let window = PARALLEL_EXECUTABLE_BUFFER_BYTES;
        let bytes: Vec<_> = (0..window * 2 + 1).map(|i| (i % 251) as u8).collect();
        for len in [0, window - 1, window, window + 1, bytes.len()] {
            let input = &bytes[..len];
            let expected = CheckerIdentity::of_executable(input);
            let actual = CheckerIdentity::read_executable_with_jobs(input, len, 2).unwrap();
            assert_eq!(actual, expected, "length {len}");
        }
        for (actual, expected) in [
            (window - 1, ErrorKind::UnexpectedEof),
            (window + 1, ErrorKind::InvalidData),
        ] {
            let result = CheckerIdentity::read_executable_with_jobs(&bytes[..actual], window, 2);
            assert_eq!(result.unwrap_err().kind(), expected);
        }
    }

    #[test]
    fn executable_stream_requires_exact_length_and_handles_read_failures() {
        use std::io::{ErrorKind, Read};

        // Interrupt every read once, including the EOF probe.
        struct Fragments<'a> {
            bytes: &'a [u8],
            interrupt: bool,
            fail_at_end: bool,
        }
        impl Read for Fragments<'_> {
            fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
                self.interrupt = !self.interrupt;
                if self.interrupt {
                    return Err(ErrorKind::Interrupted.into());
                }
                if self.bytes.is_empty() && self.fail_at_end {
                    return Err(ErrorKind::PermissionDenied.into());
                }
                let count = buffer.len().min(3);
                self.bytes.read(&mut buffer[..count])
            }
        }
        let bytes = b"executable";
        let read = |len, fail_at_end| {
            CheckerIdentity::read_executable(
                Fragments {
                    bytes,
                    interrupt: false,
                    fail_at_end,
                },
                len,
            )
        };
        let len = bytes.len();
        let expected = CheckerIdentity::of_executable(bytes);
        assert_eq!(read(len, false).unwrap(), expected);
        for (declared, fail, kind) in [
            (len - 1, false, ErrorKind::InvalidData),
            (len + 1, false, ErrorKind::UnexpectedEof),
            (len, true, ErrorKind::PermissionDenied),
            (len + 1, true, ErrorKind::PermissionDenied),
        ] {
            assert_eq!(read(declared, fail).unwrap_err().kind(), kind);
        }
    }

    #[test]
    fn fresh_reuse_council_compares_the_preplanned_header_with_the_original_bytes() {
        let bytes = crate::module_header_tests::encode(2, false, &[]);
        let check = OleanCheckLimits::new(bytes.len(), fln_kernel::verdict::Budget::DEFAULT);
        let name = Name::from_components(["Fresh"]);
        let input = OleanModuleInput {
            name: &name,
            artifact: &bytes,
            server_artifact: None,
            private_artifact: None,
        };
        let mut decoded =
            decode_olean_module_input_with(&input, check, CheckerReading::Skip).unwrap();
        decoded
            .module
            .imports
            .push(fln_olean::region::ModuleImport {
                module: Name::from_components(["NotInArtifact"]),
                import_all: false,
                is_exported: false,
                is_meta: false,
            });
        let context = ComposedModuleContext {
            index: 0,
            name: name.clone(),
            key: ImportClosureKey(Digest([0; 32])),
            content_root: LogicalRoot(Digest([0; 32])),
            engine: Admitted {
                environment: Environment::new(),
                checker_environment: None,
                imported_modules: Default::default(),
                imported_environment: None,
                imported_module_dependencies: Default::default(),
                executable_opaques: Default::default(),
                runtime_initializers: Default::default(),
                options: KVMap::new(),
            },
        };
        let job = ComposedCouncilJob {
            context,
            decoded,
            parts: vec![&bytes],
        };
        let limits = ImportCouncilLimits {
            check,
            max_roots: 1,
            jobs: OleanFrontierJobs::SERIAL,
            read_jobs: OleanFrontierJobs::SERIAL,
        };
        let results = run_composed_councils(vec![job], limits, &|_, _, _| {
            panic!("a changed module header reached the council")
        })
        .unwrap();
        assert!(matches!(
            results.as_slice(),
            [ComposedModuleDone {
                result: Err(OleanCheckError::ModuleDecode {
                    module,
                    error: OleanDecodeError::ModuleImportsMismatch { part: None },
                }),
                reused: false,
                ..
            }] if *module == name
        ));
    }

    // Deliberately not Sync: callers need not make their probes thread-safe.
    struct Probe<F> {
        poll: F,
        reads: Cell<usize>,
    }

    impl<F: Fn(usize) -> bool> CancellationProbe for Probe<F> {
        fn is_cancelled(&self) -> bool {
            let reads = self.reads.get() + 1;
            self.reads.set(reads);
            (self.poll)(reads)
        }
    }

    fn jobs(threads: usize) -> OleanFrontierJobs {
        OleanFrontierJobs {
            threads: std::num::NonZeroUsize::new(threads).unwrap(),
            ..OleanFrontierJobs::SERIAL
        }
    }

    fn cancelled<T>(outcome: Outcome<T>) {
        assert!(matches!(outcome, Outcome::Inconclusive(reason)
            if matches!(reason.cause, InconclusiveCause::Cancelled { .. })));
    }

    #[test]
    fn reconstruction_keeps_order_and_never_starts_cancelled_work() {
        for threads in [1, 8] {
            let probe = Probe {
                poll: |_| false,
                reads: Cell::new(0),
            };
            let results =
                rebuild_in_order(32, jobs(threads), Some(&probe), "test", |i, _| Some(i * i))
                    .into_complete()
                    .expect("uncancelled reconstruction completes");
            assert_eq!(results, (0..32).map(|i| i * i).collect::<Vec<_>>());
            assert!(probe.reads.get() > 0);

            let stopped = Probe {
                poll: |_| true,
                reads: Cell::new(0),
            };
            cancelled(rebuild_in_order::<usize>(
                32,
                jobs(threads),
                Some(&stopped),
                "test",
                |_, _| panic!("an already-cancelled job must never start"),
            ));
        }
    }

    #[test]
    fn active_reconstruction_stops_and_joins_without_recomputing_slots() {
        for threads in [1, 8] {
            let started = AtomicUsize::new(0);
            let active = AtomicUsize::new(0);
            let probe = Probe {
                poll: |_| started.load(Ordering::Relaxed) != 0,
                reads: Cell::new(0),
            };
            cancelled(rebuild_in_order::<usize>(
                32,
                jobs(threads),
                Some(&probe),
                "test",
                |_, stop| {
                    started.fetch_add(1, Ordering::Relaxed);
                    active.fetch_add(1, Ordering::Relaxed);
                    // A deadline only bounds a broken cancellation protocol; no
                    // assertion depends on scheduler speed or relative timings.
                    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
                    while !stop.is_cancelled() {
                        assert!(
                            std::time::Instant::now() < deadline,
                            "stop never reached worker"
                        );
                        std::thread::yield_now();
                    }
                    active.fetch_sub(1, Ordering::Relaxed);
                    None
                },
            ));
            assert_eq!(active.load(Ordering::Relaxed), 0, "all workers joined");
            assert!((1..=threads).contains(&started.load(Ordering::Relaxed)));
        }
    }

    #[test]
    fn completed_jobs_cannot_outrun_the_callers_cancellation() {
        for threads in [1, 8] {
            let completed = AtomicUsize::new(0);
            let probe = Probe {
                poll: |_| completed.load(Ordering::Relaxed) == 16,
                reads: Cell::new(0),
            };
            cancelled(rebuild_in_order(
                16,
                jobs(threads),
                Some(&probe),
                "test",
                |index, _| {
                    completed.fetch_add(1, Ordering::Relaxed);
                    Some(index)
                },
            ));
            assert_eq!(completed.load(Ordering::Relaxed), 16);
        }
    }

    #[test]
    fn cumulative_roots_match_the_builder_and_discard_cancelled_streams() {
        let mut options = KVMap::new();
        options.insert(
            Name::str(Name::anonymous(), "rootOption"),
            fln_core::options::DataValue::OfBool(true),
        );
        let entries = [
            Vec::new(),
            vec![(Name::str(Name::anonymous(), "z"), Digest([1; 32]))],
            Vec::new(),
            vec![
                (Name::str(Name::anonymous(), "a"), Digest([2; 32])),
                (Name::str(Name::anonymous(), "b"), Digest([3; 32])),
            ],
        ];
        // Recompute each root from scratch, independently of the incremental
        // path. The base must use the same root version as the live importer.
        let mut builder = PmapMerkleRootBuilder::new();
        builder.set_options(&options);
        let base = Environment::new().logical_root(&options);
        assert_eq!(builder.finalize(), base);
        let expected: Vec<_> = entries
            .iter()
            .map(|delta| {
                for (name, digest) in delta {
                    builder.add_decl(name, *digest);
                }
                builder.finalize()
            })
            .collect();
        let deltas = entries;
        for threads in [1, 8, 32] {
            assert_eq!(
                module_roots(base, &deltas, &options, jobs(threads), None)
                    .into_complete()
                    .expect("complete roots"),
                expected
            );
        }
        let count = Probe {
            poll: |_| false,
            reads: Cell::new(0),
        };
        assert_eq!(
            module_roots(base, &deltas, &options, jobs(1), Some(&count))
                .into_complete()
                .expect("counted roots"),
            expected
        );
        for stop_at in 1..=count.reads.get() {
            let probe = Probe {
                poll: |read| read >= stop_at,
                reads: Cell::new(0),
            };
            cancelled(module_roots(base, &deltas, &options, jobs(1), Some(&probe)));
        }
        assert_eq!(
            module_roots(base, &deltas, &options, jobs(8), None)
                .into_complete()
                .expect("cancelled roots can be retried"),
            expected
        );
    }
}
