//! §13.1, §13.3, §13.4, §13.5, §13.6 — FL-INV-05 untrusted-candidate CAS store,
//! five-plane T0–T4 retention/eviction, crash-safe atomic disk staging,
//! quarantine records, conservative epoch bridging, and hermeticity assessment.
//!
//! **FL-INV-05 Storage Boundary:** CAS presence, matching key, or disk bytes
//! yield ONLY an untrusted [`CasCandidate`]. Promotion into the store requires
//! (1) generation match (rejecting stale-generation publication), (2) actual
//! BLAKE3 byte-digest verification under [`Domain::ArtifactProduct`], and
//! (3) explicit caller-supplied validation returning [`ValidationEvidence`].
//! Corrupt or poisoned entries are quarantined, never exposed as valid hits.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

use fln_core::mode::Mode;
use fln_core::name::Name;
use fln_hash::canon::{CanonReader, CanonWriter, DecodeBudget};
use fln_hash::domain::{Digest, Domain, hash};

use crate::invalidation::LedgerGraph;
use crate::record::{
    LEDGER_CODEC_VERSION, LEDGER_WIRE_MAGIC, LedgerError, LedgerInconclusive, LedgerLimits,
    LedgerPlane, RetentionTier, mode_from_tag, mode_tag, read_digest,
};
use crate::{CacheEntry, CacheSyncOutcome, Epoch, EpochBridge, HermeticityLevel};

/// Untrusted CAS artifact candidate retrieved from local storage or remote
/// federation (FL-INV-05: carries ZERO semantic admission authority).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CasCandidate {
    /// Claimed content digest (`Domain::ArtifactProduct`).
    pub claimed_hash: Digest,
    pub plane: LedgerPlane,
    pub retention: RetentionTier,
    pub epoch: Epoch,
    pub mode: Mode,
    /// Relative recomputation cost weight for T1–T4 eviction ranking.
    pub recompute_cost: u64,
    /// Downstream fan-out weight for T1–T4 eviction ranking.
    pub fan_out: u64,
    /// Raw candidate payload bytes.
    pub bytes: Vec<u8>,
}

impl CasCandidate {
    /// Construct a candidate whose claimed digest matches its actual bytes.
    pub fn from_bytes(
        plane: LedgerPlane,
        retention: RetentionTier,
        epoch: Epoch,
        mode: Mode,
        recompute_cost: u64,
        fan_out: u64,
        bytes: Vec<u8>,
    ) -> Self {
        let claimed_hash = hash(Domain::ArtifactProduct, &bytes);
        Self {
            claimed_hash,
            plane,
            retention,
            epoch,
            mode,
            recompute_cost,
            fan_out,
            bytes,
        }
    }
}

/// Evidence supplied by an owning validator (e.g. Crucible/fln-checker receipt
/// or schema/signature validator) before promoting a [`CasCandidate`] into the
/// trusted Ledger store (FL-INV-05).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidationEvidence {
    pub validator_id: String,
    pub receipt_digest: Option<Digest>,
}

/// First-class quarantine record emitted whenever corrupted, truncated, or
/// invalid bytes are encountered on local recovery or remote hydration (§13.5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuarantineRecord {
    pub claimed_hash: Digest,
    pub actual_hash: Option<Digest>,
    pub reason: String,
    pub generation: u64,
}

/// Stored metadata for one promoted CAS object inside [`CasStore`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredCasObject {
    pub entry: CacheEntry,
    pub plane: LedgerPlane,
    pub retention: RetentionTier,
    pub mode: Mode,
    pub recompute_cost: u64,
    pub fan_out: u64,
    pub last_touch_seq: u64,
    pub evidence: ValidationEvidence,
    pub bytes: Vec<u8>,
}

/// Summary returned by [`CasStore::evict_to_budget`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvictionReport {
    pub evicted: Vec<Digest>,
    pub retained_bytes: u64,
    pub protected_t0_bytes: u64,
}

/// Generation-bound in-memory five-plane CAS store enforcing FL-INV-05 and
/// T0–T4 retention discipline (§13.1).
#[derive(Debug, Clone, Default)]
pub struct CasStore {
    generation: u64,
    touch_seq: u64,
    objects: BTreeMap<Digest, StoredCasObject>,
    quarantine: Vec<QuarantineRecord>,
}

impl CasStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn generation(&self) -> u64 {
        self.generation
    }

    pub fn len(&self) -> usize {
        self.objects.len()
    }

    pub fn is_empty(&self) -> bool {
        self.objects.is_empty()
    }

    pub fn total_bytes(&self) -> u64 {
        self.objects
            .values()
            .fold(0u64, |acc, o| acc.saturating_add(o.entry.size_bytes))
    }

    pub fn quarantine_records(&self) -> &[QuarantineRecord] {
        &self.quarantine
    }

    pub fn get(&self, digest: &Digest) -> Option<&StoredCasObject> {
        self.objects.get(digest)
    }

    pub fn objects(&self) -> &BTreeMap<Digest, StoredCasObject> {
        &self.objects
    }

    /// Retrieve an untrusted [`CasCandidate`] copy of a stored object (or `None`
    /// on miss), enforcing FL-INV-05 by returning candidate data rather than an
    /// unverified admission token.
    pub fn fetch_candidate(&mut self, digest: &Digest) -> Option<CasCandidate> {
        let obj = self.objects.get_mut(digest)?;
        self.touch_seq = self.touch_seq.saturating_add(1);
        obj.last_touch_seq = self.touch_seq;
        Some(CasCandidate {
            claimed_hash: obj.entry.hash,
            plane: obj.plane,
            retention: obj.retention,
            epoch: obj.entry.epoch,
            mode: obj.mode,
            recompute_cost: obj.recompute_cost,
            fan_out: obj.fan_out,
            bytes: obj.bytes.clone(),
        })
    }

    /// Promote an untrusted [`CasCandidate`] into the store atomically at
    /// `expected_generation` after verifying:
    /// 1. `expected_generation == self.generation` (no stale-generation writes);
    /// 2. actual BLAKE3 content hash matches `candidate.claimed_hash` (poisoned
    ///    bytes are quarantined and rejected);
    /// 3. Trust-plane entries must carry a receipt digest;
    /// 4. caller-supplied `validator` succeeds with [`ValidationEvidence`].
    pub fn promote_candidate<V>(
        &mut self,
        candidate: CasCandidate,
        expected_generation: u64,
        validator: V,
    ) -> Result<CacheEntry, LedgerError>
    where
        V: FnOnce(&CasCandidate) -> Result<ValidationEvidence, String>,
    {
        if expected_generation != self.generation {
            return Err(LedgerError::StaleGeneration {
                expected: expected_generation,
                actual: self.generation,
            });
        }
        let actual = hash(Domain::ArtifactProduct, &candidate.bytes);
        if actual != candidate.claimed_hash {
            self.quarantine.push(QuarantineRecord {
                claimed_hash: candidate.claimed_hash,
                actual_hash: Some(actual),
                reason: "content hash mismatch on promotion".to_owned(),
                generation: self.generation,
            });
            return Err(LedgerError::HashMismatch {
                expected: candidate.claimed_hash,
                actual,
            });
        }
        let evidence = match validator(&candidate) {
            Ok(ev) => ev,
            Err(reason) => {
                self.quarantine.push(QuarantineRecord {
                    claimed_hash: candidate.claimed_hash,
                    actual_hash: Some(actual),
                    reason: reason.clone(),
                    generation: self.generation,
                });
                return Err(LedgerError::ValidationRejected(reason));
            }
        };
        if candidate.plane == LedgerPlane::Trust && evidence.receipt_digest.is_none() {
            let reason = "trust-plane promotion requires a non-empty receipt_digest".to_owned();
            self.quarantine.push(QuarantineRecord {
                claimed_hash: candidate.claimed_hash,
                actual_hash: Some(actual),
                reason: reason.clone(),
                generation: self.generation,
            });
            return Err(LedgerError::ValidationRejected(reason));
        }

        self.touch_seq = self.touch_seq.saturating_add(1);
        self.generation = self.generation.saturating_add(1);
        let entry = CacheEntry {
            hash: actual,
            epoch: candidate.epoch,
            verified: true,
            size_bytes: candidate.bytes.len() as u64,
        };
        self.objects.insert(
            actual,
            StoredCasObject {
                entry: entry.clone(),
                plane: candidate.plane,
                retention: candidate.retention,
                mode: candidate.mode,
                recompute_cost: candidate.recompute_cost,
                fan_out: candidate.fan_out,
                last_touch_seq: self.touch_seq,
                evidence,
                bytes: candidate.bytes,
            },
        );
        Ok(entry)
    }

    /// Evict strictly evictable entries (`T4 -> T3 -> T2 -> T1`) until
    /// `total_bytes <= budget_bytes` (or only protected `T0TrustedRoot` entries
    /// remain).
    ///
    /// Eviction order is 100% deterministic (FL-INV-01):
    /// 1. Higher numeric retention tier (`T4` before `T3` before `T2` before `T1`);
    /// 2. Lower plane eviction rank (`Service` before `Build` before `Source` before `Language` before `Trust`);
    /// 3. Lower retention value `recompute_cost.saturating_mul(fan_out.saturating_add(1))`;
    /// 4. Older `last_touch_seq`;
    /// 5. Lexicographically smaller `Digest`.
    pub fn evict_to_budget(&mut self, budget_bytes: u64) -> EvictionReport {
        let mut current_bytes = self.total_bytes();
        let protected_t0_bytes = self
            .objects
            .values()
            .filter(|o| !o.retention.is_evictable())
            .fold(0u64, |acc, o| acc.saturating_add(o.entry.size_bytes));

        if current_bytes <= budget_bytes {
            return EvictionReport {
                evicted: Vec::new(),
                retained_bytes: current_bytes,
                protected_t0_bytes,
            };
        }

        let mut victims: Vec<(u8, u8, u64, u64, Digest, u64)> = self
            .objects
            .iter()
            .filter(|(_, o)| o.retention.is_evictable())
            .map(|(&digest, o)| {
                let tier_inv = u8::MAX - o.retention.tag();
                let plane_rank = o.plane.eviction_rank();
                let value_score = o.recompute_cost.saturating_mul(o.fan_out.saturating_add(1));
                (
                    tier_inv,
                    plane_rank,
                    value_score,
                    o.last_touch_seq,
                    digest,
                    o.entry.size_bytes,
                )
            })
            .collect();
        victims.sort();

        let mut evicted = Vec::new();
        for (_, _, _, _, digest, sz) in victims {
            if current_bytes <= budget_bytes {
                break;
            }
            if self.objects.remove(&digest).is_some() {
                current_bytes = current_bytes.saturating_sub(sz);
                evicted.push(digest);
            }
        }

        EvictionReport {
            evicted,
            retained_bytes: current_bytes,
            protected_t0_bytes,
        }
    }

    /// Evict every evictable entry on one specific [`LedgerPlane`] (e.g.
    /// sweeping `LedgerPlane::Service` without touching `Language` or `Trust`).
    pub fn evict_plane(&mut self, plane: LedgerPlane) -> Vec<Digest> {
        let victims: Vec<Digest> = self
            .objects
            .iter()
            .filter(|(_, o)| o.plane == plane && o.retention.is_evictable())
            .map(|(&d, _)| d)
            .collect();
        for d in &victims {
            self.objects.remove(d);
        }
        victims
    }

    /// Hydrate a batch of untrusted remote candidates (§13.5): valid candidates
    /// are promoted; malformed/poisoned entries become misses + quarantine
    /// records, never trusted-state poison.
    pub fn hydrate_remote<V>(
        &mut self,
        requested: &[Digest],
        remote: &BTreeMap<Digest, CasCandidate>,
        expected_epoch: Epoch,
        expected_mode: Mode,
        mut validator: V,
    ) -> CacheSyncOutcome
    where
        V: FnMut(&CasCandidate) -> Result<ValidationEvidence, String>,
    {
        let mut cached = 0u64;
        let mut fetched = 0u64;
        let mut missing = 0u64;

        for &digest in requested {
            if self.objects.contains_key(&digest) {
                cached = cached.saturating_add(1);
                continue;
            }
            let Some(cand) = remote.get(&digest).cloned() else {
                missing = missing.saturating_add(1);
                continue;
            };
            if cand.claimed_hash != digest
                || cand.epoch != expected_epoch
                || cand.mode != expected_mode
            {
                self.quarantine.push(QuarantineRecord {
                    claimed_hash: digest,
                    actual_hash: Some(hash(Domain::ArtifactProduct, &cand.bytes)),
                    reason: "remote candidate coordinate/epoch/mode mismatch".to_owned(),
                    generation: self.generation,
                });
                missing = missing.saturating_add(1);
                continue;
            }
            let current_gen = self.generation;
            match self.promote_candidate(cand, current_gen, &mut validator) {
                Ok(_) => fetched = fetched.saturating_add(1),
                Err(_) => missing = missing.saturating_add(1),
            }
        }

        if missing == 0 {
            CacheSyncOutcome::Complete { fetched, cached }
        } else {
            CacheSyncOutcome::Partial {
                fetched,
                cached,
                missing,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Crash-safe atomic disk-backed CAS store (§13.1, §13.5, FL-INV-05)
// ---------------------------------------------------------------------------

/// The committed manifest of a [`DiskCasStore`] directory, `<root>/manifest.flnldgr`. A
/// directory without one has never committed an entry.
pub const MANIFEST_FILE_NAME: &str = "manifest.flnldgr";

/// The writer lock of a [`DiskCasStore`] directory, `<root>/writer.lock`. A writer holds an
/// exclusive advisory lock on it for its whole lifetime, so two processes never sweep, stage or
/// publish into one directory at once. Its contents are never read or written.
pub const WRITER_LOCK_FILE_NAME: &str = "writer.lock";

/// How many times a [`DiskCasView`] reads a manifest that changed under it before it reports
/// [`LedgerInconclusive::Contended`].
const VIEW_READ_ATTEMPTS: usize = 4;

/// Crash-safe, generation-bound disk CAS store using atomic staging + rename
/// (`<root>/blobs/<xx>/<hex>.blob`, `<root>/staging/*.tmp`, `<root>/manifest.flnldgr`).
///
/// A `DiskCasStore` is its directory's only writer while it exists: opening one takes the
/// exclusive lock on [`WRITER_LOCK_FILE_NAME`], waiting for any other writer to finish, and
/// dropping it releases the lock. A reader that must neither wait nor write uses [`DiskCasView`].
#[derive(Debug)]
pub struct DiskCasStore {
    root: PathBuf,
    store: CasStore,
    swept_staging_files: usize,
    /// Never read: the open handle that carries the exclusive writer lock.
    _writer_lock: File,
}

/// What [`DiskCasStore::flush_manifest_and_reclaim`] deleted from `<root>/blobs/`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ReclaimReport {
    pub blob_files: usize,
    pub bytes: u64,
}

impl DiskCasStore {
    /// Open or create a durable CAS directory, take its exclusive writer lock (waiting for any
    /// other writer), and run full crash recovery:
    /// 1. sweep any incomplete `<root>/staging/*.tmp` files left by crashes, which is safe
    ///    because no other writer can be mid-write while the lock is held;
    /// 2. decode the committed canonical `manifest.flnldgr` (if present);
    /// 3. re-hash every referenced blob on disk under [`Domain::ArtifactProduct`];
    ///    any missing, truncated, or corrupted blob is quarantined rather than
    ///    exposed as a valid entry!
    pub fn open_and_recover(
        root: impl AsRef<Path>,
        limits: LedgerLimits,
    ) -> Result<Self, LedgerError> {
        let root = root.as_ref().to_path_buf();
        let blobs_dir = root.join("blobs");
        let staging_dir = root.join("staging");
        fs::create_dir_all(&blobs_dir).map_err(|e| LedgerError::Io(e.to_string()))?;
        fs::create_dir_all(&staging_dir).map_err(|e| LedgerError::Io(e.to_string()))?;
        let writer_lock = File::options()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(root.join(WRITER_LOCK_FILE_NAME))
            .map_err(|e| LedgerError::Io(e.to_string()))?;
        writer_lock
            .lock()
            .map_err(|e| LedgerError::Io(format!("cannot take the ledger writer lock: {e}")))?;

        // Sweep incomplete staging files left behind by interrupted writes.
        let mut swept_staging_files = 0usize;
        for entry in fs::read_dir(&staging_dir).map_err(|e| LedgerError::Io(e.to_string()))? {
            let entry = entry.map_err(|e| LedgerError::Io(e.to_string()))?;
            if entry
                .file_type()
                .map_err(|e| LedgerError::Io(e.to_string()))?
                .is_file()
            {
                fs::remove_file(entry.path()).map_err(|e| LedgerError::Io(e.to_string()))?;
                swept_staging_files += 1;
            }
        }

        let (store, _) = load_committed(&root, limits)?;
        Ok(Self {
            root,
            store,
            swept_staging_files,
            _writer_lock: writer_lock,
        })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn generation(&self) -> u64 {
        self.store.generation()
    }

    pub fn swept_staging_files(&self) -> usize {
        self.swept_staging_files
    }

    pub fn store(&self) -> &CasStore {
        &self.store
    }

    pub fn store_mut(&mut self) -> &mut CasStore {
        &mut self.store
    }

    /// Validate, stage blob atomically, publish the new generation manifest,
    /// and ONLY THEN swap in the new in-memory state. If validation fails,
    /// quarantine is recorded and disk is untouched; if disk I/O fails, both
    /// disk AND in-memory state preserve the previous complete generation!
    pub fn promote_and_commit<V>(
        &mut self,
        candidate: CasCandidate,
        expected_generation: u64,
        validator: V,
    ) -> Result<CacheEntry, LedgerError>
    where
        V: FnOnce(&CasCandidate) -> Result<ValidationEvidence, String>,
    {
        let mut staged = self.store.clone();
        let entry = match staged.promote_candidate(candidate, expected_generation, validator) {
            Ok(entry) => entry,
            Err(err) => {
                // Preserve quarantine audit records on validation/hash failure
                // without bumping generation or mutating committed objects.
                self.store.quarantine = staged.quarantine;
                return Err(err);
            }
        };
        let Some(obj) = staged.get(&entry.hash) else {
            return Err(LedgerError::Io("promoted entry missing".to_owned()));
        };

        // 1. Atomic blob write: staging -> sync_all -> rename into blobs/<xx>/<hex>.blob.
        let blob_path = blob_path_for(&self.root, entry.hash);
        if let Some(parent) = blob_path.parent() {
            fs::create_dir_all(parent).map_err(|e| LedgerError::Io(e.to_string()))?;
        }
        let blob_tmp = self.root.join("staging").join(format!(
            "blob-{}-{}.tmp",
            entry.hash.to_hex(),
            staged.generation()
        ));
        atomic_write_file(&blob_tmp, &blob_path, &obj.bytes)?;

        // 2. Atomic manifest write from staged store BEFORE mutating `self.store`.
        let manifest_bytes = encode_manifest(&staged);
        let manifest_tmp = self
            .root
            .join("staging")
            .join(format!("manifest-{}.tmp", staged.generation()));
        let manifest_dest = self.root.join(MANIFEST_FILE_NAME);
        atomic_write_file(&manifest_tmp, &manifest_dest, &manifest_bytes)?;

        // 3. Disk publication succeeded atomically -> commit in-memory state.
        self.store = staged;
        Ok(entry)
    }

    /// Persist the current store manifest atomically (e.g. after eviction).
    pub fn flush_manifest(&self) -> Result<(), LedgerError> {
        let bytes = encode_manifest(&self.store);
        let tmp = self
            .root
            .join("staging")
            .join(format!("manifest-{}.tmp", self.store.generation()));
        let target = self.root.join(MANIFEST_FILE_NAME);
        atomic_write_file(&tmp, &target, &bytes)
    }

    /// Persist the current manifest atomically, then delete every blob under `<root>/blobs/`
    /// that it does not name: entries evicted from this store and blobs orphaned by an
    /// interrupted write. A blob quarantined while this store was open is kept, so its bytes
    /// stay inspectable; the next writer, whose manifest no longer names it, reclaims it. Files
    /// not named `<64 lowercase hex>.blob` in their own shard are never touched.
    ///
    /// Publishing first is what keeps a concurrent [`DiskCasView`] consistent: no manifest a
    /// view can read ever names a blob this deletes.
    pub fn flush_manifest_and_reclaim(&self) -> Result<ReclaimReport, LedgerError> {
        self.flush_manifest()?;
        let quarantined: BTreeSet<Digest> = self
            .store
            .quarantine
            .iter()
            .map(|q| q.claimed_hash)
            .collect();
        let io = |e: std::io::Error| LedgerError::Io(e.to_string());
        let mut report = ReclaimReport::default();
        for shard in fs::read_dir(self.root.join("blobs")).map_err(io)? {
            let shard = shard.map_err(io)?;
            if !shard.file_type().map_err(io)?.is_dir() {
                continue;
            }
            for entry in fs::read_dir(shard.path()).map_err(io)? {
                let entry = entry.map_err(io)?;
                let Some(digest) = entry.file_name().to_str().and_then(blob_file_digest) else {
                    continue;
                };
                if self.store.objects.contains_key(&digest)
                    || quarantined.contains(&digest)
                    || entry.path() != blob_path_for(&self.root, digest)
                {
                    continue;
                }
                if !entry.file_type().map_err(io)?.is_file() {
                    continue;
                }
                let meta = entry.metadata().map_err(io)?;
                if !meta.is_file() {
                    continue;
                }
                fs::remove_file(entry.path()).map_err(io)?;
                report.blob_files += 1;
                report.bytes = report.bytes.saturating_add(meta.len());
            }
        }
        Ok(report)
    }
}

/// A read-only, verified view of a [`DiskCasStore`] directory.
///
/// Opening a view never creates a directory, never sweeps `staging/`, never takes the writer
/// lock and never opens a file for writing, so it cannot disturb a writer in another process.
/// It stays consistent without a lock because a writer publishes a blob before any manifest
/// names it, replaces the manifest by atomic rename, and deletes a blob only after publishing a
/// manifest that no longer names it. A view therefore reads the manifest again after verifying
/// the blobs and starts over when it changed, so a blob deleted under it is never reported as
/// quarantined. A directory with no manifest is an empty ledger.
#[derive(Debug)]
pub struct DiskCasView {
    root: PathBuf,
    store: CasStore,
    staging_files: usize,
}

impl DiskCasView {
    /// Verify every committed entry under `root` without changing anything on disk. Reports
    /// [`LedgerInconclusive::Contended`] when the manifest changed during each of
    /// `VIEW_READ_ATTEMPTS` reads.
    pub fn open_read_only(
        root: impl AsRef<Path>,
        limits: LedgerLimits,
    ) -> Result<Self, LedgerError> {
        let root = root.as_ref().to_path_buf();
        for _ in 0..VIEW_READ_ATTEMPTS {
            let (store, manifest) = load_committed(&root, limits)?;
            if read_manifest(&root, limits)? == manifest {
                let staging_files = count_staging_files(&root)?;
                return Ok(Self {
                    root,
                    store,
                    staging_files,
                });
            }
        }
        Err(LedgerInconclusive::Contended.into())
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn generation(&self) -> u64 {
        self.store.generation()
    }

    pub fn store(&self) -> &CasStore {
        &self.store
    }

    /// Files in `staging/` when the view was taken: leftovers of interrupted writes, which the
    /// next writer sweeps, or a live writer's in-flight file. The view leaves them alone.
    pub fn staging_files(&self) -> usize {
        self.staging_files
    }
}

fn count_staging_files(root: &Path) -> Result<usize, LedgerError> {
    let entries = match fs::read_dir(root.join("staging")) {
        Ok(entries) => entries,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(0),
        Err(err) => return Err(LedgerError::Io(err.to_string())),
    };
    let mut count = 0;
    for entry in entries {
        let entry = entry.map_err(|e| LedgerError::Io(e.to_string()))?;
        if entry
            .file_type()
            .map_err(|e| LedgerError::Io(e.to_string()))?
            .is_file()
        {
            count += 1;
        }
    }
    Ok(count)
}

/// The digest a blob file name `<64 lowercase hex>.blob` stands for; `None` for any other name.
fn blob_file_digest(name: &str) -> Option<Digest> {
    let hex = name.strip_suffix(".blob")?;
    if hex.len() != 64 {
        return None;
    }
    let nibble = |b: u8| match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    };
    let mut bytes = [0u8; 32];
    let (pairs, _) = hex.as_bytes().as_chunks::<2>();
    for (slot, &[hi, lo]) in bytes.iter_mut().zip(pairs) {
        *slot = (nibble(hi)? << 4) | nibble(lo)?;
    }
    Some(Digest(bytes))
}

enum BoundedReadError {
    NotFound,
    ByteLimit { observed: u64 },
    Io(std::io::Error),
}

fn read_bounded_file(path: &Path, max_bytes: usize) -> Result<Vec<u8>, BoundedReadError> {
    let file = match File::open(path) {
        Ok(f) => f,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            return Err(BoundedReadError::NotFound);
        }
        Err(err) => return Err(BoundedReadError::Io(err)),
    };
    let meta = file.metadata().map_err(BoundedReadError::Io)?;
    if !meta.is_file() {
        return Err(BoundedReadError::Io(std::io::Error::other(
            "expected a regular file",
        )));
    }
    if meta.len() > max_bytes as u64 {
        return Err(BoundedReadError::ByteLimit {
            observed: meta.len(),
        });
    }
    let cap = usize::try_from(meta.len()).unwrap_or(0).min(max_bytes);
    let mut bytes = Vec::with_capacity(cap);
    let limit = (max_bytes as u64).saturating_add(1);
    file.take(limit)
        .read_to_end(&mut bytes)
        .map_err(BoundedReadError::Io)?;
    if bytes.len() > max_bytes {
        return Err(BoundedReadError::ByteLimit {
            observed: bytes.len() as u64,
        });
    }
    Ok(bytes)
}

/// The bytes of `<root>/manifest.flnldgr`, or `None` when the directory has none. Reads only.
fn read_manifest(root: &Path, limits: LedgerLimits) -> Result<Option<Vec<u8>>, LedgerError> {
    let manifest_path = root.join(MANIFEST_FILE_NAME);
    match read_bounded_file(&manifest_path, limits.max_bytes) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(BoundedReadError::NotFound) => Ok(None),
        Err(BoundedReadError::ByteLimit { .. }) => Err(LedgerInconclusive::ByteLimit.into()),
        Err(BoundedReadError::Io(err)) => Err(LedgerError::Io(err.to_string())),
    }
}

/// Decode the committed manifest, if any, and re-hash every blob it names; a missing,
/// oversized, truncated or corrupt blob is quarantined, never exposed as an entry. Reads only.
/// Also returns the manifest bytes it decoded, `None` when there is no manifest.
fn load_committed(
    root: &Path,
    limits: LedgerLimits,
) -> Result<(CasStore, Option<Vec<u8>>), LedgerError> {
    let mut store = CasStore::new();
    let Some(manifest_bytes) = read_manifest(root, limits)? else {
        return Ok((store, None));
    };
    let decoded = decode_manifest(&manifest_bytes, limits)?;
    store.generation = decoded.generation;
    store.touch_seq = decoded.touch_seq;

    for row in decoded.rows {
        if row.plane == LedgerPlane::Trust && row.evidence.receipt_digest.is_none() {
            store.quarantine.push(QuarantineRecord {
                claimed_hash: row.hash,
                actual_hash: None,
                reason: "trust-plane manifest row missing receipt_digest during recovery"
                    .to_owned(),
                generation: store.generation,
            });
            continue;
        }
        let blob_path = blob_path_for(root, row.hash);
        match read_bounded_file(&blob_path, limits.max_bytes) {
            Ok(bytes) => {
                let actual = hash(Domain::ArtifactProduct, &bytes);
                if actual != row.hash {
                    store.quarantine.push(QuarantineRecord {
                        claimed_hash: row.hash,
                        actual_hash: Some(actual),
                        reason: "disk blob hash mismatch during recovery".to_owned(),
                        generation: store.generation,
                    });
                    continue;
                }
                store.objects.insert(
                    actual,
                    StoredCasObject {
                        entry: CacheEntry {
                            hash: actual,
                            epoch: row.epoch,
                            verified: true,
                            size_bytes: bytes.len() as u64,
                        },
                        plane: row.plane,
                        retention: row.retention,
                        mode: row.mode,
                        recompute_cost: row.recompute_cost,
                        fan_out: row.fan_out,
                        last_touch_seq: row.last_touch_seq,
                        evidence: row.evidence,
                        bytes,
                    },
                );
            }
            Err(BoundedReadError::ByteLimit { observed }) => {
                store.quarantine.push(QuarantineRecord {
                    claimed_hash: row.hash,
                    actual_hash: None,
                    reason: format!(
                        "disk blob size {observed} exceeds byte limit {} during recovery",
                        limits.max_bytes
                    ),
                    generation: store.generation,
                });
            }
            Err(BoundedReadError::NotFound) => {
                store.quarantine.push(QuarantineRecord {
                    claimed_hash: row.hash,
                    actual_hash: None,
                    reason: "disk blob missing/unreadable during recovery: not found".to_owned(),
                    generation: store.generation,
                });
            }
            Err(BoundedReadError::Io(err)) => {
                store.quarantine.push(QuarantineRecord {
                    claimed_hash: row.hash,
                    actual_hash: None,
                    reason: format!("disk blob missing/unreadable during recovery: {err}"),
                    generation: store.generation,
                });
            }
        }
    }
    Ok((store, Some(manifest_bytes)))
}

fn blob_path_for(root: &Path, digest: Digest) -> PathBuf {
    let hex = digest.to_hex();
    root.join("blobs")
        .join(&hex[..2])
        .join(format!("{hex}.blob"))
}

fn atomic_write_file(tmp_path: &Path, dest_path: &Path, bytes: &[u8]) -> Result<(), LedgerError> {
    let write_res = (|| -> std::io::Result<()> {
        let mut file = File::create(tmp_path)?;
        file.write_all(bytes)?;
        file.sync_all()?;
        drop(file);
        fs::rename(tmp_path, dest_path)?;
        if let Some(parent) = dest_path.parent()
            && let Ok(dir) = File::open(parent)
        {
            let _ = dir.sync_all();
        }
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(tmp_path);
        return Err(LedgerError::Io(err.to_string()));
    }
    Ok(())
}

struct DecodedManifestRow {
    hash: Digest,
    plane: LedgerPlane,
    retention: RetentionTier,
    epoch: Epoch,
    mode: Mode,
    recompute_cost: u64,
    fan_out: u64,
    last_touch_seq: u64,
    evidence: ValidationEvidence,
}

struct DecodedManifest {
    generation: u64,
    touch_seq: u64,
    rows: Vec<DecodedManifestRow>,
}

fn encode_manifest(store: &CasStore) -> Vec<u8> {
    let mut w = CanonWriter::new();
    for &b in LEDGER_WIRE_MAGIC {
        w.u8(b);
    }
    w.u32(LEDGER_CODEC_VERSION);
    w.u8(2); // frame tag: DiskCasManifest
    w.u64(store.generation);
    w.u64(store.touch_seq);
    w.u64(store.objects.len() as u64);
    for obj in store.objects.values() {
        w.digest(&obj.entry.hash);
        w.u8(obj.plane.tag());
        w.u8(obj.retention.tag());
        w.u64(obj.entry.epoch.0);
        w.u8(mode_tag(obj.mode));
        w.u64(obj.recompute_cost);
        w.u64(obj.fan_out);
        w.u64(obj.last_touch_seq);
        w.str(&obj.evidence.validator_id);
        match obj.evidence.receipt_digest {
            Some(rd) => {
                w.bool(true);
                w.digest(&rd);
            }
            None => w.bool(false),
        }
    }
    let body = w.into_bytes();
    let checksum = hash(Domain::ArtifactProduct, &body);
    let mut framed = body;
    framed.extend_from_slice(&checksum.0);
    framed
}

fn decode_manifest(bytes: &[u8], limits: LedgerLimits) -> Result<DecodedManifest, LedgerError> {
    if bytes.len() > limits.max_bytes {
        return Err(LedgerInconclusive::ByteLimit.into());
    }
    if bytes.len() < 32 {
        return Err(LedgerError::Encoding("truncated manifest checksum"));
    }
    let split = bytes.len() - 32;
    let (body, tail) = bytes.split_at(split);
    let expected = Digest(tail.try_into().expect("32-byte checksum"));
    let actual = hash(Domain::ArtifactProduct, body);
    if actual != expected {
        return Err(LedgerError::HashMismatch { expected, actual });
    }

    let budget = DecodeBudget::new(limits.max_bytes as u64, limits.max_nodes as u64);
    let mut r = CanonReader::with_budget(body, budget);
    let mut magic = [0u8; 8];
    for slot in &mut magic {
        *slot = r
            .u8()
            .map_err(|_| LedgerError::Encoding("truncated magic"))?;
    }
    if &magic != LEDGER_WIRE_MAGIC {
        return Err(LedgerError::Encoding("bad manifest magic"));
    }
    let version = r.u32()?;
    if version != LEDGER_CODEC_VERSION {
        return Err(LedgerError::UnsupportedVersion(version));
    }
    if r.u8()? != 2 {
        return Err(LedgerError::Encoding("unexpected manifest frame tag"));
    }
    let generation = r.u64()?;
    let touch_seq = r.u64()?;
    let count = usize::try_from(r.u64()?).map_err(|_| LedgerInconclusive::NodeLimit)?;
    if count > limits.max_nodes {
        return Err(LedgerInconclusive::NodeLimit.into());
    }
    let mut rows = Vec::with_capacity(count.min(1024));
    for _ in 0..count {
        let digest = read_digest(&mut r)?;
        let plane =
            LedgerPlane::from_tag(r.u8()?).ok_or(LedgerError::Encoding("invalid plane tag"))?;
        let retention = RetentionTier::from_tag(r.u8()?)
            .ok_or(LedgerError::Encoding("invalid retention tag"))?;
        let epoch = Epoch(r.u64()?);
        let mode = mode_from_tag(r.u8()?).ok_or(LedgerError::Encoding("invalid mode tag"))?;
        let recompute_cost = r.u64()?;
        let fan_out = r.u64()?;
        let last_touch_seq = r.u64()?;
        let validator_id = r.str()?.to_owned();
        let receipt_digest = if r.bool()? {
            Some(read_digest(&mut r)?)
        } else {
            None
        };
        rows.push(DecodedManifestRow {
            hash: digest,
            plane,
            retention,
            epoch,
            mode,
            recompute_cost,
            fan_out,
            last_touch_seq,
            evidence: ValidationEvidence {
                validator_id,
                receipt_digest,
            },
        });
    }
    r.finish()?;
    Ok(DecodedManifest {
        generation,
        touch_seq,
        rows,
    })
}

// ---------------------------------------------------------------------------
// §13.6 — Conservative Epoch Bridging
// ---------------------------------------------------------------------------

/// Machine-diffed census between toolchain epochs (§13.6).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EpochDeltaCensus {
    /// Declarations whose upstream definition, ABI, or semantics changed across the bump.
    pub changed_declarations: BTreeSet<Name>,
    /// Option names whose semantics or default values changed across the bump.
    pub changed_options: BTreeSet<Name>,
    /// Whether the kernel/elaborator core ABI changed globally (invalidates everything).
    pub global_abi_break: bool,
}

/// Conservatively partition active records in `graph` across an epoch bump
/// `from -> to` (§13.6): a record bridges ONLY if (1) `global_abi_break` is
/// false, (2) its own epoch is `from`, (3) neither its name nor any read option
/// appears in `census`, and (4) EVERY transitive dependency in `graph` also
/// bridges.
pub fn compute_epoch_bridge(
    graph: &LedgerGraph,
    from: Epoch,
    to: Epoch,
    census: &EpochDeltaCensus,
) -> EpochBridge {
    let mut bridged = Vec::new();
    let mut invalidated = Vec::new();
    if from == to {
        for entry in graph.active_entries() {
            bridged.push(entry.record.hash);
        }
        return EpochBridge {
            from,
            to,
            bridged,
            invalidated,
        };
    }

    // Iterative post-order bridgeability over the active DAG (stack-safe at arbitrary depth).
    let mut memo: BTreeMap<Digest, bool> = BTreeMap::new();
    let mut entries: Vec<Digest> = graph.active_entries().map(|e| e.record.hash).collect();
    entries.sort();

    for root_digest in entries {
        if can_bridge_iterative(graph, root_digest, from, census, &mut memo) {
            bridged.push(root_digest);
        } else {
            invalidated.push(root_digest);
        }
    }

    EpochBridge {
        from,
        to,
        bridged,
        invalidated,
    }
}

fn can_bridge_iterative(
    graph: &LedgerGraph,
    root: Digest,
    from: Epoch,
    census: &EpochDeltaCensus,
    memo: &mut BTreeMap<Digest, bool>,
) -> bool {
    if let Some(&cached) = memo.get(&root) {
        return cached;
    }
    if census.global_abi_break {
        memo.insert(root, false);
        return false;
    }

    enum Frame {
        Enter(Digest),
        Exit(Digest, bool, Vec<Digest>),
    }

    let mut visiting: BTreeSet<Digest> = BTreeSet::new();
    let mut stack: Vec<Frame> = vec![Frame::Enter(root)];

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Enter(digest) => {
                if memo.contains_key(&digest) {
                    continue;
                }
                if !visiting.insert(digest) {
                    memo.insert(digest, false);
                    continue;
                }
                let Some(entry) = graph.get(&digest) else {
                    visiting.remove(&digest);
                    memo.insert(digest, false);
                    continue;
                };
                let locally_clean = entry.record.epoch == from
                    && !census.changed_declarations.contains(&entry.record.name)
                    && !entry
                        .read_options
                        .iter()
                        .any(|opt| census.changed_options.contains(opt));
                if !locally_clean {
                    visiting.remove(&digest);
                    memo.insert(digest, false);
                    continue;
                }
                let deps: Vec<Digest> = entry.dep_edges.iter().map(|e| e.dependency).collect();
                stack.push(Frame::Exit(digest, locally_clean, deps.clone()));
                for dep in deps.into_iter().rev() {
                    if !memo.contains_key(&dep) {
                        stack.push(Frame::Enter(dep));
                    }
                }
            }
            Frame::Exit(digest, locally_clean, deps) => {
                visiting.remove(&digest);
                let ok = locally_clean
                    && deps
                        .iter()
                        .all(|dep| memo.get(dep).copied().unwrap_or(false));
                memo.insert(digest, ok);
            }
        }
    }

    memo.get(&root).copied().unwrap_or(false)
}

// ---------------------------------------------------------------------------
// §13.3 — Honest Hermeticity Ladder (H0–H4)
// ---------------------------------------------------------------------------

/// Observed build-environment facts mapped monotonically onto [`HermeticityLevel`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BuildEnvironmentFacts {
    pub inputs_content_addressed: bool,
    pub environment_declared: bool,
    pub undeclared_effects_denied: bool,
    pub air_gapped_reproducible: bool,
}

/// Assess the highest honestly demonstrated [`HermeticityLevel`] (H0–H4).
pub const fn assess_hermeticity(facts: BuildEnvironmentFacts) -> HermeticityLevel {
    if !facts.inputs_content_addressed {
        return HermeticityLevel::None;
    }
    if !facts.environment_declared {
        return HermeticityLevel::ContentAddressed;
    }
    if !facts.undeclared_effects_denied {
        return HermeticityLevel::EnvironmentDeclared;
    }
    if !facts.air_gapped_reproducible {
        return HermeticityLevel::EffectTracked;
    }
    HermeticityLevel::Reproducible
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_and_recover_quarantines_trust_plane_rows_without_receipt_digest() {
        let dir = std::env::temp_dir().join(format!(
            "fln_ledger_trust_recovery_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("blobs")).expect("blobs dir");
        fs::create_dir_all(dir.join("staging")).expect("staging dir");

        let payload = b"trust payload without receipt".to_vec();
        let digest = hash(Domain::ArtifactProduct, &payload);
        let blob_path = blob_path_for(&dir, digest);
        fs::create_dir_all(blob_path.parent().expect("parent")).expect("prefix dir");
        fs::write(&blob_path, &payload).expect("write blob");

        let mut forged = CasStore::new();
        forged.generation = 1;
        forged.objects.insert(
            digest,
            StoredCasObject {
                entry: CacheEntry {
                    hash: digest,
                    epoch: Epoch(432),
                    verified: true,
                    size_bytes: payload.len() as u64,
                },
                plane: LedgerPlane::Trust,
                retention: RetentionTier::T0TrustedRoot,
                mode: Mode::Sound,
                recompute_cost: 10,
                fan_out: 1,
                last_touch_seq: 1,
                evidence: ValidationEvidence {
                    validator_id: "forged".to_owned(),
                    receipt_digest: None,
                },
                bytes: payload,
            },
        );
        fs::write(dir.join("manifest.flnldgr"), encode_manifest(&forged)).expect("write manifest");

        let recovered =
            DiskCasStore::open_and_recover(&dir, LedgerLimits::default()).expect("recover");
        assert!(recovered.store().get(&digest).is_none());
        assert_eq!(recovered.store().quarantine_records().len(), 1);
        assert!(
            recovered.store().quarantine_records()[0]
                .reason
                .contains("missing receipt_digest")
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn read_manifest_rejects_non_regular_and_oversized_files() {
        let dir = std::env::temp_dir().join(format!(
            "fln_ledger_read_manifest_bounds_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join(MANIFEST_FILE_NAME)).expect("manifest-as-dir");

        let err = read_manifest(&dir, LedgerLimits::default())
            .expect_err("directory at manifest path must fail with Io, not silently appear empty");
        assert!(matches!(err, LedgerError::Io(_)), "unexpected error: {err}");

        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("root dir");
        fs::write(dir.join(MANIFEST_FILE_NAME), vec![0u8; 256]).expect("write manifest");
        let limits = LedgerLimits {
            max_bytes: 64,
            ..LedgerLimits::default()
        };
        let limit_err =
            read_manifest(&dir, limits).expect_err("oversized manifest must fail with ByteLimit");
        assert_eq!(
            limit_err,
            LedgerError::Inconclusive(LedgerInconclusive::ByteLimit)
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn reclaim_skips_dangling_symlink_in_blob_shard() {
        use std::os::unix::fs::symlink;

        let dir =
            std::env::temp_dir().join(format!("fln_ledger_reclaim_symlink_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let disk =
            DiskCasStore::open_and_recover(&dir, LedgerLimits::default()).expect("open empty");

        let bogus_digest = hash(Domain::ArtifactProduct, b"dangling-symlink-target");
        let symlink_path = blob_path_for(&dir, bogus_digest);
        fs::create_dir_all(symlink_path.parent().expect("shard dir")).expect("shard");
        symlink(dir.join("does-not-exist"), &symlink_path).expect("create dangling symlink");

        let report = disk
            .flush_manifest_and_reclaim()
            .expect("dangling symlink must be skipped, not abort reclaim");
        assert_eq!(report.blob_files, 0);
        assert!(symlink_path.symlink_metadata().is_ok());

        let _ = fs::remove_dir_all(&dir);
    }
}
