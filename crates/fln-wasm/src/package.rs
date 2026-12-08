//! OQ-12 offline package integrity verification, two-seat consensus gating,
//! and service-worker cache generation guard for the browser WASM Judge
//! (plan §16.4b, beads `fln-wasm-judge-browser-kvj` and
//! `franken_lean-wasm-judge-packaging-contract-xte`).
//!
//! Three fail-closed invariants enforced here:
//! 1. **Offline bundle integrity (`PackageManifestV1`)**: every required asset
//!    (`CoreWasm`, `WorkerScript`, `UiShell`) must be present, pinned to
//!    `PINNED_EPOCH` / `PIN_TAG` / `PIN_COMMIT`, match exact byte length and
//!    `Domain::ArtifactProduct` digest (in constant time), and carry zero
//!    unmanifested extra files.
//! 2. **Two-seat consensus (`reconcile_two_seat_verdicts`)**: `K1Kernel` and
//!    `IndependentChecker` are the only authoritative seats; disagreement
//!    always halts (`DisagreementHalt`), a skipped/missing seat fails closed
//!    (`SeatMissing`), `Inconclusive` never promotes (FL-INV-07), and
//!    [`UntrustedUiHint`] is a separate non-authoritative type that cannot be
//!    submitted as a seat verdict.
//! 3. **Service-worker cache generation guard (`OfflineCacheGenerationGuard`)**:
//!    detects mixed, downgraded, or digest-drifted service-worker caches and
//!    quarantines them until an atomic generation replacement completes.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use fln_core::mode::EpochId;
use fln_core::name::Name;
use fln_hash::domain::{Digest, Domain, DomainHasher};

use crate::{
    CapsuleError, PIN_COMMIT, PIN_TAG, PINNED_EPOCH, Verdict, ct_eq_32, hex_bytes, push_json_str,
};

/// Canonical schema of the OQ-12 offline Judge package manifest.
pub const SCHEMA_WASM_JUDGE_PACKAGE: &str = "fln.wasm-judge-package/1";

/// Canonical schema of two-seat consensus verdicts.
pub const SCHEMA_WASM_JUDGE_CONSENSUS: &str = "fln.wasm-judge-consensus/1";

/// Supported package manifest version (unknown versions fail closed).
pub const PACKAGE_MANIFEST_VERSION: u16 = 1;

/// Logical role of an asset inside the offline browser Judge package.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackageAssetRole {
    /// Compiled WASM verifier binary (required).
    CoreWasm,
    /// Web Worker isolation script executing verification off the UI thread (required).
    WorkerScript,
    /// Browser HTML/JS viewer shell (required).
    UiShell,
    /// Optional offline self-test `.flnpack` fixture bundle.
    FixtureBundle,
    /// Optional offline service-worker registration script.
    ServiceWorker,
}

impl PackageAssetRole {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CoreWasm => "core-wasm",
            Self::WorkerScript => "worker-script",
            Self::UiShell => "ui-shell",
            Self::FixtureBundle => "fixture-bundle",
            Self::ServiceWorker => "service-worker",
        }
    }

    pub const REQUIRED_ROLES: [Self; 3] = [Self::CoreWasm, Self::WorkerScript, Self::UiShell];
}

/// Compute the domain-separated digest of one offline package asset under
/// [`Domain::ArtifactProduct`], binding role, normalized relative path, and
/// exact bytes.
pub fn package_asset_digest(role: PackageAssetRole, path: &str, bytes: &[u8]) -> Digest {
    let mut hasher = DomainHasher::new(Domain::ArtifactProduct);
    update_len_prefixed(&mut hasher, SCHEMA_WASM_JUDGE_PACKAGE.as_bytes());
    update_len_prefixed(&mut hasher, role.as_str().as_bytes());
    update_len_prefixed(&mut hasher, path.as_bytes());
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
    hasher.finalize()
}

fn update_len_prefixed(hasher: &mut DomainHasher, bytes: &[u8]) {
    let len = bytes.len() as u64;
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

/// Single asset row inside [`PackageManifestV1`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageAssetSpec {
    pub path: String,
    pub role: PackageAssetRole,
    pub byte_len: u64,
    pub digest: Digest,
}

impl PackageAssetSpec {
    /// Construct a manifest row from concrete asset bytes.
    pub fn from_bytes(path: impl Into<String>, role: PackageAssetRole, bytes: &[u8]) -> Self {
        let path = path.into();
        let digest = package_asset_digest(role, &path, bytes);
        Self {
            path,
            role,
            byte_len: bytes.len() as u64,
            digest,
        }
    }
}

/// Versioned offline Judge bundle manifest (OQ-12).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageManifestV1 {
    pub version: u16,
    pub epoch: EpochId,
    pub pin_tag: String,
    pub pin_commit: String,
    /// Monotonically increasing service-worker cache generation (`>= 1`).
    pub generation: u64,
    pub assets: Vec<PackageAssetSpec>,
}

/// WebAssembly binary v1 magic + version header required for [`PackageAssetRole::CoreWasm`].
pub const WASM_BINARY_HEADER: &[u8; 8] = b"\0asm\x01\x00\x00\x00";

/// Fail-closed verification error for an offline Judge bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageError {
    UnsupportedVersion(u16),
    PinMismatch,
    InvalidGeneration,
    InvalidAssetPath(String),
    DuplicateAssetPath(String),
    MissingRequiredRole(PackageAssetRole),
    MissingAsset(String),
    UnmanifestedAsset(String),
    InvalidAssetContent {
        path: String,
        reason: &'static str,
    },
    SizeMismatch {
        path: String,
        expected: u64,
        observed: u64,
    },
    DigestMismatch {
        path: String,
        expected: Digest,
        observed: Digest,
    },
}

impl fmt::Display for PackageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedVersion(v) => write!(f, "unsupported package manifest version {v}"),
            Self::PinMismatch => write!(f, "package manifest epoch/pin mismatch"),
            Self::InvalidGeneration => write!(f, "package manifest generation must be >= 1"),
            Self::InvalidAssetPath(p) => write!(f, "unsafe or empty asset path: {p}"),
            Self::DuplicateAssetPath(p) => write!(f, "duplicate manifest asset path: {p}"),
            Self::MissingRequiredRole(r) => {
                write!(f, "package manifest missing required role {}", r.as_str())
            }
            Self::MissingAsset(p) => write!(f, "missing manifested asset: {p}"),
            Self::UnmanifestedAsset(p) => write!(f, "unexpected unmanifested asset: {p}"),
            Self::InvalidAssetContent { path, reason } => {
                write!(f, "invalid content for asset {path}: {reason}")
            }
            Self::SizeMismatch {
                path,
                expected,
                observed,
            } => write!(
                f,
                "asset {path} size mismatch: expected {expected}, observed {observed}"
            ),
            Self::DigestMismatch { path, .. } => write!(f, "asset {path} digest mismatch"),
        }
    }
}

/// Verified offline package bundle receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedPackageBundle {
    pub generation: u64,
    pub bundle_digest: Digest,
    pub asset_count: usize,
    pub total_bytes: u64,
}

impl VerifiedPackageBundle {
    /// Deterministic JSON rendering under [`SCHEMA_WASM_JUDGE_PACKAGE`].
    pub fn to_json(&self) -> String {
        use std::fmt::Write as _;

        let mut out = String::with_capacity(256);
        out.push_str("{\"schema\":");
        push_json_str(&mut out, SCHEMA_WASM_JUDGE_PACKAGE);
        let _ = write!(
            out,
            ",\"verified\":true,\"version\":{},\"epoch\":{},\"pin_tag\":",
            PACKAGE_MANIFEST_VERSION,
            PINNED_EPOCH.get()
        );
        push_json_str(&mut out, PIN_TAG);
        out.push_str(",\"pin_commit\":");
        push_json_str(&mut out, PIN_COMMIT);
        let _ = write!(
            out,
            ",\"generation\":{},\"asset_count\":{},\"total_bytes\":{},\"bundle_digest\":",
            self.generation, self.asset_count, self.total_bytes
        );
        push_json_str(&mut out, &hex_bytes(&self.bundle_digest.0));
        out.push('}');
        out
    }
}

impl PackageManifestV1 {
    /// Build a pinned manifest for `generation` and `assets`.
    pub fn pinned(generation: u64, assets: Vec<PackageAssetSpec>) -> Self {
        Self {
            version: PACKAGE_MANIFEST_VERSION,
            epoch: PINNED_EPOCH,
            pin_tag: PIN_TAG.to_owned(),
            pin_commit: PIN_COMMIT.to_owned(),
            generation,
            assets,
        }
    }

    /// Verify an observed offline file map against this manifest.
    ///
    /// Fails closed on unknown manifest versions, epoch/pin drift, generation
    /// 0, unsafe/duplicate paths, missing required roles, missing assets,
    /// unexpected extra files, size drift, or constant-time digest mismatch.
    pub fn verify_bundle(
        &self,
        observed_files: &BTreeMap<String, &[u8]>,
    ) -> Result<VerifiedPackageBundle, PackageError> {
        if self.version != PACKAGE_MANIFEST_VERSION {
            return Err(PackageError::UnsupportedVersion(self.version));
        }
        if self.epoch != PINNED_EPOCH || self.pin_tag != PIN_TAG || self.pin_commit != PIN_COMMIT {
            return Err(PackageError::PinMismatch);
        }
        if self.generation == 0 {
            return Err(PackageError::InvalidGeneration);
        }

        let mut declared: BTreeMap<&str, &PackageAssetSpec> = BTreeMap::new();
        let mut present_roles: BTreeSet<PackageAssetRole> = BTreeSet::new();
        for spec in &self.assets {
            if !is_safe_relative_asset_path(&spec.path) {
                return Err(PackageError::InvalidAssetPath(spec.path.clone()));
            }
            if declared.insert(spec.path.as_str(), spec).is_some() {
                return Err(PackageError::DuplicateAssetPath(spec.path.clone()));
            }
            present_roles.insert(spec.role);
        }

        for required in PackageAssetRole::REQUIRED_ROLES {
            if !present_roles.contains(&required) {
                return Err(PackageError::MissingRequiredRole(required));
            }
        }

        for observed_path in observed_files.keys() {
            if !declared.contains_key(observed_path.as_str()) {
                return Err(PackageError::UnmanifestedAsset(observed_path.clone()));
            }
        }

        let mut closure_hasher = DomainHasher::new(Domain::ArtifactClosure);
        update_len_prefixed(&mut closure_hasher, SCHEMA_WASM_JUDGE_PACKAGE.as_bytes());
        closure_hasher.update(&self.version.to_le_bytes());
        closure_hasher.update(&self.epoch.get().to_le_bytes());
        update_len_prefixed(&mut closure_hasher, self.pin_tag.as_bytes());
        update_len_prefixed(&mut closure_hasher, self.pin_commit.as_bytes());
        closure_hasher.update(&self.generation.to_le_bytes());

        let mut total_bytes = 0u64;
        for (path, spec) in &declared {
            let Some(&bytes) = observed_files.get(*path) else {
                return Err(PackageError::MissingAsset((*path).to_owned()));
            };
            let observed_len = bytes.len() as u64;
            if observed_len != spec.byte_len {
                return Err(PackageError::SizeMismatch {
                    path: spec.path.clone(),
                    expected: spec.byte_len,
                    observed: observed_len,
                });
            }
            let observed_digest = package_asset_digest(spec.role, &spec.path, bytes);
            if !ct_eq_32(&observed_digest.0, &spec.digest.0) {
                return Err(PackageError::DigestMismatch {
                    path: spec.path.clone(),
                    expected: spec.digest,
                    observed: observed_digest,
                });
            }
            validate_asset_content(spec.role, &spec.path, bytes)?;
            total_bytes = total_bytes.saturating_add(observed_len);
            update_len_prefixed(&mut closure_hasher, spec.role.as_str().as_bytes());
            update_len_prefixed(&mut closure_hasher, spec.path.as_bytes());
            closure_hasher.update(&spec.byte_len.to_le_bytes());
            closure_hasher.update(&spec.digest.0);
        }

        Ok(VerifiedPackageBundle {
            generation: self.generation,
            bundle_digest: closure_hasher.finalize(),
            asset_count: declared.len(),
            total_bytes,
        })
    }
}

fn validate_asset_content(
    role: PackageAssetRole,
    path: &str,
    bytes: &[u8],
) -> Result<(), PackageError> {
    match role {
        PackageAssetRole::CoreWasm => {
            if !bytes.starts_with(WASM_BINARY_HEADER) {
                return Err(PackageError::InvalidAssetContent {
                    path: path.to_owned(),
                    reason: "core-wasm asset must begin with WebAssembly v1 header (\\0asm\\x01\\x00\\x00\\x00)",
                });
            }
        }
        PackageAssetRole::WorkerScript | PackageAssetRole::UiShell => {
            if bytes.is_empty() {
                return Err(PackageError::InvalidAssetContent {
                    path: path.to_owned(),
                    reason: "required browser shell/worker asset must not be empty",
                });
            }
        }
        PackageAssetRole::FixtureBundle | PackageAssetRole::ServiceWorker => {}
    }
    Ok(())
}

fn is_safe_relative_asset_path(path: &str) -> bool {
    if path.is_empty()
        || path.starts_with('/')
        || path.ends_with('/')
        || path.contains('\\')
        || path.bytes().any(|b| b < 0x20 || b == 0x7f)
    {
        return false;
    }
    for segment in path.split('/') {
        if segment.is_empty() || segment == "." || segment == ".." {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Two-seat consensus reconciliation (Bet B3 / fln-wasm-judge-browser-kvj)
// ---------------------------------------------------------------------------

/// The two independent verification seats in the WASM Judge consensus model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EngineSeat {
    /// Primary K1 kernel seat.
    K1Kernel,
    /// Independent `fln-checker` seat.
    IndependentChecker,
}

impl EngineSeat {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::K1Kernel => "k1-kernel",
            Self::IndependentChecker => "independent-checker",
        }
    }
}

/// Non-authoritative UI-thread display hint.
///
/// Intentionally distinct from [`Verdict`] and [`EngineSeat`] with zero
/// conversion into either: the UI thread can never launder a hint into a
/// consensus seat verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UntrustedUiHint {
    pub label: String,
    pub suggested_accepted: bool,
    pub note: String,
}

/// Authoritative two-seat consensus outcome.
///
/// Disagreement always halts (never outvotes); a missing seat fails closed;
/// `Inconclusive` never promotes to acceptance or rejection (FL-INV-07).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConsensusVerdict {
    /// Both seats independently accepted the exact same declaration count.
    Accepted { declarations: u32 },
    /// Both seats independently rejected the capsule.
    Rejected {
        k1_first_rejection: Name,
        checker_first_rejection: Name,
        k1_rejection_count: u32,
        checker_rejection_count: u32,
    },
    /// Both seats agreed the capsule was malformed.
    Malformed {
        k1_error: CapsuleError,
        checker_error: CapsuleError,
    },
    /// At least one seat stopped inconclusively without semantic contradiction
    /// (FL-INV-07: never promoted to acceptance or rejection).
    Inconclusive {
        reason: String,
        k1: Verdict,
        checker: Verdict,
    },
    /// One or both seats failed to run or returned no report.
    SeatMissing {
        missing_seats: Vec<EngineSeat>,
        reason: String,
    },
    /// Seats reached conflicting authoritative verdicts (release-blocking halt).
    DisagreementHalt {
        k1: Verdict,
        checker: Verdict,
        reason: String,
    },
}

impl ConsensusVerdict {
    /// Returns `true` strictly when BOTH seats independently accepted the exact
    /// same declaration count.
    pub const fn is_accepted(&self) -> bool {
        matches!(self, Self::Accepted { .. })
    }

    /// Returns `true` when the two seats contradicted one another and halted.
    pub const fn is_disagreement_halt(&self) -> bool {
        matches!(self, Self::DisagreementHalt { .. })
    }

    /// Stable machine-readable consensus status string.
    pub const fn status(&self) -> &'static str {
        match self {
            Self::Accepted { .. } => "accepted",
            Self::Rejected { .. } => "rejected",
            Self::Malformed { .. } => "malformed",
            Self::Inconclusive { .. } => "inconclusive",
            Self::SeatMissing { .. } => "seat-missing",
            Self::DisagreementHalt { .. } => "disagreement-halt",
        }
    }

    /// Deterministic JSON rendering under [`SCHEMA_WASM_JUDGE_CONSENSUS`].
    pub fn to_json(&self) -> String {
        use std::fmt::Write as _;

        let mut out = String::with_capacity(256);
        out.push_str("{\"schema\":");
        push_json_str(&mut out, SCHEMA_WASM_JUDGE_CONSENSUS);
        out.push_str(",\"status\":");
        push_json_str(&mut out, self.status());
        let _ = write!(
            out,
            ",\"accepted\":{},\"halt\":{}",
            self.is_accepted(),
            self.is_disagreement_halt()
        );
        match self {
            Self::Accepted { declarations } => {
                let _ = write!(out, ",\"declarations\":{declarations}");
            }
            Self::Rejected {
                k1_first_rejection,
                checker_first_rejection,
                k1_rejection_count,
                checker_rejection_count,
            } => {
                out.push_str(",\"k1_first_rejection\":");
                push_json_str(&mut out, &k1_first_rejection.to_display_string());
                out.push_str(",\"checker_first_rejection\":");
                push_json_str(&mut out, &checker_first_rejection.to_display_string());
                let _ = write!(
                    out,
                    ",\"k1_rejection_count\":{k1_rejection_count},\"checker_rejection_count\":{checker_rejection_count}"
                );
            }
            Self::Malformed {
                k1_error,
                checker_error,
            } => {
                out.push_str(",\"k1_detail\":");
                push_json_str(&mut out, &k1_error.to_string());
                out.push_str(",\"checker_detail\":");
                push_json_str(&mut out, &checker_error.to_string());
            }
            Self::Inconclusive { reason, .. } => {
                out.push_str(",\"reason\":");
                push_json_str(&mut out, reason);
            }
            Self::SeatMissing {
                missing_seats,
                reason,
            } => {
                out.push_str(",\"missing_seats\":[");
                for (idx, seat) in missing_seats.iter().enumerate() {
                    if idx > 0 {
                        out.push(',');
                    }
                    push_json_str(&mut out, seat.as_str());
                }
                out.push_str("],\"reason\":");
                push_json_str(&mut out, reason);
            }
            Self::DisagreementHalt { reason, .. } => {
                out.push_str(",\"reason\":");
                push_json_str(&mut out, reason);
            }
        }
        out.push('}');
        out
    }
}

/// Reconcile the two independent Judge seats (`k1` and `checker`).
///
/// - Missing either seat -> [`ConsensusVerdict::SeatMissing`].
/// - Either seat `Inconclusive` -> [`ConsensusVerdict::Inconclusive`] (never
///   promoted to acceptance or rejection).
/// - Both `Accepted` with identical declaration counts -> [`ConsensusVerdict::Accepted`].
/// - Both `Accepted` with differing declaration counts -> [`ConsensusVerdict::DisagreementHalt`].
/// - Both `Rejected` -> [`ConsensusVerdict::Rejected`].
/// - Both `Malformed` -> [`ConsensusVerdict::Malformed`].
/// - Any cross-class mismatch (`Accepted` vs `Rejected`, `Accepted` vs
///   `Malformed`, `Rejected` vs `Malformed`) -> [`ConsensusVerdict::DisagreementHalt`].
pub fn reconcile_two_seat_verdicts(
    k1: Option<&Verdict>,
    checker: Option<&Verdict>,
) -> ConsensusVerdict {
    match (k1, checker) {
        (None, None) => ConsensusVerdict::SeatMissing {
            missing_seats: vec![EngineSeat::K1Kernel, EngineSeat::IndependentChecker],
            reason: "neither verification seat produced a verdict".to_owned(),
        },
        (None, Some(_)) => ConsensusVerdict::SeatMissing {
            missing_seats: vec![EngineSeat::K1Kernel],
            reason: "k1-kernel seat was skipped or missing".to_owned(),
        },
        (Some(_), None) => ConsensusVerdict::SeatMissing {
            missing_seats: vec![EngineSeat::IndependentChecker],
            reason: "independent-checker seat was skipped or missing".to_owned(),
        },
        (Some(k1_v), Some(chk_v)) => {
            if matches!(k1_v, Verdict::Inconclusive { .. })
                || matches!(chk_v, Verdict::Inconclusive { .. })
            {
                return ConsensusVerdict::Inconclusive {
                    reason: format!(
                        "non-authoritative stop (k1={}, checker={})",
                        k1_v.status(),
                        chk_v.status()
                    ),
                    k1: k1_v.clone(),
                    checker: chk_v.clone(),
                };
            }

            match (k1_v, chk_v) {
                (
                    Verdict::Accepted { declarations: d1 },
                    Verdict::Accepted { declarations: d2 },
                ) if d1 == d2 => ConsensusVerdict::Accepted { declarations: *d1 },
                (
                    Verdict::Accepted { declarations: d1 },
                    Verdict::Accepted { declarations: d2 },
                ) => ConsensusVerdict::DisagreementHalt {
                    k1: k1_v.clone(),
                    checker: chk_v.clone(),
                    reason: format!("accepted declaration count mismatch: k1={d1}, checker={d2}"),
                },
                (
                    Verdict::Rejected {
                        first_rejection: r1,
                        rejection_count: c1,
                    },
                    Verdict::Rejected {
                        first_rejection: r2,
                        rejection_count: c2,
                    },
                ) => ConsensusVerdict::Rejected {
                    k1_first_rejection: r1.clone(),
                    checker_first_rejection: r2.clone(),
                    k1_rejection_count: *c1,
                    checker_rejection_count: *c2,
                },
                (Verdict::Malformed(e1), Verdict::Malformed(e2)) => ConsensusVerdict::Malformed {
                    k1_error: e1.clone(),
                    checker_error: e2.clone(),
                },
                _ => ConsensusVerdict::DisagreementHalt {
                    k1: k1_v.clone(),
                    checker: chk_v.clone(),
                    reason: format!(
                        "seat verdict divergence: k1={}, checker={}",
                        k1_v.status(),
                        chk_v.status()
                    ),
                },
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Service-worker offline cache generation guard (OQ-12)
// ---------------------------------------------------------------------------

/// Decision returned by [`OfflineCacheGenerationGuard::audit_cache_state`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CacheAuditDecision {
    /// Cache holds exclusively the active verified generation with matching
    /// bundle digest.
    Healthy {
        generation: u64,
        bundle_digest: Digest,
    },
    /// Cache is stale, mixed across multiple generations, or has digest drift;
    /// service worker must halt execution and require atomic replacement.
    Quarantined {
        active_generation: u64,
        observed_generations: Vec<u64>,
        reason: String,
    },
}

/// Atomic cache replacement plan returned when activating a verified bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CacheReplacementPlan {
    pub active_generation: u64,
    pub active_bundle_digest: Digest,
    pub evict_generations: Vec<u64>,
    /// `true` when recovering from a quarantined/corrupted cache state,
    /// instructing the service worker to wipe and rewrite the target generation
    /// cleanly even if a corrupted cache bucket already existed under that ID.
    pub clear_quarantined_cache: bool,
}

/// Errors from [`OfflineCacheGenerationGuard::activate_verified_bundle`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CacheGenerationError {
    /// Generation 0 is reserved and cannot be activated.
    InvalidGeneration,
    /// Refused rollback to a generation older than the active generation.
    RollbackRefused {
        active_generation: u64,
        requested_generation: u64,
    },
    /// Same generation number presented with a different bundle digest.
    SameGenerationDigestDrift {
        generation: u64,
        expected: Digest,
        observed: Digest,
    },
}

/// Guards a browser service worker against stale, rolled-back, or mixed-version
/// offline Judge caches.
#[derive(Debug, Clone)]
pub struct OfflineCacheGenerationGuard {
    active_generation: u64,
    active_bundle_digest: Digest,
    quarantined: bool,
    known_generations: BTreeSet<u64>,
}

impl OfflineCacheGenerationGuard {
    /// Initialize the guard from an already-verified offline package bundle.
    pub fn from_verified_bundle(bundle: &VerifiedPackageBundle) -> Self {
        let mut known_generations = BTreeSet::new();
        known_generations.insert(bundle.generation);
        Self {
            active_generation: bundle.generation,
            active_bundle_digest: bundle.bundle_digest,
            quarantined: false,
            known_generations,
        }
    }

    pub const fn active_generation(&self) -> u64 {
        self.active_generation
    }

    pub const fn active_bundle_digest(&self) -> Digest {
        self.active_bundle_digest
    }

    pub const fn is_quarantined(&self) -> bool {
        self.quarantined
    }

    /// Audit the currently cached service-worker generation entries
    /// `(generation, bundle_digest)`.
    ///
    /// Any empty cache, mixed multi-generation cache, stale generation, or
    /// digest drift enters quarantine (`is_quarantined() == true`) until
    /// [`Self::activate_verified_bundle`] replaces it atomically.
    pub fn audit_cache_state(&mut self, observed: &[(u64, Digest)]) -> CacheAuditDecision {
        let observed_generations: Vec<u64> = observed
            .iter()
            .map(|(gen_id, _)| *gen_id)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        // Track every observed cache generation (including rogue or stale ones)
        // so the subsequent atomic replacement plan always evicts them.
        self.known_generations
            .extend(observed_generations.iter().copied());

        if observed.is_empty() {
            self.quarantined = true;
            return CacheAuditDecision::Quarantined {
                active_generation: self.active_generation,
                observed_generations,
                reason: "offline service-worker cache is empty".to_owned(),
            };
        }

        if observed_generations.len() > 1 {
            self.quarantined = true;
            return CacheAuditDecision::Quarantined {
                active_generation: self.active_generation,
                observed_generations,
                reason: "mixed offline cache generations detected".to_owned(),
            };
        }

        let sole_gen = observed_generations[0];
        if sole_gen != self.active_generation {
            self.quarantined = true;
            return CacheAuditDecision::Quarantined {
                active_generation: self.active_generation,
                observed_generations,
                reason: format!(
                    "stale or unexpected cache generation {sole_gen} (expected {})",
                    self.active_generation
                ),
            };
        }

        for (_, digest) in observed {
            if !ct_eq_32(&digest.0, &self.active_bundle_digest.0) {
                self.quarantined = true;
                return CacheAuditDecision::Quarantined {
                    active_generation: self.active_generation,
                    observed_generations,
                    reason: "cached bundle digest does not match verified active generation"
                        .to_owned(),
                };
            }
        }

        if self.quarantined {
            return CacheAuditDecision::Quarantined {
                active_generation: self.active_generation,
                observed_generations,
                reason: "cache guard remains quarantined until explicit verified activation"
                    .to_owned(),
            };
        }

        CacheAuditDecision::Healthy {
            generation: self.active_generation,
            bundle_digest: self.active_bundle_digest,
        }
    }

    /// Atomically activate a verified package bundle (strictly newer generation,
    /// or re-activating the exact active generation+digest to clear quarantine),
    /// returning the list of older generations that the service worker must evict.
    pub fn activate_verified_bundle(
        &mut self,
        bundle: &VerifiedPackageBundle,
    ) -> Result<CacheReplacementPlan, CacheGenerationError> {
        if bundle.generation == 0 {
            return Err(CacheGenerationError::InvalidGeneration);
        }
        if bundle.generation < self.active_generation {
            return Err(CacheGenerationError::RollbackRefused {
                active_generation: self.active_generation,
                requested_generation: bundle.generation,
            });
        }
        if bundle.generation == self.active_generation
            && !ct_eq_32(&bundle.bundle_digest.0, &self.active_bundle_digest.0)
        {
            return Err(CacheGenerationError::SameGenerationDigestDrift {
                generation: bundle.generation,
                expected: self.active_bundle_digest,
                observed: bundle.bundle_digest,
            });
        }

        let was_quarantined = self.quarantined;
        let evict_generations: Vec<u64> = self
            .known_generations
            .iter()
            .copied()
            .filter(|&g| g != bundle.generation)
            .collect();

        self.active_generation = bundle.generation;
        self.active_bundle_digest = bundle.bundle_digest;
        self.quarantined = false;
        self.known_generations.clear();
        self.known_generations.insert(bundle.generation);

        Ok(CacheReplacementPlan {
            active_generation: self.active_generation,
            active_bundle_digest: self.active_bundle_digest,
            evict_generations,
            clear_quarantined_cache: was_quarantined,
        })
    }
}
