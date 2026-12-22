//! **fln-wasm** — the WASM-clean offline sealed-capsule Judge (plan §16.4b).
//!
//! Decodes real `fln.capsule.olean-replay/1` `.flnpack` archives
//! (`CartridgeArchiveV1`) and standalone `.olean` artifact chains in pure
//! `#![forbid(unsafe_code)]` Rust with zero filesystem, network, or unsafe
//! dependencies, then independently checks every declaration through
//! `fln-checker`'s own `.olean` reader and verification seat.
//!
//! Also provides:
//! - [`transparency`]: offline RFC 6962 / RFC 9162 Merkle inclusion,
//!   consistency, and capsule-bound receipt-attestation verification;
//! - [`browse`]: bounded, paginated declaration browsing and cycle-safe
//!   dependency-graph slice inspection sharing the single verified decode path;
//! - [`package`]: OQ-12 offline package integrity verification, two-seat
//!   consensus gating, and service-worker cache generation guarding.
//!
//! Resource exhaustion and checker deferrals always yield `Verdict::Inconclusive`
//! (FL-INV-07) and are never promoted to acceptance or rejection.
//! The offline browser package in `crates/fln-wasm/browser` runs this independent
//! seat. A second K1 WASM seat, live transparency-log verification, and
//! stock-browser E2E remain tracked under `fln-wasm-judge-browser-kvj` and
//! `franken_lean-wasm-judge-packaging-contract-xte`.

#![forbid(unsafe_code)]

pub mod browse;
pub mod consumer;
mod declaration_plan;
mod declaration_root;
pub mod dual_seat;
mod import_repeats;
pub mod package;
pub mod transparency;

pub use dual_seat::{
    verify_flnpack_capsule_dual_seat, verify_flnpack_capsule_dual_seat_json,
    verify_olean_parts_dual_seat, verify_olean_parts_dual_seat_json,
};

pub use browse::{
    BrowseError, BrowseQuery, CapsuleBinding, CapsuleBrowser, CapsuleInspectionReport,
    DEFAULT_MAX_DEP_SLICE_DEPTH, DEFAULT_MAX_DEP_SLICE_NODES, DeclarationKind, DeclarationPage,
    DeclarationSummary, DependencyClosureSlice, DependencySliceNode, MAX_BROWSE_PAGE_SIZE,
    ModuleSummary, SCHEMA_WASM_JUDGE_BROWSE, SCHEMA_WASM_JUDGE_DEPS, inspect_flnpack_capsule,
};
pub use consumer::{
    ArtifactBinding, AxiomPolicy, BudgetKind, CONSUMER_SCOPE_STATEMENT, ConsumerBudget,
    ConsumerPolicy, GateDecision, JudgmentStatus, ModuleBinding, OfflineJudgment, RejectClass,
    SCHEMA_OFFLINE_CAPSULE_JUDGMENT, SUPPORTED_CARTRIDGE_ARCHIVE_VERSION,
    SUPPORTED_CARTRIDGE_MANIFEST_VERSION, SUPPORTED_OLEAN_VERSIONS,
    SUPPORTED_SEMANTIC_PROFILE_VERSION, StatementBinding, StatementExpectation,
    SupportedInputVersions, UnsupportedClass, decl_content_digest_from_checker,
    judge_flnpack_capsule, judge_flnpack_capsule_json, judge_flnpack_capsule_with_cancel,
    judge_olean_parts, judge_olean_parts_json, judge_olean_parts_with_cancel,
    statement_identity_digest,
};
pub use package::{
    CacheAuditDecision, CacheGenerationError, CacheReplacementPlan, ConsensusVerdict, EngineSeat,
    OfflineCacheGenerationGuard, PACKAGE_MANIFEST_VERSION, PackageAssetRole, PackageAssetSpec,
    PackageError, PackageManifestV1, SCHEMA_WASM_JUDGE_CONSENSUS, SCHEMA_WASM_JUDGE_PACKAGE,
    UntrustedUiHint, VerifiedPackageBundle, WASM_BINARY_HEADER, package_asset_digest,
    reconcile_two_seat_verdicts,
};
pub use transparency::{
    ConsistencyProof, InclusionProof, LogCheckpoint, MAX_MERKLE_PROOF_DEPTH, ReceiptAttestation,
    ReceiptClaim, SCHEMA_TRANSPARENCY_RECEIPT, SCHEMA_WASM_JUDGE_TRANSPARENCY, TransparencyError,
    TransparencyLogTree, VerifiedTransparencyReport, empty_tree_root, tlog_leaf_hash,
    tlog_node_hash, verify_consistency_proof, verify_inclusion_proof, verify_receipt_attestation,
};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use declaration_plan::{PlanError, UnitKind, plan_declarations};
use fln_checker::admit::{
    AdmissionBudget, BlockVerdict, InductiveVerdict, QuotientVerdict, Verdict as CheckerVerdict,
    admit, admit_block, admit_inductive, admit_quotient,
};
use fln_checker::environment::{
    ConstantEntry, ConstantEnvironment, ConstantKind, ConstantSafety, DefinitionSafety,
    EnvironmentBudget, EnvironmentOutcome,
};
use fln_checker::olean::{OleanReadError, OleanReader, OleanReading};
use fln_checker::wire::{NamePart, WireName};
use fln_core::mode::{EpochId, Mode, ReproducibilityProfile};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_hash::canon::{CanonReader, CanonWriter, Canonical, DecodeBudget, SchemaId};
use fln_hash::cartridge::{
    CartridgeArchiveV1, CartridgeDecodeBudgetsV1, CartridgeObjectIdV1, CartridgeObjectKindV1,
    CartridgeRefusalV1, CartridgeTransportStateV1, ObjectPortabilityV1, ObjectRequirementV1,
};
use fln_hash::domain::Digest;

// ---------------------------------------------------------------------------
// §16.4b — capsule format & pinned replay schema
// ---------------------------------------------------------------------------

/// Magic bytes at the start of a `.flnproof` capsule.
pub const CAPSULE_MAGIC: &[u8; 8] = b"FLNPRF\x00\x01";

/// Numeric epoch of the pinned v4.36.0 toolchain artifacts.
pub const PINNED_EPOCH: EpochId = EpochId::new(4_036_000);

/// Pinned Reference tag and commit bound into `fln.capsule.olean-replay/1`.
pub const PIN_TAG: &str = "v4.36.0";
pub const PIN_COMMIT: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";

/// Canonical schema of the semantic `.olean` replay profile inside `.flnpack`.
pub const SCHEMA_OLEAN_CAPSULE: SchemaId = SchemaId {
    name: "fln.capsule.olean-replay",
    version: 1,
};

/// Canonical schema of the machine-readable JSON verdict emitted by
/// [`Verdict::to_json`], [`verify_flnpack_capsule_json`], and
/// [`verify_olean_parts_json`].
pub const SCHEMA_WASM_JUDGE_VERDICT: &str = "fln.wasm-judge-verdict/1";

/// A sealed proof capsule ready for verification.
#[derive(Debug, Clone)]
pub struct SealedCapsule {
    /// Content hash of the capsule (for integrity check).
    pub content_hash: [u8; 32],
    /// Number of declarations in the capsule.
    pub declaration_count: u32,
    /// Axiom set fingerprint (must match the verifier's expected axiom set).
    pub axiom_fingerprint: [u8; 16],
    /// Compressed declaration payload size in bytes.
    pub payload_bytes: u64,
}

/// Capsule format error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CapsuleError {
    /// Magic bytes do not match or archive framing is invalid.
    BadMagic,
    /// Integrity check failed.
    IntegrityMismatch {
        expected: [u8; 32],
        observed: [u8; 32],
    },
    /// Unsupported capsule or semantic-profile version.
    UnsupportedVersion(u8),
    /// Payload exceeds the verification budget.
    PayloadTooLarge { observed: u64, limit: u64 },
    /// Axiom fingerprint or pin/epoch binding does not match.
    AxiomMismatch,
    /// Truncated, incomplete, legacy-only, or malformed capsule.
    Truncated,
    /// A missing import, cycle, or conflicting declaration prevents closed replay.
    ModuleGraph(String),
}

impl fmt::Display for CapsuleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadMagic => write!(
                f,
                "not a valid .flnpack/.flnproof capsule, or its contents were altered"
            ),
            Self::IntegrityMismatch { .. } => write!(f, "capsule integrity check failed"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported capsule version {v}"),
            Self::PayloadTooLarge { observed, limit } => {
                write!(f, "payload {observed} bytes exceeds limit {limit}")
            }
            Self::AxiomMismatch => write!(f, "axiom or epoch/pin binding mismatch"),
            Self::Truncated => write!(f, "truncated, legacy-only, or malformed capsule"),
            Self::ModuleGraph(detail) => write!(f, "invalid module closure: {detail}"),
        }
    }
}

// ---------------------------------------------------------------------------
// §16.4b — verification verdict
// ---------------------------------------------------------------------------

/// The outcome of capsule verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// Every declaration in the capsule was independently admitted.
    Accepted {
        /// Number of declarations verified.
        declarations: u32,
    },
    /// One or more declarations were rejected by the independent checker.
    Rejected {
        /// Name of the first rejected declaration.
        first_rejection: Name,
        /// Total rejections found before stopping.
        rejection_count: u32,
    },
    /// Verification could not complete within the budget or hit a non-decision
    /// (FL-INV-07: never promoted to acceptance or rejection).
    Inconclusive {
        /// Declarations verified before stopping.
        verified_so_far: u32,
        /// Reason for early termination.
        reason: String,
    },
    /// The capsule itself is malformed, corrupt, legacy-only, or unsupported.
    Malformed(CapsuleError),
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Accepted { declarations } => {
                write!(f, "accepted: {declarations} declarations verified")
            }
            Self::Rejected {
                first_rejection,
                rejection_count,
            } => {
                write!(
                    f,
                    "rejected: {rejection_count} rejections (first: {first_rejection:?})"
                )
            }
            Self::Inconclusive {
                verified_so_far,
                reason,
            } => {
                write!(
                    f,
                    "inconclusive: {verified_so_far} verified, stopped: {reason}"
                )
            }
            Self::Malformed(error) => write!(f, "malformed capsule: {error}"),
        }
    }
}

impl Verdict {
    /// Returns `true` strictly when every declaration in the capsule was
    /// independently accepted. `Inconclusive` and `Malformed` are never
    /// promoted to acceptance (FL-INV-07).
    pub const fn is_accepted(&self) -> bool {
        matches!(self, Self::Accepted { .. })
    }

    /// Stable machine-readable verdict class.
    pub const fn status(&self) -> &'static str {
        match self {
            Self::Accepted { .. } => "accepted",
            Self::Rejected { .. } => "rejected",
            Self::Inconclusive { .. } => "inconclusive",
            Self::Malformed(_) => "malformed",
        }
    }

    /// Whether this verdict is a decisive semantic judgment by the independent
    /// checker (`Accepted` or `Rejected`), as opposed to an inconclusive stop
    /// or malformed input (FL-INV-07).
    pub const fn is_authoritative(&self) -> bool {
        matches!(self, Self::Accepted { .. } | Self::Rejected { .. })
    }

    /// Process exit code following FL-INV-07 separation:
    /// - `0`: `Accepted` (authoritative acceptance)
    /// - `1`: `Rejected` (authoritative semantic rejection)
    /// - `2`: `Malformed` (corrupt/unsupported input; non-authoritative)
    /// - `3`: `Inconclusive` (budget/deferral/I/O stop; never acceptance or rejection)
    pub const fn exit_code(&self) -> u8 {
        match self {
            Self::Accepted { .. } => 0,
            Self::Rejected { .. } => 1,
            Self::Malformed(_) => 2,
            Self::Inconclusive { .. } => 3,
        }
    }

    /// Deterministic, zero-dependency JSON rendering of this verdict under
    /// [`SCHEMA_WASM_JUDGE_VERDICT`], bound to [`PIN_TAG`], [`PIN_COMMIT`],
    /// and [`PINNED_EPOCH`].
    pub fn to_json(&self) -> String {
        use std::fmt::Write as _;

        let mut out = String::with_capacity(256);
        out.push_str("{\"schema\":");
        push_json_str(&mut out, SCHEMA_WASM_JUDGE_VERDICT);
        out.push_str(",\"pin_tag\":");
        push_json_str(&mut out, PIN_TAG);
        out.push_str(",\"pin_commit\":");
        push_json_str(&mut out, PIN_COMMIT);
        let _ = write!(out, ",\"epoch\":{}", PINNED_EPOCH.get());
        out.push_str(",\"status\":");
        push_json_str(&mut out, self.status());
        let _ = write!(
            out,
            ",\"accepted\":{},\"authority\":{}",
            self.is_accepted(),
            self.is_authoritative()
        );
        match self {
            Self::Accepted { declarations } => {
                let _ = write!(out, ",\"declarations\":{declarations}");
            }
            Self::Rejected {
                first_rejection,
                rejection_count,
            } => {
                out.push_str(",\"first_rejection\":");
                push_json_str(&mut out, &first_rejection.to_display_string());
                let _ = write!(out, ",\"rejection_count\":{rejection_count}");
            }
            Self::Inconclusive {
                verified_so_far,
                reason,
            } => {
                let _ = write!(out, ",\"verified_so_far\":{verified_so_far},\"reason\":");
                push_json_str(&mut out, reason);
            }
            Self::Malformed(error) => {
                out.push_str(",\"error_kind\":");
                push_json_str(&mut out, capsule_error_kind(error));
                out.push_str(",\"detail\":");
                push_json_str(&mut out, &error.to_string());
                match error {
                    CapsuleError::IntegrityMismatch { expected, observed } => {
                        out.push_str(",\"expected_hex\":");
                        push_json_str(&mut out, &hex_bytes(expected));
                        out.push_str(",\"observed_hex\":");
                        push_json_str(&mut out, &hex_bytes(observed));
                    }
                    CapsuleError::UnsupportedVersion(version) => {
                        let _ = write!(out, ",\"version\":{version}");
                    }
                    CapsuleError::PayloadTooLarge { observed, limit } => {
                        let _ = write!(out, ",\"observed\":{observed},\"limit\":{limit}");
                    }
                    CapsuleError::BadMagic
                    | CapsuleError::AxiomMismatch
                    | CapsuleError::Truncated
                    | CapsuleError::ModuleGraph(_) => {}
                }
            }
        }
        out.push('}');
        out
    }
}

const fn capsule_error_kind(error: &CapsuleError) -> &'static str {
    match error {
        CapsuleError::BadMagic => "bad-magic",
        CapsuleError::IntegrityMismatch { .. } => "integrity-mismatch",
        CapsuleError::UnsupportedVersion(_) => "unsupported-version",
        CapsuleError::PayloadTooLarge { .. } => "payload-too-large",
        CapsuleError::AxiomMismatch => "axiom-mismatch",
        CapsuleError::Truncated => "truncated",
        CapsuleError::ModuleGraph(_) => "module-graph",
    }
}

pub(crate) fn hex_bytes(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        out.push(DIGITS[usize::from(byte >> 4)] as char);
        out.push(DIGITS[usize::from(byte & 0x0f)] as char);
    }
    out
}

#[inline]
pub(crate) fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    std::hint::black_box(diff) == 0
}

pub(crate) fn push_json_str(out: &mut String, text: &str) {
    use std::fmt::Write as _;

    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

// ---------------------------------------------------------------------------
// §16.4b — verification budget
// ---------------------------------------------------------------------------

/// Resource budget for WASM verification.
#[derive(Debug, Clone, Copy)]
pub struct VerificationBudget {
    /// Maximum declarations to verify.
    pub max_declarations: u32,
    /// Maximum payload bytes to decode/expand.
    pub max_payload_bytes: u64,
    /// Maximum checker reduction/inference steps per declaration. Also bounds
    /// each planning/import-comparison pass per module and scratch-name
    /// preparation per repeated theorem.
    pub max_steps: u64,
}

impl Default for VerificationBudget {
    fn default() -> Self {
        Self {
            max_declarations: 100_000,
            max_payload_bytes: 256 * 1024 * 1024,
            max_steps: 100_000_000,
        }
    }
}

// ---------------------------------------------------------------------------
// Real offline verification over CartridgeArchiveV1 + fln-checker
// ---------------------------------------------------------------------------

struct ModuleRow {
    name: Name,
    public: CartridgeObjectIdV1,
    companions: Option<(CartridgeObjectIdV1, CartridgeObjectIdV1)>,
    base_root: Digest,
    result_root: Digest,
    declarations: u64,
}

struct DecodedProfile {
    base_root: Digest,
    result_root: Digest,
    modules: Vec<ModuleRow>,
}

pub(crate) struct DecodedModule {
    pub(crate) name: Name,
    pub(crate) imports: Vec<Name>,
    pub(crate) base_root: Digest,
    pub(crate) result_root: Digest,
    pub(crate) constants: Vec<ConstantEntry>,
}

pub(crate) struct DecodedCapsule {
    pub(crate) receipt_id: CartridgeObjectIdV1,
    pub(crate) base_root: Digest,
    pub(crate) result_root: Digest,
    pub(crate) modules: Vec<DecodedModule>,
}

impl ModuleRow {
    fn objects(&self) -> impl Iterator<Item = CartridgeObjectIdV1> {
        std::iter::once(self.public).chain(
            self.companions
                .into_iter()
                .flat_map(|(server, private)| [server, private]),
        )
    }
}

pub(crate) fn wire_name_to_core(wire: &WireName) -> Name {
    let mut name = Name::anonymous();
    for part in wire.parts() {
        match part {
            NamePart::Text(s) => name = Name::str(name, s.as_str()),
            NamePart::Numeric { value, .. } => name = Name::num(name, *value),
        }
    }
    name
}

fn checker_budgets(budget: VerificationBudget) -> (AdmissionBudget, EnvironmentBudget) {
    let steps = budget.max_steps;
    let mut admission = AdmissionBudget::unlimited();
    admission.inference.max_steps = steps;
    admission.inference.whnf.max_steps = steps;
    admission.inference.defeq.max_slow_comparisons = steps;
    admission.inference.defeq.quick.max_comparisons = steps;
    admission.inference.defeq.whnf.max_steps = steps;
    admission.sort_whnf.max_steps = steps;
    admission.conversion.max_slow_comparisons = steps;
    admission.conversion.quick.max_comparisons = steps;
    admission.conversion.whnf.max_steps = steps;

    let mut env_budget = EnvironmentBudget::unlimited();
    env_budget.max_constants = u64::from(budget.max_declarations).max(1);
    env_budget.max_owned_units = budget.max_payload_bytes.max(1_048_576);
    (admission, env_budget)
}

fn decode_semantic_profile(
    bytes: &[u8],
    max_profile_bytes: u64,
) -> Result<DecodedProfile, Verdict> {
    let decode_nodes = max_profile_bytes.saturating_mul(2).max(4_096);
    let mut reader =
        CanonReader::with_budget(bytes, DecodeBudget::new(max_profile_bytes, decode_nodes));

    let read_err = |reader: &CanonReader<'_>| -> Verdict {
        if reader.exhausted().is_some() {
            Verdict::Inconclusive {
                verified_so_far: 0,
                reason: "semantic profile decode budget exhausted".to_string(),
            }
        } else {
            Verdict::Malformed(CapsuleError::Truncated)
        }
    };

    let schema_name = reader.str().map_err(|_| read_err(&reader))?;
    if schema_name != SCHEMA_OLEAN_CAPSULE.name {
        return Err(Verdict::Malformed(CapsuleError::BadMagic));
    }
    let version = reader.u16().map_err(|_| read_err(&reader))?;
    if version != SCHEMA_OLEAN_CAPSULE.version {
        let clamped = u8::try_from(version).unwrap_or(u8::MAX);
        return Err(Verdict::Malformed(CapsuleError::UnsupportedVersion(
            clamped,
        )));
    }
    let low = u128::from(reader.u64().map_err(|_| read_err(&reader))?);
    let high = u128::from(reader.u64().map_err(|_| read_err(&reader))?);
    let epoch = EpochId::new(low | (high << 64));
    if epoch != PINNED_EPOCH {
        return Err(Verdict::Malformed(CapsuleError::AxiomMismatch));
    }
    let mode_tag = reader.u8().map_err(|_| read_err(&reader))?;
    let repro_tag = reader.u8().map_err(|_| read_err(&reader))?;
    if mode_tag != Mode::Sound.tag() || repro_tag != ReproducibilityProfile::Standard.tag() {
        return Err(Verdict::Malformed(CapsuleError::AxiomMismatch));
    }
    let pin_tag = reader.str().map_err(|_| read_err(&reader))?;
    let pin_commit = reader.str().map_err(|_| read_err(&reader))?;
    if pin_tag != PIN_TAG || pin_commit != PIN_COMMIT {
        return Err(Verdict::Malformed(CapsuleError::AxiomMismatch));
    }
    let _options = KVMap::read_body(&mut reader).map_err(|_| read_err(&reader))?;
    let base_root = read_digest(&mut reader).map_err(|_| read_err(&reader))?;
    let result_root = read_digest(&mut reader).map_err(|_| read_err(&reader))?;
    let count = reader.u64().map_err(|_| read_err(&reader))?;
    if count == 0 || count > (bytes.len() / 113) as u64 {
        return Err(Verdict::Malformed(CapsuleError::Truncated));
    }
    let mut modules: Vec<ModuleRow> = Vec::with_capacity(count as usize);
    for _ in 0..count {
        let name = Name::read_body(&mut reader).map_err(|_| read_err(&reader))?;
        if name.is_anonymous() || modules.last().is_some_and(|row| row.name >= name) {
            return Err(Verdict::Malformed(CapsuleError::Truncated));
        }
        let public =
            CartridgeObjectIdV1::new(read_digest(&mut reader).map_err(|_| read_err(&reader))?);
        let has_companions = reader.bool().map_err(|_| read_err(&reader))?;
        let companions = if has_companions {
            let server =
                CartridgeObjectIdV1::new(read_digest(&mut reader).map_err(|_| read_err(&reader))?);
            let private =
                CartridgeObjectIdV1::new(read_digest(&mut reader).map_err(|_| read_err(&reader))?);
            Some((server, private))
        } else {
            None
        };
        let mod_base = read_digest(&mut reader).map_err(|_| read_err(&reader))?;
        let mod_result = read_digest(&mut reader).map_err(|_| read_err(&reader))?;
        let declarations = reader.u64().map_err(|_| read_err(&reader))?;
        modules.push(ModuleRow {
            name,
            public,
            companions,
            base_root: mod_base,
            result_root: mod_result,
            declarations,
        });
    }
    let exhausted = reader.exhausted().is_some();
    if reader.finish().is_err() {
        return Err(if exhausted {
            Verdict::Inconclusive {
                verified_so_far: 0,
                reason: "semantic profile decode budget exhausted".to_string(),
            }
        } else {
            Verdict::Malformed(CapsuleError::Truncated)
        });
    }
    Ok(DecodedProfile {
        base_root,
        result_root,
        modules,
    })
}

fn read_digest(reader: &mut CanonReader<'_>) -> Result<Digest, ()> {
    let mut bytes = [0u8; 32];
    for b in &mut bytes {
        *b = reader.u8().map_err(|_| ())?;
    }
    Ok(Digest(bytes))
}

pub(crate) fn object_starts_with(
    archive: &CartridgeArchiveV1,
    object: &fln_hash::cartridge::CartridgeObjectV1,
    prefix: &[u8],
) -> bool {
    let mut matched = 0usize;
    for chunk_ref in &object.chunks {
        let Some(frame) = archive.frames.iter().find(|f| f.id == chunk_ref.id) else {
            return false;
        };
        let need = prefix.len() - matched;
        let take = frame.bytes.len().min(need);
        if frame.bytes[..take] != prefix[matched..matched + take] {
            return false;
        }
        matched += take;
        if matched == prefix.len() {
            return true;
        }
    }
    false
}

pub(crate) fn decode_module_parts(
    parts: &[&[u8]],
    max_objects: u64,
) -> Result<OleanReading, Verdict> {
    if !matches!(parts.len(), 1 | 3) {
        return Err(Verdict::Malformed(CapsuleError::Truncated));
    }
    let decode = |parts: &[&[u8]]| -> Result<OleanReading, Verdict> {
        let read_error = |error| match error {
            OleanReadError::Budget { visited } => Verdict::Inconclusive {
                verified_so_far: 0,
                reason: format!("olean decode object budget exhausted after {visited} objects"),
            },
            OleanReadError::UnsupportedVersion(version) => {
                Verdict::Malformed(CapsuleError::UnsupportedVersion(version))
            }
            _ => Verdict::Malformed(CapsuleError::Truncated),
        };
        let reader = OleanReader::new(parts, max_objects).map_err(read_error)?;
        // The generated pin uses GMP and no reserved flags. The profile's pin
        // is a claim; every artifact part must independently carry that pin.
        if !reader.headers_match(1, PIN_TAG.trim_start_matches('v'), PIN_COMMIT) {
            return Err(Verdict::Malformed(CapsuleError::AxiomMismatch));
        }
        reader.constants().map_err(read_error)
    };
    let public = decode(&parts[..1])?;
    if public.is_module != (parts.len() == 3) {
        return Err(Verdict::Malformed(CapsuleError::Truncated));
    }
    if parts.len() == 1 {
        return Ok(public);
    }
    // All three parts must decode. Public metadata supplies the import graph;
    // the private array supplies the bodies checked by the Judge.
    let server = decode(&parts[..2])?;
    let private = decode(parts)?;
    if !server.is_module || !private.is_module {
        return Err(Verdict::Malformed(CapsuleError::Truncated));
    }
    if server.imports != public.imports || private.imports != public.imports {
        return Err(Verdict::Malformed(CapsuleError::ModuleGraph(
            "companion imports differ from the exported module".to_owned(),
        )));
    }
    let mut private_by_name = BTreeMap::new();
    for entry in &private.constants {
        if private_by_name.insert(entry.name(), entry).is_some() {
            return Err(companion_disagreement(
                "private",
                entry,
                "duplicate declaration",
            ));
        }
    }
    for (part, view) in [("public", public), ("server", server)] {
        let mut seen = BTreeSet::new();
        for entry in &view.constants {
            if !seen.insert(entry.name()) {
                return Err(companion_disagreement(part, entry, "duplicate declaration"));
            }
            let Some(checked) = private_by_name.get(entry.name()) else {
                return Err(companion_disagreement(
                    part,
                    entry,
                    "absent from the private part",
                ));
            };
            if !agrees_with_private(entry, checked) {
                return Err(companion_disagreement(
                    part,
                    entry,
                    "differs from the private declaration",
                ));
            }
        }
    }
    Ok(private)
}

fn companion_disagreement(part: &str, entry: &ConstantEntry, reason: &str) -> Verdict {
    Verdict::Malformed(CapsuleError::ModuleGraph(format!(
        "{part} declaration {}: {reason}",
        wire_name_to_core(entry.name()).to_display_string()
    )))
}

// Lean/AddDecl.lean:131 strips theorem, definition and opaque bodies by
// exporting an axiom with the same ConstantVal and safety (for definitions at
// the v4.36.0 pin, `isUnsafe := defn.safety != .safe`, so both `partial` and
// `unsafe` definitions erase to unsafe axioms). Every body that a part does
// expose must be the one we actually check. Reading digests ignore arena
// layout and sharing, while binding the statement, body and kind metadata.
pub(crate) fn agrees_with_private(exported: &ConstantEntry, private: &ConstantEntry) -> bool {
    let a = exported.declaration();
    let b = private.declaration();
    if a.kind() == b.kind() {
        return exported.reading_digest() == private.reading_digest();
    }
    let expected_safety = match b.definition_body() {
        Some(body) if body.safety() != DefinitionSafety::Safe => ConstantSafety::Unsafe,
        _ => b.safety(),
    };
    a.kind() == ConstantKind::Axiom
        && matches!(
            b.kind(),
            ConstantKind::Theorem | ConstantKind::Definition | ConstantKind::Opaque
        )
        && a.safety() == expected_safety
        && a.level_parameters() == b.level_parameters()
        && fln_checker::reading::expr_digest(a.type_())
            == fln_checker::reading::expr_digest(b.type_())
}

/// Single shared decode path for `.flnpack` capsules used by both
/// [`verify_flnpack_capsule`] and [`browse::inspect_flnpack_capsule`].
pub(crate) fn decode_flnpack_capsule(
    bytes: &[u8],
    budget: VerificationBudget,
) -> Result<DecodedCapsule, Verdict> {
    if bytes.len() as u64 > budget.max_payload_bytes {
        return Err(Verdict::Inconclusive {
            verified_so_far: 0,
            reason: format!(
                "archive size {} exceeds byte budget {}",
                bytes.len(),
                budget.max_payload_bytes
            ),
        });
    }
    let decode_nodes = budget.max_payload_bytes.saturating_mul(2).max(4_096);
    let decode_budget = DecodeBudget::new(budget.max_payload_bytes, decode_nodes);
    let archive = match CartridgeArchiveV1::from_canonical_bytes_budgeted(
        bytes,
        CartridgeDecodeBudgetsV1 {
            archive: decode_budget,
            manifest: decode_budget,
        },
    ) {
        Outcome::Complete(Ok(archive)) => archive,
        Outcome::Complete(Err(CartridgeRefusalV1::UnsupportedVersion { seen, .. })) => {
            return Err(Verdict::Malformed(CapsuleError::UnsupportedVersion(
                u8::try_from(seen).unwrap_or(u8::MAX),
            )));
        }
        Outcome::Complete(Err(_)) => return Err(Verdict::Malformed(CapsuleError::BadMagic)),
        Outcome::Inconclusive(stop) => {
            return Err(Verdict::Inconclusive {
                verified_so_far: 0,
                reason: format!("archive decode budget exhausted: {stop:?}"),
            });
        }
        Outcome::InternalFault(fault) => {
            return Err(Verdict::Inconclusive {
                verified_so_far: 0,
                reason: format!("archive decode internal fault: {fault:?}"),
            });
        }
    };

    if !matches!(
        archive.transport_state(),
        CartridgeTransportStateV1::Complete | CartridgeTransportStateV1::Sealed { .. }
    ) {
        return Err(Verdict::Malformed(CapsuleError::Truncated));
    }

    let expanded: u64 = archive
        .manifest
        .objects
        .iter()
        .fold(0u64, |acc, obj| acc.saturating_add(obj.len));
    if expanded > budget.max_payload_bytes {
        return Err(Verdict::Inconclusive {
            verified_so_far: 0,
            reason: format!(
                "expanded capsule size {expanded} exceeds budget {}",
                budget.max_payload_bytes
            ),
        });
    }

    // Locate the unique semantic receipt marker.
    let mut marker = CanonWriter::new();
    marker.str(SCHEMA_OLEAN_CAPSULE.name);
    let marker = marker.into_bytes();
    let mut candidate = None;
    for object in &archive.manifest.objects {
        if object_starts_with(&archive, object, &marker) && candidate.replace(object.id).is_some() {
            return Err(Verdict::Malformed(CapsuleError::Truncated));
        }
    }
    let Some(receipt_id) = candidate else {
        // Legacy integrity-only archive without a semantic profile.
        return Err(Verdict::Malformed(CapsuleError::Truncated));
    };

    let max_profile_bytes = budget.max_payload_bytes.min(8 * 1024 * 1024);
    let profile_bytes = match archive.assemble_object(receipt_id, max_profile_bytes) {
        Outcome::Complete(Ok(Some(b))) => b,
        Outcome::Complete(Ok(None)) => return Err(Verdict::Malformed(CapsuleError::Truncated)),
        Outcome::Complete(Err(_)) => return Err(Verdict::Malformed(CapsuleError::BadMagic)),
        Outcome::Inconclusive(stop) => {
            return Err(Verdict::Inconclusive {
                verified_so_far: 0,
                reason: format!("profile assembly budget exhausted: {stop:?}"),
            });
        }
        Outcome::InternalFault(fault) => {
            return Err(Verdict::Inconclusive {
                verified_so_far: 0,
                reason: format!("profile assembly fault: {fault:?}"),
            });
        }
    };

    let profile = decode_semantic_profile(&profile_bytes, max_profile_bytes)?;
    let modules = profile.modules;

    if archive.manifest.epoch != PINNED_EPOCH {
        return Err(Verdict::Malformed(CapsuleError::AxiomMismatch));
    }
    if archive.manifest.root_receipts.as_slice() != [receipt_id] {
        return Err(Verdict::Malformed(CapsuleError::Truncated));
    }
    let Some(receipt) = archive.manifest.object(receipt_id) else {
        return Err(Verdict::Malformed(CapsuleError::Truncated));
    };
    if receipt.kind != CartridgeObjectKindV1::Receipt
        || receipt.requirement != ObjectRequirementV1::Required
        || receipt.portability != ObjectPortabilityV1::EpochBound
    {
        return Err(Verdict::Malformed(CapsuleError::Truncated));
    }

    let mut bound = BTreeSet::from([receipt_id]);
    let mut presented_bytes = 0u64;
    let mut declared_count = 0u64;
    for row in &modules {
        declared_count = declared_count.saturating_add(row.declarations);
        if declared_count > u64::from(budget.max_declarations) {
            return Err(Verdict::Inconclusive {
                verified_so_far: 0,
                reason: format!(
                    "declaration count {declared_count} exceeds budget {}",
                    budget.max_declarations
                ),
            });
        }
        for obj_id in row.objects() {
            let Some(meta) = archive.manifest.object(obj_id) else {
                return Err(Verdict::Malformed(CapsuleError::Truncated));
            };
            if meta.kind != CartridgeObjectKindV1::Declaration
                || meta.requirement != ObjectRequirementV1::Required
                || meta.portability != ObjectPortabilityV1::EpochBound
            {
                return Err(Verdict::Malformed(CapsuleError::Truncated));
            }
            // A shared object may be decoded under many module names. Bound
            // that presentation cost as well as the unique transport bytes.
            presented_bytes = presented_bytes.saturating_add(meta.len);
            if presented_bytes > budget.max_payload_bytes {
                return Err(Verdict::Inconclusive {
                    verified_so_far: 0,
                    reason: format!(
                        "module input size {presented_bytes} exceeds byte budget {}",
                        budget.max_payload_bytes
                    ),
                });
            }
            bound.insert(obj_id);
        }
    }

    let mut assembled_objects: BTreeMap<CartridgeObjectIdV1, Vec<u8>> = BTreeMap::new();
    for object in &archive.manifest.objects {
        if !bound.contains(&object.id)
            && (object.requirement == ObjectRequirementV1::Required
                || matches!(
                    object.kind,
                    CartridgeObjectKindV1::Declaration
                        | CartridgeObjectKindV1::Dependency
                        | CartridgeObjectKindV1::Receipt
                ))
        {
            return Err(Verdict::Malformed(CapsuleError::Truncated));
        }
        if object.id == receipt_id {
            continue;
        }
        match archive.assemble_object(object.id, budget.max_payload_bytes) {
            Outcome::Complete(Ok(Some(data))) => {
                if bound.contains(&object.id) {
                    assembled_objects.insert(object.id, data);
                }
            }
            Outcome::Complete(Ok(None)) => return Err(Verdict::Malformed(CapsuleError::Truncated)),
            Outcome::Complete(Err(_)) => {
                return Err(Verdict::Malformed(CapsuleError::IntegrityMismatch {
                    expected: object.id.digest().0,
                    observed: [0u8; 32],
                }));
            }
            Outcome::Inconclusive(stop) => {
                return Err(Verdict::Inconclusive {
                    verified_so_far: 0,
                    reason: format!("object assembly budget exhausted: {stop:?}"),
                });
            }
            Outcome::InternalFault(fault) => {
                return Err(Verdict::Inconclusive {
                    verified_so_far: 0,
                    reason: format!("object assembly fault: {fault:?}"),
                });
            }
        }
    }

    let max_objects = budget.max_payload_bytes.max(65_536);
    let mut decoded = Vec::with_capacity(modules.len());
    for row in &modules {
        let Some(public_bytes) = assembled_objects.get(&row.public) else {
            return Err(Verdict::Malformed(CapsuleError::Truncated));
        };
        let mut parts: Vec<&[u8]> = vec![public_bytes.as_slice()];
        if let Some((server_id, private_id)) = row.companions {
            let (Some(s), Some(p)) = (
                assembled_objects.get(&server_id),
                assembled_objects.get(&private_id),
            ) else {
                return Err(Verdict::Malformed(CapsuleError::Truncated));
            };
            parts.push(s.as_slice());
            parts.push(p.as_slice());
        }
        let reading = decode_module_parts(&parts, max_objects)?;
        if row.declarations != reading.constants.len() as u64 {
            return Err(Verdict::Malformed(CapsuleError::Truncated));
        }
        decoded.push(DecodedModule {
            name: row.name.clone(),
            imports: reading
                .imports
                .iter()
                .map(|import| wire_name_to_core(&import.module))
                .collect(),
            base_root: row.base_root,
            result_root: row.result_root,
            constants: reading.constants,
        });
    }

    Ok(DecodedCapsule {
        receipt_id,
        base_root: profile.base_root,
        result_root: profile.result_root,
        modules: decoded,
    })
}

/// Verify a sealed `.flnpack` capsule (`fln.capsule.olean-replay/1`) offline
/// using `fln-checker`'s WASM-clean independent `.olean` reader and checker seat.
///
/// Requires a valid semantic profile; legacy integrity-only capsules return
/// `Verdict::Malformed(CapsuleError::Truncated)`.
/// Compatible theorem repeats are independently rechecked without replacing
/// their imported binding. Nonidentical axiom/axiom subsumption remains unsupported.
pub fn verify_flnpack_capsule(bytes: &[u8], budget: VerificationBudget) -> Verdict {
    match decode_flnpack_capsule(bytes, budget) {
        Ok(capsule) => check_module_closure(&capsule.modules, budget),
        Err(verdict) => verdict,
    }
}

/// Verify a standalone `.olean` part chain (`[X.olean]` or
/// `[X.olean, X.olean.server, X.olean.private]`) offline through
/// `fln-checker`'s WASM-clean independent reader and checker seat.
pub fn verify_olean_parts(parts: &[&[u8]], budget: VerificationBudget) -> Verdict {
    let total_bytes: u64 = parts
        .iter()
        .fold(0u64, |acc, part| acc.saturating_add(part.len() as u64));
    if total_bytes > budget.max_payload_bytes {
        return Verdict::Inconclusive {
            verified_so_far: 0,
            reason: format!(
                "olean input size {total_bytes} exceeds byte budget {}",
                budget.max_payload_bytes
            ),
        };
    }
    let max_objects = budget.max_payload_bytes.max(65_536);
    let reading = match decode_module_parts(parts, max_objects) {
        Ok(r) => r,
        Err(verdict) => return verdict,
    };
    if let Some(import) = reading.imports.first() {
        return Verdict::Malformed(CapsuleError::ModuleGraph(format!(
            "standalone artifact requires import {}",
            wire_name_to_core(&import.module).to_display_string()
        )));
    }
    check_constant_stream(&reading.constants, budget)
}

/// Verify a sealed `.flnpack` capsule and render its deterministic
/// [`SCHEMA_WASM_JUDGE_VERDICT`] JSON report for WASM/browser hosts.
pub fn verify_flnpack_capsule_json(archive_bytes: &[u8], budget: VerificationBudget) -> String {
    verify_flnpack_capsule(archive_bytes, budget).to_json()
}

/// Verify a standalone `.olean` part chain and render its deterministic
/// [`SCHEMA_WASM_JUDGE_VERDICT`] JSON report for WASM/browser hosts.
pub fn verify_olean_parts_json(parts: &[&[u8]], budget: VerificationBudget) -> String {
    verify_olean_parts(parts, budget).to_json()
}

/// The profile sorts module names for canonical encoding; that is not their
/// dependency order. Resolve the independently decoded imports before checking,
/// then give each module exactly its own transitive import environment.
pub(crate) fn check_module_closure(
    modules: &[DecodedModule],
    budget: VerificationBudget,
) -> Verdict {
    // A capsule claims one final environment. Exact repeats and compatible
    // theorem/erased-axiom signatures may coexist, but every new proof must
    // still be admitted in its own module's actual import closure below.
    let mut global_names: BTreeMap<_, (&ConstantEntry, Digest)> = BTreeMap::new();
    for module in modules {
        let mut comparison_work = budget.max_steps;
        for entry in &module.constants {
            let digest = entry.reading_digest();
            if let Some((previous, previous_digest)) = global_names.get(entry.name()) {
                if *previous_digest != digest {
                    match import_repeats::compatible(previous, entry, &mut comparison_work) {
                        Ok(true) => {}
                        Ok(false) => return conflicting_declaration(entry),
                        Err(reason) => {
                            return Verdict::Inconclusive {
                                verified_so_far: 0,
                                reason: reason.to_owned(),
                            };
                        }
                    }
                }
            } else {
                global_names.insert(entry.name(), (entry, digest));
            }
        }
    }
    let by_name: BTreeMap<_, _> = modules
        .iter()
        .enumerate()
        .map(|(index, module)| (&module.name, index))
        .collect();
    let mut dependencies = Vec::with_capacity(modules.len());
    let mut dependants = vec![Vec::new(); modules.len()];
    let mut pending = Vec::with_capacity(modules.len());
    let mut ready = BTreeSet::new();
    for (index, module) in modules.iter().enumerate() {
        let mut imports = BTreeSet::new();
        for name in &module.imports {
            let Some(&dependency) = by_name.get(name) else {
                return Verdict::Malformed(CapsuleError::ModuleGraph(format!(
                    "{} imports missing module {}",
                    module.name.to_display_string(),
                    name.to_display_string()
                )));
            };
            if imports.insert(dependency) {
                dependants[dependency].push(index);
            }
        }
        pending.push(imports.len());
        if imports.is_empty() {
            ready.insert(index);
        }
        dependencies.push(imports);
    }
    let mut order = Vec::with_capacity(modules.len());
    while let Some(index) = ready.pop_first() {
        order.push(index);
        for &dependent in &dependants[index] {
            pending[dependent] -= 1;
            if pending[dependent] == 0 {
                ready.insert(dependent);
            }
        }
    }
    if order.len() != modules.len() {
        return Verdict::Malformed(CapsuleError::ModuleGraph("import cycle".to_owned()));
    }

    let (_, env_budget) = checker_budgets(budget);
    let mut verified = 0;
    let mut import_work = 0u64;
    let mut admitted: Vec<Option<ConstantEnvironment>> = vec![None; modules.len()];
    for index in order {
        let mut comparison_work = budget.max_steps;
        // Start from the largest already checked direct import. Persistent
        // snapshots make a single-parent chain an O(1) clone per module, not
        // repeated validation of its entire transitive closure. Other direct
        // imports contribute only constants absent from that snapshot.
        let base = dependencies[index]
            .iter()
            .copied()
            .max_by_key(|&dependency| {
                admitted[dependency]
                    .as_ref()
                    .map_or(0, ConstantEnvironment::len)
            });
        let mut env = match base {
            Some(dependency) => match &admitted[dependency] {
                Some(environment) => environment.clone(),
                None => return missing_import_snapshot(verified),
            },
            None => ConstantEnvironment::empty(),
        };
        for &dependency in &dependencies[index] {
            if Some(dependency) == base {
                continue;
            }
            let Some(imported) = &admitted[dependency] else {
                return missing_import_snapshot(verified);
            };
            for (name, declaration) in imported.constants() {
                import_work = import_work.saturating_add(1);
                if import_work > budget.max_payload_bytes {
                    return Verdict::Inconclusive {
                        verified_so_far: verified,
                        reason: "import environment presentation budget exhausted".to_owned(),
                    };
                }
                if let Some(existing) = env.find(name) {
                    // Shared import snapshots have shared term/name storage.
                    // Preserve their equality shortcut before cloning or
                    // hashing a common ancestor's complete proof reading.
                    if existing != declaration {
                        let previous = ConstantEntry::new(name.clone(), existing.clone());
                        let entry = ConstantEntry::new(name.clone(), declaration.clone());
                        if previous.reading_digest() != entry.reading_digest() {
                            match import_repeats::compatible(
                                &previous,
                                &entry,
                                &mut comparison_work,
                            ) {
                                Ok(true) => {}
                                Ok(false) => return conflicting_declaration(&entry),
                                Err(reason) => {
                                    return Verdict::Inconclusive {
                                        verified_so_far: verified,
                                        reason: reason.to_owned(),
                                    };
                                }
                            }
                        }
                    }
                    // Both imported variants were independently admitted in
                    // their original closures. Retain the deterministic first
                    // representative, as native import merging does.
                } else {
                    let entry = ConstantEntry::new(name.clone(), declaration.clone());
                    env = match extend_env(&env, &entry, env_budget, verified) {
                        Ok(next) => next,
                        Err(verdict) => return verdict,
                    };
                }
            }
        }
        match check_constant_stream_in(&modules[index].constants, budget, &mut env, verified) {
            Verdict::Accepted { declarations } => {
                verified = declarations;
                admitted[index] = Some(env);
            }
            other => return other,
        }
    }
    Verdict::Accepted {
        declarations: verified,
    }
}

fn conflicting_declaration(entry: &ConstantEntry) -> Verdict {
    Verdict::Malformed(CapsuleError::ModuleGraph(format!(
        "conflicting declaration {} across capsule modules",
        wire_name_to_core(entry.name()).to_display_string()
    )))
}

fn missing_import_snapshot(verified: u32) -> Verdict {
    Verdict::Inconclusive {
        verified_so_far: verified,
        reason: "internal fault: topological import has no checked snapshot".to_owned(),
    }
}

fn extend_env(
    env: &ConstantEnvironment,
    item: &ConstantEntry,
    env_budget: EnvironmentBudget,
    verified: u32,
) -> Result<ConstantEnvironment, Verdict> {
    match env.extend(item.clone(), env_budget) {
        EnvironmentOutcome::Complete { environment, .. } => Ok(environment),
        EnvironmentOutcome::Inconclusive(stop) => Err(Verdict::Inconclusive {
            verified_so_far: verified,
            reason: format!("environment budget exhausted: {stop:?}"),
        }),
        EnvironmentOutcome::Refused { .. } => Err(Verdict::Rejected {
            first_rejection: wire_name_to_core(item.name()),
            rejection_count: 1,
        }),
        EnvironmentOutcome::InternalFault { fault, .. } => Err(Verdict::Inconclusive {
            verified_so_far: verified,
            reason: format!("environment fault: {fault:?}"),
        }),
    }
}

/// Reconstruct atomic declaration units and dependency order from decoded
/// constants, then independently admit every unit under `budget`.
fn check_constant_stream(entries: &[ConstantEntry], budget: VerificationBudget) -> Verdict {
    check_constant_stream_in(entries, budget, &mut ConstantEnvironment::empty(), 0)
}

fn check_constant_stream_in(
    entries: &[ConstantEntry],
    budget: VerificationBudget,
    env: &mut ConstantEnvironment,
    already_verified: u32,
) -> Verdict {
    if (entries.len() as u64).saturating_add(u64::from(already_verified))
        > u64::from(budget.max_declarations)
    {
        return Verdict::Inconclusive {
            verified_so_far: already_verified,
            reason: format!(
                "declaration count {} exceeds budget {}",
                entries.len(),
                budget.max_declarations
            ),
        };
    }

    let plan = match plan_declarations(entries, env, budget.max_steps) {
        Ok(plan) => plan,
        Err(PlanError::Rejected(name)) => {
            return Verdict::Rejected {
                first_rejection: wire_name_to_core(&name),
                rejection_count: 1,
            };
        }
        Err(PlanError::Inconclusive(reason)) => {
            return Verdict::Inconclusive {
                verified_so_far: already_verified,
                reason: reason.to_owned(),
            };
        }
    };
    let (admission_budget, env_budget) = checker_budgets(budget);
    let mut verified = already_verified.saturating_add(plan.already_present);
    for index in plan.order {
        let unit = &plan.units[index];
        let entry = &entries[unit.members[0]];
        let rejection = || Verdict::Rejected {
            first_rejection: wire_name_to_core(entry.name()),
            rejection_count: 1,
        };
        let stopped = |reason| Verdict::Inconclusive {
            verified_so_far: verified,
            reason,
        };
        let mut grouped = Vec::new();
        let members = if unit.kind == UnitKind::Single {
            std::slice::from_ref(entry)
        } else {
            if grouped.try_reserve_exact(unit.members.len()).is_err() {
                return stopped("declaration unit allocation failed".to_owned());
            }
            grouped.extend(unit.members.iter().map(|&index| entries[index].clone()));
            grouped.as_slice()
        };
        match unit.kind {
            UnitKind::Quotient => match admit_quotient(env, members, admission_budget) {
                QuotientVerdict::Admitted(_) => {}
                QuotientVerdict::Rejected(_) => return rejection(),
                QuotientVerdict::Inconclusive(stop) => {
                    return stopped(format!("quotient admission budget exhausted: {stop:?}"));
                }
                QuotientVerdict::InternalFault(fault) => {
                    return stopped(format!("quotient admission fault: {fault:?}"));
                }
            },
            UnitKind::Inductive => {
                match admit_inductive(env, members, admission_budget, env_budget) {
                    InductiveVerdict::Admitted(_) => {}
                    InductiveVerdict::Rejected(_) => return rejection(),
                    InductiveVerdict::Deferred(reason) => {
                        return stopped(format!("inductive block deferred: {reason:?}"));
                    }
                    InductiveVerdict::Inconclusive(stop) => {
                        return stopped(format!("inductive admission budget exhausted: {stop:?}"));
                    }
                    InductiveVerdict::InternalFault(fault) => {
                        return stopped(format!("inductive admission fault: {fault:?}"));
                    }
                }
            }
            UnitKind::Mutual => match admit_block(env, members, admission_budget) {
                BlockVerdict::Admitted(_) => {}
                BlockVerdict::Rejected(_) => return rejection(),
                BlockVerdict::MemberRejected { member, .. } => {
                    return Verdict::Rejected {
                        first_rejection: wire_name_to_core(&member),
                        rejection_count: 1,
                    };
                }
                BlockVerdict::MemberDeferred { deferred, .. } => {
                    return stopped(format!("mutual block deferred: {deferred:?}"));
                }
                BlockVerdict::MemberInconclusive { stop, .. } => {
                    return stopped(format!("mutual admission budget exhausted: {stop:?}"));
                }
                BlockVerdict::MemberFault { fault, .. } => {
                    return stopped(format!("mutual admission fault: {fault:?}"));
                }
            },
            UnitKind::Single => match admit(env, entry, admission_budget) {
                CheckerVerdict::Admitted(_) => {}
                CheckerVerdict::Rejected(_) => return rejection(),
                CheckerVerdict::Deferred(reason) => {
                    return stopped(format!("declaration deferred: {reason:?}"));
                }
                CheckerVerdict::Inconclusive(stop) => {
                    return stopped(format!("admission budget exhausted: {stop:?}"));
                }
                CheckerVerdict::InternalFault(fault) => {
                    return stopped(format!("admission internal fault: {fault:?}"));
                }
            },
        }
        for item in members {
            match extend_env(env, item, env_budget, verified) {
                Ok(next) => *env = next,
                Err(verdict) => return verdict,
            }
            verified = verified.saturating_add(1);
        }
    }

    // Repeats are intentionally absent from the local dependency owners. A
    // helper can refer to the already checked imported theorem, while a new
    // proof of that theorem can refer to the helper without a false cycle.
    for index in plan.repeats {
        let entry = &entries[index];
        if entry.declaration().kind() == ConstantKind::Theorem {
            let fresh = match import_repeats::fresh_theorem(entry, env, budget.max_steps) {
                Ok(fresh) => fresh,
                Err(reason) => {
                    return Verdict::Inconclusive {
                        verified_so_far: verified,
                        reason: reason.to_owned(),
                    };
                }
            };
            let stopped = |reason| Verdict::Inconclusive {
                verified_so_far: verified,
                reason,
            };
            match admit(env, &fresh, admission_budget) {
                CheckerVerdict::Admitted(_) => {}
                CheckerVerdict::Rejected(_) => {
                    return Verdict::Rejected {
                        first_rejection: wire_name_to_core(entry.name()),
                        rejection_count: 1,
                    };
                }
                CheckerVerdict::Deferred(reason) => {
                    return stopped(format!("repeated theorem deferred: {reason:?}"));
                }
                CheckerVerdict::Inconclusive(stop) => {
                    return stopped(format!(
                        "repeated theorem admission budget exhausted: {stop:?}"
                    ));
                }
                CheckerVerdict::InternalFault(fault) => {
                    return stopped(format!("repeated theorem admission fault: {fault:?}"));
                }
            }
        }
        // Compatible erased axioms carry no body to recheck. Neither kind
        // replaces the imported binding or publishes a scratch declaration.
        verified = verified.saturating_add(1);
    }

    Verdict::Accepted {
        declarations: verified,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verdict_json_enforces_fl_inv_07_and_escapes_control_chars() {
        let accepted = Verdict::Accepted { declarations: 42 };
        assert!(accepted.is_accepted());
        assert!(accepted.is_authoritative());
        assert_eq!(accepted.exit_code(), 0);
        let accepted_json = accepted.to_json();
        assert!(accepted_json.contains("\"schema\":\"fln.wasm-judge-verdict/1\""));
        assert!(accepted_json.contains("\"pin_tag\":\"v4.36.0\""));
        assert!(accepted_json.contains("\"status\":\"accepted\""));
        assert!(accepted_json.contains("\"accepted\":true"));
        assert!(accepted_json.contains("\"authority\":true"));
        assert!(accepted_json.contains("\"declarations\":42"));

        let rejected = Verdict::Rejected {
            first_rejection: Name::from_components(["Evil", "quote\"slash\\n"]),
            rejection_count: 1,
        };
        assert!(!rejected.is_accepted());
        assert!(rejected.is_authoritative());
        assert_eq!(rejected.exit_code(), 1);
        let rejected_json = rejected.to_json();
        assert!(rejected_json.contains("\"status\":\"rejected\""));
        assert!(rejected_json.contains("\"accepted\":false"));
        assert!(rejected_json.contains("\"authority\":true"));
        assert!(rejected_json.contains("quote\\\"slash\\\\n"));

        let inconclusive = Verdict::Inconclusive {
            verified_so_far: 7,
            reason: "step limit\n\t\x01hit".to_owned(),
        };
        assert!(!inconclusive.is_accepted());
        assert!(!inconclusive.is_authoritative());
        assert_eq!(inconclusive.exit_code(), 3);
        let inc_json = inconclusive.to_json();
        assert!(inc_json.contains("\"status\":\"inconclusive\""));
        assert!(inc_json.contains("\"accepted\":false"));
        assert!(inc_json.contains("\"authority\":false"));
        assert!(inc_json.contains("\"verified_so_far\":7"));
        assert!(inc_json.contains("step limit\\n\\t\\u0001hit"));

        let integrity = Verdict::Malformed(CapsuleError::IntegrityMismatch {
            expected: [0xab; 32],
            observed: [0x01; 32],
        });
        assert!(!integrity.is_accepted());
        assert!(!integrity.is_authoritative());
        assert_eq!(integrity.exit_code(), 2);
        let integrity_json = integrity.to_json();
        assert!(integrity_json.contains("\"error_kind\":\"integrity-mismatch\""));
        assert!(integrity_json.contains(&format!("\"expected_hex\":\"{}\"", "ab".repeat(32))));
        assert!(integrity_json.contains(&format!("\"observed_hex\":\"{}\"", "01".repeat(32))));

        let version = Verdict::Malformed(CapsuleError::UnsupportedVersion(9));
        assert!(version.to_json().contains("\"version\":9"));

        let too_large = Verdict::Malformed(CapsuleError::PayloadTooLarge {
            observed: 2048,
            limit: 1024,
        });
        assert!(
            too_large
                .to_json()
                .contains("\"observed\":2048,\"limit\":1024")
        );
    }
}
