//! Bridge connecting the `fln-admission` verification council (`K1` +
//! `fln-checker`) directly to canonical multi-seat consensus receipts
//! (`fln_hash::receipt`), durable append-only transparency logs
//! (`fln_hash::transparency`), and the deterministic foreign external-witness
//! sampling seam (plan §8.3b–§8.3c; beads `franken_lean-gii`, `franken_lean-d2h5`,
//! `franken_lean-nix9`).
//!
//! # Constitutional invariants enforced here
//!
//! 1. **Zero-outvote disagreement halts (Bet B3).** Every emitted receipt's
//!    [`ConsensusStatusV1`] is computed exclusively by
//!    [`fln_hash::receipt::evaluate_consensus`] inside
//!    [`ConsensusReceiptV1::build`]. Any disagreement between K1, `fln-checker`,
//!    or an `ExternalWitness` halts consensus and is refused by the agreed
//!    publication lane.
//! 2. **Inconclusive is never acceptance or rejection (`FL-INV-07`).** Resource
//!    exhaustion, cooperative cancellation, unsupported-construct deferrals, and
//!    internal faults map strictly to [`SeatOutcomeV1::Exhausted`] or
//!    [`SeatOutcomeV1::NoAnswer`] — never `Accepted` or `Rejected`.
//! 3. **Deterministic foreign-witness sampling (no runtime randomness).**
//!    [`ExternalWitnessSamplePolicyV1`] derives sampling buckets exclusively from
//!    domain-separated `Domain::ShadowSampling` digests of declaration content
//!    and witness identity, combined with the versioned [`RiskProfile`] floor.
//! 4. **Attestation boundary.** `VerificationPolicy::CompatBench` receipts are
//!    strictly observational and are refused from the attestable transparency
//!    log; halted or rejected receipts never enter the accepted log.

use std::fmt;
use std::path::{Path, PathBuf};

use fln_checker::admit::{AdmissionRejection, AdmissionStop, Verdict as CheckerVerdict};
use fln_checker::defeq::DefEqStop;
use fln_checker::infer::{InferenceRefusal, InferenceStop};
use fln_checker::policy::{ContentDigest, RiskProfile, VerificationPolicy};
use fln_checker::whnf::WhnfStop;
use fln_core::mode::{BuildProfileId, ContentRoot, EpochId, Mode, ReproducibilityProfile};
use fln_core::outcome::{InconclusiveCause, Outcome};
use fln_hash::certificate::{ClaimedRejectionV1, ConsensusPolicyV1, FuelProfileV1};
use fln_hash::domain::{Digest, Domain, DomainHasher, hash};
use fln_hash::receipt::{
    ConsensusHaltReasonV1, ConsensusReceiptV1, ConsensusStatusV1, OperationalEnvelopeV1,
    PublishedReceiptV1, ReceiptProvenanceV1, ReceiptPublishError, ReceiptPublisherV1,
    ReceiptRefusalV1, ReceiptSeatKindV1, SeatEvidenceV1, SeatNoAnswerReasonV1, SeatOutcomeV1,
    SeatResourceKindV1, WitnessAttestationV1,
};
use fln_hash::root::LogicalRoot;
use fln_hash::transparency::{LogStoreError, TransparencyEntryV1, TransparencyLogStoreV1};
use fln_kernel::council::SeatOrigin;
use fln_kernel::verdict::{RejectClass, Verdict as KernelVerdict};

use crate::{AUTHORITY, CheckedOlean, CheckedOleanModule, CheckedOleanSet, DeclarationAdmission};

/// Schema identifier for the foreign external-witness sampling policy.
pub const EXTERNAL_WITNESS_SAMPLE_SCHEMA: &str = "fln.witness.sample/1";

/// Default deterministic denominator for `Standard` external-witness sampling (1 in 64).
pub const DEFAULT_EXTERNAL_WITNESS_DENOMINATOR: u16 = 64;

/// Default engine identifier for Crucible K1 inside consensus receipts.
pub const ENGINE_ID_KERNEL_K1: &str = "fln-kernel-k1";
/// Default engine identifier for the structurally independent checker seat.
pub const ENGINE_ID_INDEPENDENT_CHECKER: &str = "fln-checker";
/// Default engine identifier for Crucible K2 (NbE accelerator lane).
pub const ENGINE_ID_KERNEL_K2: &str = "fln-kernel-k2";
/// Default engine identifier for the simple proof-certificate verifier seat.
pub const ENGINE_ID_SIMPLE_VERIFIER: &str = "fln-simple-verifier";

/// Execution substrate on which a checker or external witness ran.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExecutionSubstrate {
    /// Native host binary or in-process Rust library execution.
    Native,
    /// Offline WebAssembly WASI preview-1 execution (`wasm32-wasip1`).
    Wasm32Wasip1,
}

impl ExecutionSubstrate {
    pub const fn as_str(self) -> &'static str {
        match self {
            ExecutionSubstrate::Native => "native",
            ExecutionSubstrate::Wasm32Wasip1 => "wasm32-wasip1",
        }
    }
}

/// External witness tools supported by the §8.3c sampling seam.
///
/// Only witnesses whose [`Self::seat_origin`] is
/// [`SeatOrigin::IndependentImplementation`] provide genuine checker
/// independence. [`ExternalWitnessKind::Lean4Checker`] re-executes the pinned
/// Reference C++ kernel (`SeatOrigin::ReferenceKernelOracle`) and never counts
/// as an independent implementation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExternalWitnessKind {
    /// Upstream `lean4checker` re-running the pinned Reference kernel
    /// (`ReferenceKernelOracle`, NOT an independent implementation).
    Lean4Checker,
    /// Independent Lean-in-Lean `lean4lean` checker over exported declarations.
    Lean4Lean,
    /// Independent Rust `nanoda_bin` checker over exported declarations.
    Nanoda,
    /// Standalone offline WASM/WASI Judge executing on a foreign execution substrate.
    WasmJudge,
}

impl ExternalWitnessKind {
    pub const ALL: [ExternalWitnessKind; 4] = [
        ExternalWitnessKind::Lean4Checker,
        ExternalWitnessKind::Lean4Lean,
        ExternalWitnessKind::Nanoda,
        ExternalWitnessKind::WasmJudge,
    ];

    pub const fn engine_id(self) -> &'static str {
        match self {
            ExternalWitnessKind::Lean4Checker => "ext-lean4checker",
            ExternalWitnessKind::Lean4Lean => "ext-lean4lean",
            ExternalWitnessKind::Nanoda => "ext-nanoda",
            ExternalWitnessKind::WasmJudge => "ext-fln-wasm-judge",
        }
    }

    pub fn from_engine_id(engine_id: &str) -> Option<Self> {
        match engine_id {
            "ext-lean4checker" => Some(ExternalWitnessKind::Lean4Checker),
            "ext-lean4lean" => Some(ExternalWitnessKind::Lean4Lean),
            "ext-nanoda" => Some(ExternalWitnessKind::Nanoda),
            "ext-fln-wasm-judge" => Some(ExternalWitnessKind::WasmJudge),
            _ => None,
        }
    }

    /// Constitutional origin classification separating genuine independent
    /// implementations from re-execution of the pinned Reference kernel.
    pub const fn seat_origin(self) -> SeatOrigin {
        match self {
            ExternalWitnessKind::Lean4Checker => SeatOrigin::ReferenceKernelOracle,
            ExternalWitnessKind::Lean4Lean
            | ExternalWitnessKind::Nanoda
            | ExternalWitnessKind::WasmJudge => SeatOrigin::IndependentImplementation,
        }
    }

    /// Whether this witness is a genuinely independent implementation rather
    /// than a Reference-kernel oracle re-run.
    pub const fn is_independent_implementation(self) -> bool {
        matches!(self.seat_origin(), SeatOrigin::IndependentImplementation)
    }

    /// Execution substrate on which this witness executes.
    pub const fn execution_substrate(self) -> ExecutionSubstrate {
        match self {
            ExternalWitnessKind::WasmJudge => ExecutionSubstrate::Wasm32Wasip1,
            ExternalWitnessKind::Lean4Checker
            | ExternalWitnessKind::Lean4Lean
            | ExternalWitnessKind::Nanoda => ExecutionSubstrate::Native,
        }
    }
}

/// Why an external witness was or was not selected for a declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalWitnessSampleReason {
    /// `Paranoid` policy mandates foreign witness review on every declaration.
    ParanoidMandatory,
    /// `Release` policy reviews the complete release closure.
    ReleaseClosure,
    /// `Standard` policy always reviews declarations carrying any [`RiskProfile`] bit.
    HighRiskFloor,
    /// `Standard` policy selected this declaration via deterministic content bucket.
    ContentBucket,
    /// `Standard` policy left this ordinary declaration outside the content bucket.
    OutsideContentBucket,
    /// `CompatBench` policy is observational-only and never invokes attested witnesses.
    CompatBenchNonAttestable,
}

/// Deterministic sampling decision for one foreign witness tool on one declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExternalWitnessSampleDecision {
    pub schema: &'static str,
    pub witness: ExternalWitnessKind,
    pub policy: VerificationPolicy,
    pub content: ContentDigest,
    pub risks: RiskProfile,
    pub bucket: u16,
    pub denominator: u16,
    pub selected: bool,
    pub attestable: bool,
    pub reason: ExternalWitnessSampleReason,
}

/// Deterministic, entropy-free foreign external-witness sampling policy (plan §8.3c).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExternalWitnessSamplePolicyV1 {
    standard_numerator: u16,
    standard_denominator: u16,
}

impl Default for ExternalWitnessSamplePolicyV1 {
    fn default() -> Self {
        Self {
            standard_numerator: 1,
            standard_denominator: DEFAULT_EXTERNAL_WITNESS_DENOMINATOR,
        }
    }
}

impl ExternalWitnessSamplePolicyV1 {
    /// Construct a custom deterministic sampling rate (`numerator / denominator`).
    /// Returns `None` if `denominator == 0` or `numerator > denominator`.
    pub const fn new(standard_numerator: u16, standard_denominator: u16) -> Option<Self> {
        if standard_denominator == 0 || standard_numerator > standard_denominator {
            return None;
        }
        Some(Self {
            standard_numerator,
            standard_denominator,
        })
    }

    pub const fn standard_numerator(self) -> u16 {
        self.standard_numerator
    }

    pub const fn standard_denominator(self) -> u16 {
        self.standard_denominator
    }

    /// Deterministically decide whether `witness` must check `content` under
    /// `policy` and `risks`. Zero runtime randomness: identical inputs always
    /// yield the exact same bucket and decision.
    pub fn decide(
        self,
        witness: ExternalWitnessKind,
        policy: VerificationPolicy,
        content: ContentDigest,
        risks: RiskProfile,
    ) -> ExternalWitnessSampleDecision {
        let mut hasher = DomainHasher::new(Domain::ShadowSampling);
        hasher.update(EXTERNAL_WITNESS_SAMPLE_SCHEMA.as_bytes());
        hasher.update(&[0]);
        hasher.update(witness.engine_id().as_bytes());
        hasher.update(&[0]);
        hasher.update(&content.bytes());
        let sample_digest = hasher.finalize();
        let word = u64::from_le_bytes([
            sample_digest.0[0],
            sample_digest.0[1],
            sample_digest.0[2],
            sample_digest.0[3],
            sample_digest.0[4],
            sample_digest.0[5],
            sample_digest.0[6],
            sample_digest.0[7],
        ]);
        let denominator = self.standard_denominator.max(1);
        let bucket = (word % u64::from(denominator)) as u16;
        let in_bucket = bucket < self.standard_numerator;

        let (selected, reason) = match policy {
            VerificationPolicy::CompatBench => {
                (false, ExternalWitnessSampleReason::CompatBenchNonAttestable)
            }
            VerificationPolicy::Paranoid => (true, ExternalWitnessSampleReason::ParanoidMandatory),
            VerificationPolicy::Release => (true, ExternalWitnessSampleReason::ReleaseClosure),
            VerificationPolicy::Standard if !risks.is_empty() => {
                (true, ExternalWitnessSampleReason::HighRiskFloor)
            }
            VerificationPolicy::Standard if in_bucket => {
                (true, ExternalWitnessSampleReason::ContentBucket)
            }
            VerificationPolicy::Standard => {
                (false, ExternalWitnessSampleReason::OutsideContentBucket)
            }
        };

        ExternalWitnessSampleDecision {
            schema: EXTERNAL_WITNESS_SAMPLE_SCHEMA,
            witness,
            policy,
            content,
            risks,
            bucket,
            denominator,
            selected,
            attestable: policy.is_attestable(),
            reason,
        }
    }
}

/// Structured report supplied by a foreign external witness (`lean4checker`,
/// `lean4lean`, or `fln-wasm-judge`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalWitnessReport {
    pub witness: ExternalWitnessKind,
    pub engine_version: u16,
    pub engine_build_root: ContentRoot,
    pub fuel: FuelProfileV1,
    pub outcome: SeatOutcomeV1,
    pub replay_trace_root: Option<ContentRoot>,
    pub attestation: Option<WitnessAttestationV1>,
}

impl ExternalWitnessReport {
    /// Convert this foreign witness report into canonical [`SeatEvidenceV1`]
    /// participating in consensus evaluation (can halt on disagreement, can
    /// never substitute for `KernelK1`).
    pub fn into_seat_evidence(self) -> SeatEvidenceV1 {
        SeatEvidenceV1 {
            seat: ReceiptSeatKindV1::ExternalWitness,
            engine_id: self.witness.engine_id().to_owned(),
            engine_version: self.engine_version,
            engine_build_root: self.engine_build_root,
            fuel: self.fuel,
            outcome: self.outcome,
            replay_trace_root: self.replay_trace_root,
            witness_attestation: self.attestation,
        }
    }
}

/// Provenance roots an external witness verdict must match before it may speak
/// for a candidate declaration or module closure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WitnessBinding {
    pub epoch: EpochId,
    pub environment_root: ContentRoot,
    pub declaration_root: ContentRoot,
    pub input_root: ContentRoot,
}

impl WitnessBinding {
    pub const fn from_provenance(provenance: &ReceiptProvenanceV1) -> Self {
        Self {
            epoch: provenance.epoch,
            environment_root: provenance.environment_root,
            declaration_root: provenance.declaration_root,
            input_root: provenance.input_root,
        }
    }
}

/// Refusal returned when an external witness report was produced for a
/// different epoch, base environment, declaration, or input artifact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StaleWitnessError {
    EpochMismatch {
        witness: ExternalWitnessKind,
        expected: EpochId,
        observed: EpochId,
    },
    EnvironmentRootMismatch {
        witness: ExternalWitnessKind,
        expected: ContentRoot,
        observed: ContentRoot,
    },
    DeclarationRootMismatch {
        witness: ExternalWitnessKind,
        expected: ContentRoot,
        observed: ContentRoot,
    },
    InputRootMismatch {
        witness: ExternalWitnessKind,
        expected: ContentRoot,
        observed: ContentRoot,
    },
}

impl fmt::Display for StaleWitnessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EpochMismatch {
                witness,
                expected,
                observed,
            } => write!(
                f,
                "stale witness {} epoch mismatch: expected {}, observed {}",
                witness.engine_id(),
                expected.get(),
                observed.get()
            ),
            Self::EnvironmentRootMismatch { witness, .. } => write!(
                f,
                "stale witness {} environment root mismatch",
                witness.engine_id()
            ),
            Self::DeclarationRootMismatch { witness, .. } => write!(
                f,
                "stale witness {} declaration root mismatch",
                witness.engine_id()
            ),
            Self::InputRootMismatch { witness, .. } => write!(
                f,
                "stale witness {} input root mismatch",
                witness.engine_id()
            ),
        }
    }
}

impl std::error::Error for StaleWitnessError {}

/// An [`ExternalWitnessReport`] explicitly bound to the provenance roots it
/// checked so stale witness results cannot be replayed onto a newer artifact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundExternalWitnessReport {
    pub binding: WitnessBinding,
    pub report: ExternalWitnessReport,
}

impl BoundExternalWitnessReport {
    /// Verify that this witness report checked the exact expected provenance.
    pub fn verify_binding(&self, expected: &WitnessBinding) -> Result<(), StaleWitnessError> {
        if self.binding.epoch != expected.epoch {
            return Err(StaleWitnessError::EpochMismatch {
                witness: self.report.witness,
                expected: expected.epoch,
                observed: self.binding.epoch,
            });
        }
        if self.binding.environment_root != expected.environment_root {
            return Err(StaleWitnessError::EnvironmentRootMismatch {
                witness: self.report.witness,
                expected: expected.environment_root,
                observed: self.binding.environment_root,
            });
        }
        if self.binding.declaration_root != expected.declaration_root {
            return Err(StaleWitnessError::DeclarationRootMismatch {
                witness: self.report.witness,
                expected: expected.declaration_root,
                observed: self.binding.declaration_root,
            });
        }
        if self.binding.input_root != expected.input_root {
            return Err(StaleWitnessError::InputRootMismatch {
                witness: self.report.witness,
                expected: expected.input_root,
                observed: self.binding.input_root,
            });
        }
        Ok(())
    }

    /// Convert into [`SeatEvidenceV1`] only if the witness binding matches
    /// `expected`; otherwise return [`StaleWitnessError`].
    pub fn into_checked_seat_evidence(
        self,
        expected: &WitnessBinding,
    ) -> Result<SeatEvidenceV1, StaleWitnessError> {
        self.verify_binding(expected)?;
        Ok(self.report.into_seat_evidence())
    }

    /// Fail-closed conversion into [`SeatEvidenceV1`]: if the witness binding is
    /// stale, replace its outcome with [`SeatOutcomeV1::NoAnswer`]
    /// (`IncompatibleVersion`) so consensus halts instead of silently approving.
    pub fn into_fail_closed_seat_evidence(self, expected: &WitnessBinding) -> SeatEvidenceV1 {
        let stale = self.verify_binding(expected).is_err();
        let mut evidence = self.report.into_seat_evidence();
        if stale {
            evidence.outcome = SeatOutcomeV1::NoAnswer {
                reason: SeatNoAnswerReasonV1::IncompatibleVersion,
            };
        }
        evidence
    }
}

/// Four-way operator disposition derived from [`ConsensusStatusV1`], keeping
/// rejection, budget exhaustion (`Inconclusive`), and missing/stale/empty-seat
/// failures (`Unavailable`) strictly separate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReceiptDisposition {
    Accepted,
    Rejected,
    Inconclusive,
    Unavailable,
}

/// Classify a [`ConsensusStatusV1`] into [`ReceiptDisposition`].
pub const fn classify_consensus_status(status: &ConsensusStatusV1) -> ReceiptDisposition {
    match status {
        ConsensusStatusV1::AgreedAccepted => ReceiptDisposition::Accepted,
        ConsensusStatusV1::AgreedRejected { .. }
        | ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(_)) => {
            ReceiptDisposition::Rejected
        }
        ConsensusStatusV1::Halted(
            ConsensusHaltReasonV1::ResourceExhausted { .. }
            | ConsensusHaltReasonV1::ExhaustionNotComparable { .. },
        ) => ReceiptDisposition::Inconclusive,
        ConsensusStatusV1::Halted(
            ConsensusHaltReasonV1::SeatNoAnswer { .. }
            | ConsensusHaltReasonV1::MissingRequiredSeat { .. }
            | ConsensusHaltReasonV1::NoAuthoritativeEngineSeat,
        ) => ReceiptDisposition::Unavailable,
    }
}

/// Whether `seat` comes from a genuinely independent implementation (as opposed
/// to K1, K2, or a `ReferenceKernelOracle` re-run such as `ext-lean4checker`).
pub fn seat_is_independent_implementation(seat: &SeatEvidenceV1) -> bool {
    match seat.seat {
        ReceiptSeatKindV1::IndependentChecker => true,
        ReceiptSeatKindV1::ExternalWitness => ExternalWitnessKind::from_engine_id(&seat.engine_id)
            .is_some_and(ExternalWitnessKind::is_independent_implementation),
        ReceiptSeatKindV1::KernelK1
        | ReceiptSeatKindV1::KernelK2
        | ReceiptSeatKindV1::SimpleCertificateVerifier => false,
    }
}

/// Whether `receipt` includes at least one participating accepted/rejected seat
/// from an independent implementation (`fln-checker`, `lean4lean`, `nanoda`, or
/// `fln-wasm-judge`). Re-running `lean4checker` alone returns `false`.
pub fn receipt_has_independent_implementation(receipt: &ConsensusReceiptV1) -> bool {
    receipt.seats.iter().any(|seat| {
        seat_is_independent_implementation(seat)
            && matches!(
                seat.outcome,
                SeatOutcomeV1::Accepted { .. } | SeatOutcomeV1::Rejected { .. }
            )
    })
}

/// Convert a batch of bound external witness reports into fail-closed
/// [`SeatEvidenceV1`] entries checked against `expected`.
pub fn collect_bound_external_witness_seats(
    expected: &WitnessBinding,
    witnesses: Vec<BoundExternalWitnessReport>,
) -> Vec<SeatEvidenceV1> {
    witnesses
        .into_iter()
        .map(|witness| witness.into_fail_closed_seat_evidence(expected))
        .collect()
}

/// Convert `fln-checker`'s [`VerificationPolicy`] to `fln-hash`'s canonical
/// [`ConsensusPolicyV1`].
pub const fn consensus_policy_from_verification(policy: VerificationPolicy) -> ConsensusPolicyV1 {
    match policy {
        VerificationPolicy::Standard => ConsensusPolicyV1::Standard,
        VerificationPolicy::Release => ConsensusPolicyV1::Release,
        VerificationPolicy::Paranoid => ConsensusPolicyV1::Paranoid,
        VerificationPolicy::CompatBench => ConsensusPolicyV1::CompatibilityBenchmark,
    }
}

/// Exhaustively map a Crucible K1 [`RejectClass`] onto canonical
/// [`ClaimedRejectionV1`].
pub const fn claimed_rejection_from_k1(class: RejectClass) -> ClaimedRejectionV1 {
    match class {
        RejectClass::AlreadyDeclared => ClaimedRejectionV1::DeclarationConflict,
        RejectClass::DuplicateLevelParams
        | RejectClass::UniverseArityMismatch
        | RejectClass::UndefinedLevelParam => ClaimedRejectionV1::UniverseViolation,
        RejectClass::SafetyViolation => ClaimedRejectionV1::UnsafeDeclaration,
        RejectClass::TypeMismatch | RejectClass::DefinitionTypeMismatch | RejectClass::NotDefEq => {
            ClaimedRejectionV1::DefinitionalMismatch
        }
        RejectClass::LooseBVar
        | RejectClass::MVarInKernel
        | RejectClass::UnknownFVar
        | RejectClass::UnknownConstant
        | RejectClass::FunctionExpected
        | RejectClass::SortExpected
        | RejectClass::InvalidProjection
        | RejectClass::TheoremNotProp
        | RejectClass::BlockMismatch => ClaimedRejectionV1::IllTyped,
    }
}

/// Exhaustively map an independent-checker [`InferenceRefusal`] onto canonical
/// [`ClaimedRejectionV1`], aligned with [`claimed_rejection_from_k1`].
pub const fn claimed_rejection_from_inference(refusal: &InferenceRefusal) -> ClaimedRejectionV1 {
    match refusal {
        InferenceRefusal::ConstantUniverseArity { .. }
        | InferenceRefusal::UndeclaredUniverseParameter { .. }
        | InferenceRefusal::UniverseMetavariable { .. } => ClaimedRejectionV1::UniverseViolation,
        InferenceRefusal::UnsafeConstant { .. } | InferenceRefusal::PartialConstant { .. } => {
            ClaimedRejectionV1::UnsafeDeclaration
        }
        InferenceRefusal::ApplicationTypeMismatch { .. }
        | InferenceRefusal::LetValueTypeMismatch { .. } => ClaimedRejectionV1::DefinitionalMismatch,
        InferenceRefusal::ExpressionMetavariable
        | InferenceRefusal::UnknownFreeVariable { .. }
        | InferenceRefusal::UnknownConstant { .. }
        | InferenceRefusal::FunctionExpected { .. }
        | InferenceRefusal::ReductionRefusal { .. }
        | InferenceRefusal::ConversionRefusal { .. }
        | InferenceRefusal::SortExpected { .. }
        | InferenceRefusal::SortReductionRefusal { .. }
        | InferenceRefusal::ProjectionRuleMissing { .. }
        | InferenceRefusal::ProjectionStructureMismatch { .. }
        | InferenceRefusal::ProjectionConstructorKind { .. }
        | InferenceRefusal::ProjectionFromProp { .. }
        | InferenceRefusal::ProjectionStructureKind { .. }
        | InferenceRefusal::ProjectionArityExceeded { .. }
        | InferenceRefusal::LetValueConversionRefusal { .. } => ClaimedRejectionV1::IllTyped,
    }
}

/// Exhaustively map an independent-checker [`AdmissionRejection`] onto canonical
/// [`ClaimedRejectionV1`], aligned with [`claimed_rejection_from_k1`].
pub const fn claimed_rejection_from_checker(rejection: &AdmissionRejection) -> ClaimedRejectionV1 {
    match rejection {
        AdmissionRejection::NameAlreadyDeclared { .. } => ClaimedRejectionV1::DeclarationConflict,
        AdmissionRejection::DuplicateLevelParameter { .. } => ClaimedRejectionV1::UniverseViolation,
        AdmissionRejection::BodyTypeMismatch { .. } => ClaimedRejectionV1::DefinitionalMismatch,
        AdmissionRejection::DeclaredTypeRefused { refusal, .. }
        | AdmissionRejection::BodyTypeRefused { refusal, .. } => {
            claimed_rejection_from_inference(refusal)
        }
        AdmissionRejection::DeclaredTypeIsNotASort { .. }
        | AdmissionRejection::DeclaredTypeReductionRefused { .. }
        | AdmissionRejection::BodyConversionRefused { .. }
        | AdmissionRejection::DeclarationCarriesNoBody { .. }
        | AdmissionRejection::TheoremTypeIsNotAProposition { .. } => ClaimedRejectionV1::IllTyped,
    }
}

/// Derive a deterministic `ContentRoot` binding a logical root digest.
pub const fn content_root_from_logical(root: LogicalRoot) -> ContentRoot {
    ContentRoot::new(root.0.0)
}

/// Derive a deterministic `ContentRoot` from a `Digest`.
pub const fn content_root_from_digest(digest: Digest) -> ContentRoot {
    ContentRoot::new(digest.0)
}

/// Derive an engine build-identity root anchored to `fln-admission`'s build-time
/// dependency-closure digest ([`AUTHORITY`]).
pub fn engine_build_root_from_authority(engine_id: &str) -> ContentRoot {
    let mut hasher = DomainHasher::new(Domain::OperationalMeta);
    hasher.update(b"fln.engine-build-root/1\0");
    hasher.update(engine_id.as_bytes());
    hasher.update(&[0]);
    hasher.update(AUTHORITY.as_bytes());
    ContentRoot::new(hasher.finalize().0)
}

/// Shared build and provenance coordinates for emitting consensus receipts from
/// live `fln-admission` council runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptBuildContext {
    pub epoch: EpochId,
    pub mode: Mode,
    pub reproducibility: ReproducibilityProfile,
    pub build_profile: BuildProfileId,
    pub k1_build_root: ContentRoot,
    pub checker_build_root: ContentRoot,
    pub k1_fuel: FuelProfileV1,
    pub checker_fuel: FuelProfileV1,
    pub operational: Option<OperationalEnvelopeV1>,
}

impl ReceiptBuildContext {
    /// Construct a default build context bound to this binary's compiled
    /// [`AUTHORITY`] closure digest.
    pub fn from_admission_authority(
        epoch: EpochId,
        mode: Mode,
        reproducibility: ReproducibilityProfile,
        build_profile: BuildProfileId,
    ) -> Self {
        let default_fuel = FuelProfileV1 {
            profile_id: build_profile.get(),
            heartbeats: 200_000,
            recursion_depth: 1_024,
            reduction_steps: 2_000_000,
            expanded_weight: 65_536,
            allocation_bytes: 256 * 1024 * 1024,
        };
        Self {
            epoch,
            mode,
            reproducibility,
            build_profile,
            k1_build_root: engine_build_root_from_authority(ENGINE_ID_KERNEL_K1),
            checker_build_root: engine_build_root_from_authority(ENGINE_ID_INDEPENDENT_CHECKER),
            k1_fuel: default_fuel,
            checker_fuel: default_fuel,
            operational: None,
        }
    }
}

/// Convert a live Crucible K1 `Outcome<KernelVerdict>` into canonical
/// [`SeatEvidenceV1`] while strictly honoring `FL-INV-07`.
pub fn k1_seat_from_verdict(
    outcome: &Outcome<KernelVerdict>,
    engine_build_root: ContentRoot,
    fuel: FuelProfileV1,
    proof_digest: Option<Digest>,
) -> SeatEvidenceV1 {
    let seat_outcome = match outcome {
        Outcome::Complete(KernelVerdict::Accepted { .. }) => SeatOutcomeV1::Accepted {
            proof_digest,
            certificate_digest: None,
        },
        Outcome::Complete(KernelVerdict::Rejected { class, .. }) => SeatOutcomeV1::Rejected {
            reason: claimed_rejection_from_k1(*class),
        },
        Outcome::Inconclusive(inc) => match &inc.cause {
            InconclusiveCause::Cancelled { .. } => SeatOutcomeV1::NoAnswer {
                reason: SeatNoAnswerReasonV1::Cancelled,
            },
            InconclusiveCause::ResourceExhausted { usage } => SeatOutcomeV1::Exhausted {
                kind: SeatResourceKindV1::from(&usage.reason),
                limit: usage.allowed,
                observed: usage.observed,
                bound_comparable: true,
            },
            InconclusiveCause::DependencyUnavailable { .. }
            | InconclusiveCause::AuthorityIncomplete { .. } => SeatOutcomeV1::NoAnswer {
                reason: SeatNoAnswerReasonV1::Absent,
            },
            InconclusiveCause::Unsupported { .. } => SeatOutcomeV1::NoAnswer {
                reason: SeatNoAnswerReasonV1::NotRun,
            },
        },
        Outcome::InternalFault(_) => SeatOutcomeV1::NoAnswer {
            reason: SeatNoAnswerReasonV1::InternalFault,
        },
    };
    SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::KernelK1,
        engine_id: ENGINE_ID_KERNEL_K1.to_owned(),
        engine_version: 1,
        engine_build_root,
        fuel,
        outcome: seat_outcome,
        replay_trace_root: None,
        witness_attestation: None,
    }
}

/// Convert a live independent-checker verdict (`Option<&CheckerVerdict>`, where
/// `None` denotes skipped outside a sampled content bucket) into canonical
/// [`SeatEvidenceV1`] while strictly honoring `FL-INV-07`.
pub fn checker_seat_from_verdict(
    verdict: Option<&CheckerVerdict>,
    engine_build_root: ContentRoot,
    fuel: FuelProfileV1,
    proof_digest: Option<Digest>,
) -> SeatEvidenceV1 {
    let seat_outcome = match verdict {
        None => SeatOutcomeV1::NoAnswer {
            reason: SeatNoAnswerReasonV1::NotRun,
        },
        Some(CheckerVerdict::Admitted(_)) => SeatOutcomeV1::Accepted {
            proof_digest,
            certificate_digest: None,
        },
        Some(CheckerVerdict::Rejected(rejection)) => SeatOutcomeV1::Rejected {
            reason: claimed_rejection_from_checker(rejection),
        },
        Some(CheckerVerdict::Deferred(_)) => SeatOutcomeV1::NoAnswer {
            reason: SeatNoAnswerReasonV1::NotRun,
        },
        Some(CheckerVerdict::Inconclusive(stop)) => seat_outcome_from_admission_stop(stop, fuel),
        Some(CheckerVerdict::InternalFault(_)) => SeatOutcomeV1::NoAnswer {
            reason: SeatNoAnswerReasonV1::InternalFault,
        },
    };
    SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::IndependentChecker,
        engine_id: ENGINE_ID_INDEPENDENT_CHECKER.to_owned(),
        engine_version: 1,
        engine_build_root,
        fuel,
        outcome: seat_outcome,
        replay_trace_root: None,
        witness_attestation: None,
    }
}

fn seat_outcome_from_admission_stop(stop: &AdmissionStop, fuel: FuelProfileV1) -> SeatOutcomeV1 {
    match stop {
        AdmissionStop::Cancelled { .. } => SeatOutcomeV1::NoAnswer {
            reason: SeatNoAnswerReasonV1::Cancelled,
        },
        AdmissionStop::DeclaredTypeInference { stop, .. }
        | AdmissionStop::BodyTypeInference { stop, .. } => {
            seat_outcome_from_inference_stop(stop, fuel)
        }
        AdmissionStop::DeclaredTypeSortWhnf { stop, .. } => seat_outcome_from_whnf_stop(stop, fuel),
        AdmissionStop::BodyConversion { stop, .. } => seat_outcome_from_defeq_stop(stop, fuel),
    }
}

fn seat_outcome_from_inference_stop(stop: &InferenceStop, fuel: FuelProfileV1) -> SeatOutcomeV1 {
    match stop {
        InferenceStop::Cancelled { .. } => SeatOutcomeV1::NoAnswer {
            reason: SeatNoAnswerReasonV1::Cancelled,
        },
        InferenceStop::Resource {
            allowed, observed, ..
        } => SeatOutcomeV1::Exhausted {
            kind: SeatResourceKindV1::ExecutionSteps,
            limit: *allowed,
            observed: *observed,
            bound_comparable: true,
        },
        InferenceStop::Whnf { stop, .. } | InferenceStop::SortWhnf { stop, .. } => {
            seat_outcome_from_whnf_stop(stop, fuel)
        }
        InferenceStop::DefEq { stop, .. } | InferenceStop::LetValueDefEq { stop, .. } => {
            seat_outcome_from_defeq_stop(stop, fuel)
        }
        InferenceStop::Inspection { .. } | InferenceStop::Materialization { .. } => {
            SeatOutcomeV1::Exhausted {
                kind: SeatResourceKindV1::StructuralBudget,
                limit: fuel.expanded_weight,
                observed: fuel.expanded_weight.saturating_add(1),
                bound_comparable: true,
            }
        }
    }
}

fn seat_outcome_from_whnf_stop(stop: &WhnfStop, fuel: FuelProfileV1) -> SeatOutcomeV1 {
    match stop {
        WhnfStop::Cancelled { .. } => SeatOutcomeV1::NoAnswer {
            reason: SeatNoAnswerReasonV1::Cancelled,
        },
        WhnfStop::MissingTheoremBody { .. } => SeatOutcomeV1::NoAnswer {
            reason: SeatNoAnswerReasonV1::Absent,
        },
        WhnfStop::Resource {
            allowed, observed, ..
        } => SeatOutcomeV1::Exhausted {
            kind: SeatResourceKindV1::ExecutionSteps,
            limit: *allowed,
            observed: *observed,
            bound_comparable: true,
        },
        WhnfStop::NatReduction { .. }
        | WhnfStop::Materialization { .. }
        | WhnfStop::DefinitionInstantiation { .. }
        | WhnfStop::StringExpansion { .. } => SeatOutcomeV1::Exhausted {
            kind: SeatResourceKindV1::StructuralBudget,
            limit: fuel.expanded_weight,
            observed: fuel.expanded_weight.saturating_add(1),
            bound_comparable: true,
        },
    }
}

fn seat_outcome_from_defeq_stop(stop: &DefEqStop, fuel: FuelProfileV1) -> SeatOutcomeV1 {
    match stop {
        DefEqStop::Cancelled { .. } => SeatOutcomeV1::NoAnswer {
            reason: SeatNoAnswerReasonV1::Cancelled,
        },
        DefEqStop::Resource {
            allowed, observed, ..
        } => SeatOutcomeV1::Exhausted {
            kind: SeatResourceKindV1::ExecutionSteps,
            limit: *allowed,
            observed: *observed,
            bound_comparable: true,
        },
        DefEqStop::Whnf { stop, .. } => seat_outcome_from_whnf_stop(stop, fuel),
        DefEqStop::Quick(_)
        | DefEqStop::NatReduction { .. }
        | DefEqStop::StringExpansion { .. } => SeatOutcomeV1::Exhausted {
            kind: SeatResourceKindV1::ExecutionSteps,
            limit: fuel.reduction_steps,
            observed: fuel.reduction_steps.saturating_add(1),
            bound_comparable: true,
        },
    }
}

/// Build a canonical [`ConsensusReceiptV1`] directly from live K1 and
/// independent-checker declaration verdicts plus any extra seats (K2, simple
/// verifier, or foreign external witnesses).
#[allow(clippy::too_many_arguments)]
pub fn build_declaration_consensus_receipt(
    policy: VerificationPolicy,
    context: &ReceiptBuildContext,
    environment_root: ContentRoot,
    input_root: ContentRoot,
    declaration_root: ContentRoot,
    policy_root: ContentRoot,
    k1_outcome: &Outcome<KernelVerdict>,
    checker_verdict: Option<&CheckerVerdict>,
    mut extra_seats: Vec<SeatEvidenceV1>,
) -> Result<ConsensusReceiptV1, ReceiptRefusalV1> {
    let consensus_policy = consensus_policy_from_verification(policy);
    let mut seats = Vec::with_capacity(2 + extra_seats.len());
    seats.push(k1_seat_from_verdict(
        k1_outcome,
        context.k1_build_root,
        context.k1_fuel,
        None,
    ));
    if consensus_policy != ConsensusPolicyV1::CompatibilityBenchmark || checker_verdict.is_some() {
        seats.push(checker_seat_from_verdict(
            checker_verdict,
            context.checker_build_root,
            context.checker_fuel,
            None,
        ));
    }
    seats.append(&mut extra_seats);

    let provenance = ReceiptProvenanceV1 {
        epoch: context.epoch,
        mode: context.mode,
        reproducibility: context.reproducibility,
        build_profile: context.build_profile,
        environment_root,
        dependency_roots: Vec::new(),
        input_root,
        declaration_root,
        policy_root,
        certificate_digest: None,
        cartridge_manifest_root: None,
    };
    ConsensusReceiptV1::build(
        provenance,
        consensus_policy,
        seats,
        context.operational.clone(),
    )
}

/// Build a canonical [`ConsensusReceiptV1`] from a completed
/// [`DeclarationAdmission`] transition emitted by `Admitted::admit_declaration`.
pub fn build_admitted_declaration_receipt<E>(
    admission: &DeclarationAdmission<E>,
    policy: VerificationPolicy,
    context: &ReceiptBuildContext,
    input_root: ContentRoot,
    mut extra_seats: Vec<SeatEvidenceV1>,
) -> Result<ConsensusReceiptV1, ReceiptRefusalV1> {
    let consensus_policy = consensus_policy_from_verification(policy);
    let policy_root = ContentRoot::new(
        hash(
            Domain::ShadowSampling,
            format!("{}:{}", admission.checker.schema, policy.as_str()).as_bytes(),
        )
        .0,
    );
    let mut seats = Vec::with_capacity(2 + extra_seats.len());
    seats.push(SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::KernelK1,
        engine_id: ENGINE_ID_KERNEL_K1.to_owned(),
        engine_version: 1,
        engine_build_root: context.k1_build_root,
        fuel: context.k1_fuel,
        outcome: SeatOutcomeV1::Accepted {
            proof_digest: None,
            certificate_digest: None,
        },
        replay_trace_root: None,
        witness_attestation: None,
    });
    seats.push(SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::IndependentChecker,
        engine_id: ENGINE_ID_INDEPENDENT_CHECKER.to_owned(),
        engine_version: 1,
        engine_build_root: context.checker_build_root,
        fuel: context.checker_fuel,
        outcome: SeatOutcomeV1::Accepted {
            proof_digest: None,
            certificate_digest: None,
        },
        replay_trace_root: None,
        witness_attestation: None,
    });
    seats.append(&mut extra_seats);

    let provenance = ReceiptProvenanceV1 {
        epoch: context.epoch,
        mode: context.mode,
        reproducibility: context.reproducibility,
        build_profile: context.build_profile,
        environment_root: content_root_from_logical(admission.base_logical_root.get()),
        dependency_roots: Vec::new(),
        input_root,
        declaration_root: content_root_from_logical(admission.result_logical_root.get()),
        policy_root,
        certificate_digest: None,
        cartridge_manifest_root: None,
    };
    ConsensusReceiptV1::build(
        provenance,
        consensus_policy,
        seats,
        context.operational.clone(),
    )
}

/// Build a canonical [`ConsensusReceiptV1`] from a completed standalone
/// [`CheckedOlean`] verification run.
pub fn build_checked_olean_receipt<E>(
    checked: &CheckedOlean<E>,
    policy: VerificationPolicy,
    context: &ReceiptBuildContext,
    input_root: ContentRoot,
    extra_seats: Vec<SeatEvidenceV1>,
) -> Result<ConsensusReceiptV1, ReceiptRefusalV1> {
    let summary = checked.policy_summary(policy);
    let checker_full_coverage =
        summary.checker_skipped == 0 && summary.checker_selected == summary.k1_checked;
    build_olean_summary_receipt(
        policy,
        context,
        checked.base_logical_root,
        checked.result_logical_root,
        Vec::new(),
        input_root,
        summary.selection_digest,
        checker_full_coverage,
        extra_seats,
    )
}

/// Build a canonical [`ConsensusReceiptV1`] from one checked module inside a
/// closed `.olean` import set.
pub fn build_checked_olean_module_receipt(
    module: &CheckedOleanModule,
    policy: VerificationPolicy,
    context: &ReceiptBuildContext,
    input_root: ContentRoot,
    extra_seats: Vec<SeatEvidenceV1>,
) -> Result<ConsensusReceiptV1, ReceiptRefusalV1> {
    let summary = module.policy_summary(policy);
    let checker_full_coverage =
        summary.checker_skipped == 0 && summary.checker_selected == summary.k1_checked;
    build_olean_summary_receipt(
        policy,
        context,
        module.base_logical_root,
        module.result_logical_root,
        Vec::new(),
        input_root,
        summary.selection_digest,
        checker_full_coverage,
        extra_seats,
    )
}

/// Build a canonical [`ConsensusReceiptV1`] covering an entire closed
/// [`CheckedOleanSet`], binding sorted module result roots as `dependency_roots`.
pub fn build_checked_olean_set_receipt<E>(
    set: &CheckedOleanSet<E>,
    policy: VerificationPolicy,
    context: &ReceiptBuildContext,
    input_root: ContentRoot,
    extra_seats: Vec<SeatEvidenceV1>,
) -> Result<ConsensusReceiptV1, ReceiptRefusalV1> {
    let summary = set.policy_summary(policy);
    let checker_full_coverage =
        summary.checker_skipped == 0 && summary.checker_selected == summary.k1_checked;
    let mut dep_roots: Vec<ContentRoot> = set
        .modules
        .iter()
        .map(|m| content_root_from_logical(m.result_logical_root))
        .collect();
    dep_roots.sort_by_key(|r| r.bytes());
    dep_roots.dedup();
    build_olean_summary_receipt(
        policy,
        context,
        set.base_logical_root,
        set.result_logical_root,
        dep_roots,
        input_root,
        summary.selection_digest,
        checker_full_coverage,
        extra_seats,
    )
}

#[allow(clippy::too_many_arguments)]
fn build_olean_summary_receipt(
    policy: VerificationPolicy,
    context: &ReceiptBuildContext,
    base_logical_root: LogicalRoot,
    result_logical_root: LogicalRoot,
    dependency_roots: Vec<ContentRoot>,
    input_root: ContentRoot,
    selection_digest: Digest,
    checker_participated: bool,
    mut extra_seats: Vec<SeatEvidenceV1>,
) -> Result<ConsensusReceiptV1, ReceiptRefusalV1> {
    let consensus_policy = consensus_policy_from_verification(policy);
    let mut seats = Vec::with_capacity(2 + extra_seats.len());
    seats.push(SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::KernelK1,
        engine_id: ENGINE_ID_KERNEL_K1.to_owned(),
        engine_version: 1,
        engine_build_root: context.k1_build_root,
        fuel: context.k1_fuel,
        outcome: SeatOutcomeV1::Accepted {
            proof_digest: None,
            certificate_digest: None,
        },
        replay_trace_root: None,
        witness_attestation: None,
    });
    if consensus_policy != ConsensusPolicyV1::CompatibilityBenchmark || checker_participated {
        seats.push(SeatEvidenceV1 {
            seat: ReceiptSeatKindV1::IndependentChecker,
            engine_id: ENGINE_ID_INDEPENDENT_CHECKER.to_owned(),
            engine_version: 1,
            engine_build_root: context.checker_build_root,
            fuel: context.checker_fuel,
            outcome: if checker_participated {
                SeatOutcomeV1::Accepted {
                    proof_digest: None,
                    certificate_digest: None,
                }
            } else {
                SeatOutcomeV1::NoAnswer {
                    reason: SeatNoAnswerReasonV1::NotRun,
                }
            },
            replay_trace_root: None,
            witness_attestation: None,
        });
    }
    seats.append(&mut extra_seats);

    let provenance = ReceiptProvenanceV1 {
        epoch: context.epoch,
        mode: context.mode,
        reproducibility: context.reproducibility,
        build_profile: context.build_profile,
        environment_root: content_root_from_logical(base_logical_root),
        dependency_roots,
        input_root,
        declaration_root: content_root_from_logical(result_logical_root),
        policy_root: content_root_from_digest(selection_digest),
        certificate_digest: None,
        cartridge_manifest_root: None,
    };
    ConsensusReceiptV1::build(
        provenance,
        consensus_policy,
        seats,
        context.operational.clone(),
    )
}

/// Separate publication directories enforcing that halted receipts never mix
/// into the agreed publication lane.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmissionPublicationLanes {
    pub agreed_dir: PathBuf,
    pub quarantine_dir: PathBuf,
}

impl AdmissionPublicationLanes {
    pub fn new(agreed_dir: impl Into<PathBuf>, quarantine_dir: impl Into<PathBuf>) -> Self {
        Self {
            agreed_dir: agreed_dir.into(),
            quarantine_dir: quarantine_dir.into(),
        }
    }
}

/// Lane into which a receipt was published.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PublicationLane {
    Agreed,
    QuarantinedHalt,
}

/// Result of atomically publishing a consensus receipt and optionally recording
/// an attestable `AgreedAccepted` receipt in a durable transparency log.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublishedAdmissionReceipt {
    pub lane: PublicationLane,
    pub published: PublishedReceiptV1,
    pub transparency_entry: Option<TransparencyEntryV1>,
}

/// Typed failure from [`publish_and_log_receipt`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdmissionPublicationError {
    ReceiptPublish(ReceiptPublishError),
    TransparencyLog(LogStoreError),
    /// Caller attempted to record a `CompatBench` receipt into an attestable
    /// transparency log.
    NonAttestablePolicyForLog,
    /// `agreed_dir` and `quarantine_dir` resolved to the exact same path.
    OverlappingLanes {
        path: PathBuf,
    },
}

impl fmt::Display for AdmissionPublicationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AdmissionPublicationError::ReceiptPublish(err) => {
                write!(f, "receipt publication failed: {err:?}")
            }
            AdmissionPublicationError::TransparencyLog(err) => {
                write!(f, "transparency log append failed: {err:?}")
            }
            AdmissionPublicationError::NonAttestablePolicyForLog => {
                write!(
                    f,
                    "compat-bench receipts are observational-only and cannot enter the attestable transparency log"
                )
            }
            AdmissionPublicationError::OverlappingLanes { path } => {
                write!(
                    f,
                    "agreed and quarantine publication lanes must be distinct directories: {}",
                    path.display()
                )
            }
        }
    }
}

impl std::error::Error for AdmissionPublicationError {}

/// Failure-atomically publish `receipt` into its lane (`agreed_dir` for agreed
/// verdicts, `quarantine_dir` for halted verdicts), and — **strictly only** when
/// `receipt.consensus_status == ConsensusStatusV1::AgreedAccepted` and the
/// policy is attestable — append `receipt.semantic_root()` to `log_store`.
///
/// Halted receipts (including spec-divergence disagreements) and rejected
/// receipts are NEVER appended to `log_store`. Passing a `log_store` for a
/// `CompatibilityBenchmark` receipt refuses with
/// [`AdmissionPublicationError::NonAttestablePolicyForLog`] before writing.
pub fn publish_and_log_receipt(
    lanes: &AdmissionPublicationLanes,
    file_name: &str,
    receipt: &ConsensusReceiptV1,
    log_store: Option<&mut TransparencyLogStoreV1>,
    cancel: &mut dyn FnMut() -> bool,
) -> Outcome<Result<PublishedAdmissionReceipt, AdmissionPublicationError>> {
    if cancel() {
        return Outcome::Inconclusive(fln_core::outcome::Inconclusive::cancelled(
            "admission receipt publish cancelled before start",
        ));
    }
    if lanes_overlap(&lanes.agreed_dir, &lanes.quarantine_dir) {
        return Outcome::Complete(Err(AdmissionPublicationError::OverlappingLanes {
            path: lanes.agreed_dir.clone(),
        }));
    }
    if let Err(err) = receipt.validate() {
        return Outcome::Complete(Err(AdmissionPublicationError::ReceiptPublish(
            ReceiptPublishError::InvalidReceipt(err),
        )));
    }
    if log_store.is_some() && receipt.consensus_policy == ConsensusPolicyV1::CompatibilityBenchmark
    {
        return Outcome::Complete(Err(AdmissionPublicationError::NonAttestablePolicyForLog));
    }
    if receipt.consensus_status == ConsensusStatusV1::AgreedAccepted
        && let Some(store) = log_store.as_deref()
        && store.log().tree_size() >= store.log().limits().max_total_entries
    {
        return Outcome::Inconclusive(fln_core::outcome::Inconclusive::resource(
            fln_core::outcome::ResourceUsage {
                reason: fln_core::diag::ResourceReason::StructuralBudget {
                    unit: fln_core::diag::StructuralUnit::ProducedNodes,
                },
                allowed: store.log().limits().max_total_entries,
                observed: store.log().tree_size().saturating_add(1),
            },
        ));
    }

    if receipt.consensus_status.is_halted() {
        let published = match ReceiptPublisherV1::publish_quarantined_halt(
            &lanes.quarantine_dir,
            file_name,
            receipt,
            cancel,
        ) {
            Outcome::Complete(Ok(p)) => p,
            Outcome::Complete(Err(err)) => {
                return Outcome::Complete(Err(AdmissionPublicationError::ReceiptPublish(err)));
            }
            Outcome::Inconclusive(inc) => return Outcome::Inconclusive(inc),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        };
        return Outcome::Complete(Ok(PublishedAdmissionReceipt {
            lane: PublicationLane::QuarantinedHalt,
            published,
            transparency_entry: None,
        }));
    }

    let published =
        match ReceiptPublisherV1::publish_agreed(&lanes.agreed_dir, file_name, receipt, cancel) {
            Outcome::Complete(Ok(p)) => p,
            Outcome::Complete(Err(err)) => {
                return Outcome::Complete(Err(AdmissionPublicationError::ReceiptPublish(err)));
            }
            Outcome::Inconclusive(inc) => return Outcome::Inconclusive(inc),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        };

    let transparency_entry = if receipt.consensus_status == ConsensusStatusV1::AgreedAccepted
        && let Some(store) = log_store
    {
        match store.append_durable(
            published.semantic_root,
            receipt.provenance.epoch,
            receipt.provenance.mode,
            receipt.provenance.declaration_root,
            cancel,
        ) {
            Outcome::Complete(Ok(entry)) => Some(entry),
            Outcome::Complete(Err(err)) => {
                return Outcome::Complete(Err(AdmissionPublicationError::TransparencyLog(err)));
            }
            Outcome::Inconclusive(inc) => return Outcome::Inconclusive(inc),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        }
    } else {
        None
    };

    Outcome::Complete(Ok(PublishedAdmissionReceipt {
        lane: PublicationLane::Agreed,
        published,
        transparency_entry,
    }))
}

fn normalize_lexically(path: &Path) -> PathBuf {
    use std::path::Component;
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp.as_os_str());
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn lanes_overlap(left: &Path, right: &Path) -> bool {
    if normalize_lexically(left) == normalize_lexically(right) {
        return true;
    }
    match (std::fs::canonicalize(left), std::fs::canonicalize(right)) {
        (Ok(a), Ok(b)) => a == b,
        _ => false,
    }
}
