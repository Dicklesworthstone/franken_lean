//! Versioned multi-seat consensus receipts and provenance binding (plan §8.6;
//! bead `franken_lean-d2h5`).
//!
//! # Constitutional invariants
//!
//! 1. **Observational evidence only — never declaration authority.** A
//!    [`ConsensusReceiptV1`] records what K1, K2, `fln-checker`, the simple
//!    certificate verifier, and optional external witnesses observed. It has no
//!    conversion into a kernel `CheckedDecl`, carries no admission seal, and
//!    never grants declaration authority — regardless of signature count or
//!    seat count.
//! 2. **Disagreement halts and is never outvoted (Bet B3).** [`evaluate_consensus`]
//!    never tallies votes, quorums, or majorities. Any conflict between two
//!    definite seat verdicts halts immediately, even if every other seat agrees.
//!    Disagreement strictly dominates exhaustion, non-answers, and missing seats
//!    so a soundness conflict can never be masked by resource noise.
//! 3. **Inconclusive is not agreement (FL-INV-07).** A seat that exhausts fuel
//!    (comparable or incomparable) or returns `NoAnswer` halts consensus.
//! 4. **Semantic and operational planes stay separate (plan §7.1).**
//!    [`ConsensusReceiptV1::semantic_root`] hashes provenance, policy, seats,
//!    and consensus resolution under [`Domain::Receipt`]. Operational metadata
//!    (worker identity, timings, thread count) is hashed separately under
//!    [`Domain::OperationalMeta`] and can never move `semantic_root`.
//! 5. **Schedule independence (FL-INV-01).** Seats are canonically ordered by
//!    `(seat, engine_id)`, so gathering seat verdicts across `{1, 8, 32}`
//!    threads yields byte-identical receipts and identical roots.

use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use fln_core::diag::ResourceReason;
use fln_core::mode::{BuildProfileId, ContentRoot, EpochId, Mode, ReproducibilityProfile};
use fln_core::outcome::{Inconclusive, Outcome};

use crate::canon::{CanonError, CanonReader, CanonWriter, DecodeBudget, SCHEMA_CONSENSUS_RECEIPT};
use crate::certificate::{ClaimedRejectionV1, ConsensusPolicyV1, FuelProfileV1};
use crate::domain::{Digest, Domain, DomainHasher, hash};

/// Maximum number of seat evidence records permitted in one v1 receipt.
pub const MAX_RECEIPT_SEATS: usize = 64;
/// Maximum number of dependency roots permitted in one v1 receipt.
pub const MAX_RECEIPT_DEPENDENCY_ROOTS: usize = 4096;
/// Maximum byte length of an engine identifier, witness identifier, or worker id.
pub const MAX_IDENTIFIER_BYTES: usize = 128;

static STAGING_SEQ: AtomicU64 = AtomicU64::new(0);

/// Explicit non-authority marker carried by every receipt.
///
/// Receipts attest observed verdicts and provenance; they can never construct
/// or substitute for a kernel admission capability.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReceiptAuthorityV1 {
    ObservationalOnly,
}

impl ReceiptAuthorityV1 {
    /// Always `false`: receipts never grant declaration admission authority.
    pub const fn grants_declaration_authority(self) -> bool {
        let ReceiptAuthorityV1::ObservationalOnly = self;
        false
    }
}

/// Engine or witness seat participating in a consensus receipt.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReceiptSeatKindV1 {
    /// Crucible K1: certified small-step evaluator under the 12 KLOC covenant.
    KernelK1,
    /// Crucible K2: NbE accelerator, untrusted without K1 agreement.
    KernelK2,
    /// `fln-checker`: structurally independent checker seat.
    IndependentChecker,
    /// `fln-hash::certificate`: bounded simple verifier (accelerator only).
    SimpleCertificateVerifier,
    /// External / foreign checker witness (observational only).
    ExternalWitness,
}

impl ReceiptSeatKindV1 {
    pub const ALL: [ReceiptSeatKindV1; 5] = [
        ReceiptSeatKindV1::KernelK1,
        ReceiptSeatKindV1::KernelK2,
        ReceiptSeatKindV1::IndependentChecker,
        ReceiptSeatKindV1::SimpleCertificateVerifier,
        ReceiptSeatKindV1::ExternalWitness,
    ];

    pub const fn wire_tag(self) -> u8 {
        match self {
            ReceiptSeatKindV1::KernelK1 => 0,
            ReceiptSeatKindV1::KernelK2 => 1,
            ReceiptSeatKindV1::IndependentChecker => 2,
            ReceiptSeatKindV1::SimpleCertificateVerifier => 3,
            ReceiptSeatKindV1::ExternalWitness => 4,
        }
    }

    pub const fn from_wire_tag(tag: u8) -> Option<ReceiptSeatKindV1> {
        match tag {
            0 => Some(ReceiptSeatKindV1::KernelK1),
            1 => Some(ReceiptSeatKindV1::KernelK2),
            2 => Some(ReceiptSeatKindV1::IndependentChecker),
            3 => Some(ReceiptSeatKindV1::SimpleCertificateVerifier),
            4 => Some(ReceiptSeatKindV1::ExternalWitness),
            _ => None,
        }
    }

    /// Whether this seat is an accelerator or witness that can halt consensus
    /// but can never substitute for the core kernel seat.
    pub const fn is_non_authoritative_witness(self) -> bool {
        matches!(
            self,
            ReceiptSeatKindV1::SimpleCertificateVerifier | ReceiptSeatKindV1::ExternalWitness
        )
    }
}

/// Required seat coverage dictated by a [`ConsensusPolicyV1`].
pub const fn required_seats_for_policy(policy: ConsensusPolicyV1) -> &'static [ReceiptSeatKindV1] {
    match policy {
        ConsensusPolicyV1::Standard => &[
            ReceiptSeatKindV1::KernelK1,
            ReceiptSeatKindV1::IndependentChecker,
        ],
        ConsensusPolicyV1::Release => &[
            ReceiptSeatKindV1::KernelK1,
            ReceiptSeatKindV1::IndependentChecker,
        ],
        ConsensusPolicyV1::Paranoid => &[
            ReceiptSeatKindV1::KernelK1,
            ReceiptSeatKindV1::KernelK2,
            ReceiptSeatKindV1::IndependentChecker,
            ReceiptSeatKindV1::SimpleCertificateVerifier,
        ],
        ConsensusPolicyV1::CompatibilityBenchmark => &[ReceiptSeatKindV1::KernelK1],
    }
}

/// Typed reason a seat produced no definite verdict (`FL-INV-07`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SeatNoAnswerReasonV1 {
    Absent,
    Cancelled,
    InternalFault,
    NotRun,
    IncompatibleVersion,
}

impl SeatNoAnswerReasonV1 {
    pub const ALL: [SeatNoAnswerReasonV1; 5] = [
        SeatNoAnswerReasonV1::Absent,
        SeatNoAnswerReasonV1::Cancelled,
        SeatNoAnswerReasonV1::InternalFault,
        SeatNoAnswerReasonV1::NotRun,
        SeatNoAnswerReasonV1::IncompatibleVersion,
    ];

    const fn wire_tag(self) -> u8 {
        match self {
            SeatNoAnswerReasonV1::Absent => 0,
            SeatNoAnswerReasonV1::Cancelled => 1,
            SeatNoAnswerReasonV1::InternalFault => 2,
            SeatNoAnswerReasonV1::NotRun => 3,
            SeatNoAnswerReasonV1::IncompatibleVersion => 4,
        }
    }

    const fn from_wire_tag(tag: u8) -> Option<SeatNoAnswerReasonV1> {
        match tag {
            0 => Some(SeatNoAnswerReasonV1::Absent),
            1 => Some(SeatNoAnswerReasonV1::Cancelled),
            2 => Some(SeatNoAnswerReasonV1::InternalFault),
            3 => Some(SeatNoAnswerReasonV1::NotRun),
            4 => Some(SeatNoAnswerReasonV1::IncompatibleVersion),
            _ => None,
        }
    }
}

/// Typed resource limit class exhausted by a seat (`FL-INV-07`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SeatResourceKindV1 {
    Heartbeats,
    ExecutionSteps,
    RecursionDepth,
    Memory,
    StructuralBudget,
    WallClock,
}

impl SeatResourceKindV1 {
    pub const ALL: [SeatResourceKindV1; 6] = [
        SeatResourceKindV1::Heartbeats,
        SeatResourceKindV1::ExecutionSteps,
        SeatResourceKindV1::RecursionDepth,
        SeatResourceKindV1::Memory,
        SeatResourceKindV1::StructuralBudget,
        SeatResourceKindV1::WallClock,
    ];

    const fn wire_tag(self) -> u8 {
        match self {
            SeatResourceKindV1::Heartbeats => 0,
            SeatResourceKindV1::ExecutionSteps => 1,
            SeatResourceKindV1::RecursionDepth => 2,
            SeatResourceKindV1::Memory => 3,
            SeatResourceKindV1::StructuralBudget => 4,
            SeatResourceKindV1::WallClock => 5,
        }
    }

    const fn from_wire_tag(tag: u8) -> Option<SeatResourceKindV1> {
        match tag {
            0 => Some(SeatResourceKindV1::Heartbeats),
            1 => Some(SeatResourceKindV1::ExecutionSteps),
            2 => Some(SeatResourceKindV1::RecursionDepth),
            3 => Some(SeatResourceKindV1::Memory),
            4 => Some(SeatResourceKindV1::StructuralBudget),
            5 => Some(SeatResourceKindV1::WallClock),
            _ => None,
        }
    }
}

impl From<&ResourceReason> for SeatResourceKindV1 {
    fn from(reason: &ResourceReason) -> Self {
        match reason {
            ResourceReason::Heartbeats { .. } => SeatResourceKindV1::Heartbeats,
            ResourceReason::ExecutionSteps => SeatResourceKindV1::ExecutionSteps,
            ResourceReason::RecursionDepth { .. } => SeatResourceKindV1::RecursionDepth,
            ResourceReason::Memory { .. } => SeatResourceKindV1::Memory,
            ResourceReason::StructuralBudget { .. } => SeatResourceKindV1::StructuralBudget,
            ResourceReason::Cancelled => SeatResourceKindV1::WallClock,
        }
    }
}

/// Verdict reported by one consensus seat.
///
/// Exhaustion and non-answers are strictly separated from `Accepted` and
/// `Rejected` so resource noise is legible without ever being waived.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeatOutcomeV1 {
    Accepted {
        proof_digest: Option<Digest>,
        certificate_digest: Option<Digest>,
    },
    Rejected {
        reason: ClaimedRejectionV1,
    },
    Exhausted {
        kind: SeatResourceKindV1,
        limit: u64,
        observed: u64,
        /// Whether this seat's fuel bound is established comparable to the
        /// kernel's bound (`fln-kernel::council` comparability law).
        bound_comparable: bool,
    },
    NoAnswer {
        reason: SeatNoAnswerReasonV1,
    },
}

/// Optional external witness attestation attached to a seat record.
///
/// Strictly non-authoritative: consensus evaluation never allows a witness
/// attestation or signature count to override engine verdicts or admit a
/// declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WitnessAttestationV1 {
    pub witness_id: String,
    pub key_id: Digest,
    pub attestation_digest: Digest,
}

/// Complete evidence reported by one participating seat.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatEvidenceV1 {
    pub seat: ReceiptSeatKindV1,
    pub engine_id: String,
    pub engine_version: u16,
    pub engine_build_root: ContentRoot,
    pub fuel: FuelProfileV1,
    pub outcome: SeatOutcomeV1,
    pub replay_trace_root: Option<ContentRoot>,
    pub witness_attestation: Option<WitnessAttestationV1>,
}

/// Typed soundness or rejection-class disagreement between two seats.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConsensusDisagreementV1 {
    /// One seat accepted while another seat rejected — release-blocking halt.
    AcceptVsReject {
        accept_seat: ReceiptSeatKindV1,
        accept_engine_id: String,
        reject_seat: ReceiptSeatKindV1,
        reject_engine_id: String,
        reject_reason: ClaimedRejectionV1,
    },
    /// Two seats both rejected, but classified distinct rejection reasons.
    RejectionClassConflict {
        left_seat: ReceiptSeatKindV1,
        left_engine_id: String,
        left_reason: ClaimedRejectionV1,
        right_seat: ReceiptSeatKindV1,
        right_engine_id: String,
        right_reason: ClaimedRejectionV1,
    },
}

/// Typed reason consensus halted. Every variant halts publication.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConsensusHaltReasonV1 {
    Disagreement(ConsensusDisagreementV1),
    ExhaustionNotComparable {
        seat: ReceiptSeatKindV1,
        engine_id: String,
        kind: SeatResourceKindV1,
    },
    ResourceExhausted {
        seat: ReceiptSeatKindV1,
        engine_id: String,
        kind: SeatResourceKindV1,
        limit: u64,
        observed: u64,
    },
    SeatNoAnswer {
        seat: ReceiptSeatKindV1,
        engine_id: String,
        reason: SeatNoAnswerReasonV1,
    },
    MissingRequiredSeat {
        seat: ReceiptSeatKindV1,
    },
    NoAuthoritativeEngineSeat,
}

impl ConsensusHaltReasonV1 {
    /// Honest diagnostic distinction matching `fln-kernel::council::Halt`:
    /// true only when the halt is purely a comparable resource stop (never a
    /// disagreement). Even when `true`, the receipt still halts.
    pub const fn is_purely_resource(&self) -> bool {
        matches!(self, ConsensusHaltReasonV1::ResourceExhausted { .. })
    }
}

/// Deterministic consensus status derived from policy and seat evidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConsensusStatusV1 {
    AgreedAccepted,
    AgreedRejected { reason: ClaimedRejectionV1 },
    Halted(ConsensusHaltReasonV1),
}

impl ConsensusStatusV1 {
    pub const fn is_halted(&self) -> bool {
        matches!(self, ConsensusStatusV1::Halted(_))
    }

    pub const fn is_agreed(&self) -> bool {
        !self.is_halted()
    }
}

/// Evaluate multi-seat consensus under Bet B3 and FL-INV-07.
///
/// Order-independent: produces the exact same status regardless of input seat
/// order by canonicalizing over `(seat, engine_id)` first. Never counts votes;
/// a single dissenter halts regardless of how many seats agree, and disagreement
/// always takes precedence over exhaustion, non-answers, or missing seats.
pub fn evaluate_consensus(
    policy: ConsensusPolicyV1,
    seats: &[SeatEvidenceV1],
) -> ConsensusStatusV1 {
    if seats.is_empty() {
        return ConsensusStatusV1::Halted(ConsensusHaltReasonV1::NoAuthoritativeEngineSeat);
    }

    let mut ordered: Vec<&SeatEvidenceV1> = seats.iter().collect();
    ordered.sort_by(|a, b| (a.seat, a.engine_id.as_str()).cmp(&(b.seat, b.engine_id.as_str())));

    // 1. Disagreement check: Accept vs Reject ALWAYS wins first (never masked).
    let mut first_accept: Option<&SeatEvidenceV1> = None;
    let mut first_reject: Option<(&SeatEvidenceV1, ClaimedRejectionV1)> = None;
    for seat in &ordered {
        match seat.outcome {
            SeatOutcomeV1::Accepted { .. } => {
                if first_accept.is_none() {
                    first_accept = Some(seat);
                }
            }
            SeatOutcomeV1::Rejected { reason } => {
                if first_reject.is_none() {
                    first_reject = Some((seat, reason));
                }
            }
            SeatOutcomeV1::Exhausted { .. } | SeatOutcomeV1::NoAnswer { .. } => {}
        }
    }
    if let (Some(acc), Some((rej, reason))) = (first_accept, first_reject) {
        return ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(
            ConsensusDisagreementV1::AcceptVsReject {
                accept_seat: acc.seat,
                accept_engine_id: acc.engine_id.clone(),
                reject_seat: rej.seat,
                reject_engine_id: rej.engine_id.clone(),
                reject_reason: reason,
            },
        ));
    }

    // 2. Rejection-class conflict check across rejecting seats.
    if let Some((left, left_reason)) = first_reject {
        for seat in &ordered {
            if let SeatOutcomeV1::Rejected { reason } = seat.outcome
                && reason != left_reason
            {
                return ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(
                    ConsensusDisagreementV1::RejectionClassConflict {
                        left_seat: left.seat,
                        left_engine_id: left.engine_id.clone(),
                        left_reason,
                        right_seat: seat.seat,
                        right_engine_id: seat.engine_id.clone(),
                        right_reason: reason,
                    },
                ));
            }
        }
    }

    // 3. Incomparable exhaustion halts before comparable exhaustion.
    for seat in &ordered {
        if let SeatOutcomeV1::Exhausted {
            kind,
            bound_comparable: false,
            ..
        } = seat.outcome
        {
            return ConsensusStatusV1::Halted(ConsensusHaltReasonV1::ExhaustionNotComparable {
                seat: seat.seat,
                engine_id: seat.engine_id.clone(),
                kind,
            });
        }
    }

    // 4. Comparable exhaustion still halts (FL-INV-07).
    for seat in &ordered {
        if let SeatOutcomeV1::Exhausted {
            kind,
            limit,
            observed,
            bound_comparable: true,
        } = seat.outcome
        {
            return ConsensusStatusV1::Halted(ConsensusHaltReasonV1::ResourceExhausted {
                seat: seat.seat,
                engine_id: seat.engine_id.clone(),
                kind,
                limit,
                observed,
            });
        }
    }

    // 5. Any seat non-answer halts (FL-INV-07).
    for seat in &ordered {
        if let SeatOutcomeV1::NoAnswer { reason } = seat.outcome {
            return ConsensusStatusV1::Halted(ConsensusHaltReasonV1::SeatNoAnswer {
                seat: seat.seat,
                engine_id: seat.engine_id.clone(),
                reason,
            });
        }
    }

    // 6. Verify every policy-required seat kind is present.
    for &required in required_seats_for_policy(policy) {
        if !ordered.iter().any(|s| s.seat == required) {
            return ConsensusStatusV1::Halted(ConsensusHaltReasonV1::MissingRequiredSeat {
                seat: required,
            });
        }
    }

    // 7. Defensive authority check: witnesses/verifiers alone can never satisfy consensus.
    if !ordered
        .iter()
        .any(|s| s.seat == ReceiptSeatKindV1::KernelK1)
    {
        return ConsensusStatusV1::Halted(ConsensusHaltReasonV1::NoAuthoritativeEngineSeat);
    }

    // 8. Every present seat is definite and unanimous, and all required seats ran.
    match first_reject {
        Some((_, reason)) => ConsensusStatusV1::AgreedRejected { reason },
        None => ConsensusStatusV1::AgreedAccepted,
    }
}

/// Semantic provenance coordinates bound into a consensus receipt.
///
/// Every field here participates in [`ConsensusReceiptV1::semantic_root`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptProvenanceV1 {
    pub epoch: EpochId,
    pub mode: Mode,
    pub reproducibility: ReproducibilityProfile,
    pub build_profile: BuildProfileId,
    pub environment_root: ContentRoot,
    pub dependency_roots: Vec<ContentRoot>,
    pub input_root: ContentRoot,
    pub declaration_root: ContentRoot,
    pub policy_root: ContentRoot,
    pub certificate_digest: Option<Digest>,
    pub cartridge_manifest_root: Option<Digest>,
}

/// Operational metadata carried beside — never inside — the semantic receipt root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperationalEnvelopeV1 {
    pub worker_id: String,
    pub duration_micros: u64,
    pub peak_memory_bytes: u64,
    pub thread_count: u16,
}

/// Structural invariant violated by a receipt.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReceiptRuleV1 {
    EmptySeats,
    TooManySeats,
    SeatsNotStrictlySorted,
    EmptyEngineId,
    InvalidEngineId,
    ZeroEngineVersion,
    EmptyWitnessId,
    InvalidWitnessId,
    TooManyDependencyRoots,
    DependencyRootsNotStrictlySorted,
    EmptyWorkerId,
    InvalidWorkerId,
    ZeroThreadCount,
    ConsensusStatusMismatch,
}

/// Typed refusal when constructing or decoding a consensus receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReceiptRefusalV1 {
    SchemaNameMismatch,
    UnsupportedVersion { seen: u16 },
    Malformed(CanonError),
    InvalidStructure { rule: ReceiptRuleV1, index: u64 },
}

/// Outcome of budgeted receipt decoding (`FL-INV-07`).
pub type ReceiptDecodeOutcomeV1 = Outcome<Result<ConsensusReceiptV1, ReceiptRefusalV1>>;

/// Versioned multi-seat consensus receipt (`SCHEMA_CONSENSUS_RECEIPT` v1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConsensusReceiptV1 {
    pub authority: ReceiptAuthorityV1,
    pub provenance: ReceiptProvenanceV1,
    pub consensus_policy: ConsensusPolicyV1,
    pub seats: Vec<SeatEvidenceV1>,
    pub consensus_status: ConsensusStatusV1,
    pub operational: Option<OperationalEnvelopeV1>,
}

impl ConsensusReceiptV1 {
    /// Construct a receipt from arbitrary seat order. Seats are canonically
    /// sorted by `(seat, engine_id)` (refusing duplicates), consensus status is
    /// computed deterministically via [`evaluate_consensus`], and every
    /// structural law is validated before returning.
    pub fn build(
        provenance: ReceiptProvenanceV1,
        consensus_policy: ConsensusPolicyV1,
        mut seats: Vec<SeatEvidenceV1>,
        operational: Option<OperationalEnvelopeV1>,
    ) -> Result<ConsensusReceiptV1, ReceiptRefusalV1> {
        seats.sort_by(|a, b| (a.seat, a.engine_id.as_str()).cmp(&(b.seat, b.engine_id.as_str())));
        let consensus_status = evaluate_consensus(consensus_policy, &seats);
        let receipt = ConsensusReceiptV1 {
            authority: ReceiptAuthorityV1::ObservationalOnly,
            provenance,
            consensus_policy,
            seats,
            consensus_status,
            operational,
        };
        receipt.validate()?;
        Ok(receipt)
    }

    /// Construct from pre-ordered seats and an explicit claimed status (mainly
    /// for testing anti-forgery validation or re-checking decoded records).
    pub fn from_parts(
        provenance: ReceiptProvenanceV1,
        consensus_policy: ConsensusPolicyV1,
        seats: Vec<SeatEvidenceV1>,
        consensus_status: ConsensusStatusV1,
        operational: Option<OperationalEnvelopeV1>,
    ) -> Result<ConsensusReceiptV1, ReceiptRefusalV1> {
        let receipt = ConsensusReceiptV1 {
            authority: ReceiptAuthorityV1::ObservationalOnly,
            provenance,
            consensus_policy,
            seats,
            consensus_status,
            operational,
        };
        receipt.validate()?;
        Ok(receipt)
    }

    /// Return a copy stripped of operational metadata (preserving `semantic_root`).
    pub fn without_operational(&self) -> ConsensusReceiptV1 {
        let mut clone = self.clone();
        clone.operational = None;
        clone
    }

    /// Validate all structural laws and anti-forgery consensus consistency.
    pub fn validate(&self) -> Result<(), ReceiptRefusalV1> {
        if self.provenance.dependency_roots.len() > MAX_RECEIPT_DEPENDENCY_ROOTS {
            return Err(ReceiptRefusalV1::InvalidStructure {
                rule: ReceiptRuleV1::TooManyDependencyRoots,
                index: self.provenance.dependency_roots.len() as u64,
            });
        }
        for i in 1..self.provenance.dependency_roots.len() {
            if self.provenance.dependency_roots[i - 1].bytes()
                >= self.provenance.dependency_roots[i].bytes()
            {
                return Err(ReceiptRefusalV1::InvalidStructure {
                    rule: ReceiptRuleV1::DependencyRootsNotStrictlySorted,
                    index: i as u64,
                });
            }
        }

        if self.seats.is_empty() {
            return Err(ReceiptRefusalV1::InvalidStructure {
                rule: ReceiptRuleV1::EmptySeats,
                index: 0,
            });
        }
        if self.seats.len() > MAX_RECEIPT_SEATS {
            return Err(ReceiptRefusalV1::InvalidStructure {
                rule: ReceiptRuleV1::TooManySeats,
                index: self.seats.len() as u64,
            });
        }

        for (i, seat) in self.seats.iter().enumerate() {
            if seat.engine_id.is_empty() {
                return Err(ReceiptRefusalV1::InvalidStructure {
                    rule: ReceiptRuleV1::EmptyEngineId,
                    index: i as u64,
                });
            }
            if !is_valid_token_identifier(&seat.engine_id) {
                return Err(ReceiptRefusalV1::InvalidStructure {
                    rule: ReceiptRuleV1::InvalidEngineId,
                    index: i as u64,
                });
            }
            if seat.engine_version == 0 {
                return Err(ReceiptRefusalV1::InvalidStructure {
                    rule: ReceiptRuleV1::ZeroEngineVersion,
                    index: i as u64,
                });
            }
            if let Some(witness) = &seat.witness_attestation {
                if witness.witness_id.is_empty() {
                    return Err(ReceiptRefusalV1::InvalidStructure {
                        rule: ReceiptRuleV1::EmptyWitnessId,
                        index: i as u64,
                    });
                }
                if !is_valid_token_identifier(&witness.witness_id) {
                    return Err(ReceiptRefusalV1::InvalidStructure {
                        rule: ReceiptRuleV1::InvalidWitnessId,
                        index: i as u64,
                    });
                }
            }
            if i > 0 {
                let prev = &self.seats[i - 1];
                if (prev.seat, prev.engine_id.as_str()) >= (seat.seat, seat.engine_id.as_str()) {
                    return Err(ReceiptRefusalV1::InvalidStructure {
                        rule: ReceiptRuleV1::SeatsNotStrictlySorted,
                        index: i as u64,
                    });
                }
            }
        }

        if let Some(op) = &self.operational {
            if op.worker_id.is_empty() {
                return Err(ReceiptRefusalV1::InvalidStructure {
                    rule: ReceiptRuleV1::EmptyWorkerId,
                    index: 0,
                });
            }
            if !is_valid_printable_identifier(&op.worker_id) {
                return Err(ReceiptRefusalV1::InvalidStructure {
                    rule: ReceiptRuleV1::InvalidWorkerId,
                    index: 0,
                });
            }
            if op.thread_count == 0 {
                return Err(ReceiptRefusalV1::InvalidStructure {
                    rule: ReceiptRuleV1::ZeroThreadCount,
                    index: 0,
                });
            }
        }

        let recomputed = evaluate_consensus(self.consensus_policy, &self.seats);
        if recomputed != self.consensus_status {
            return Err(ReceiptRefusalV1::InvalidStructure {
                rule: ReceiptRuleV1::ConsensusStatusMismatch,
                index: 0,
            });
        }

        Ok(())
    }

    /// Domain-separated digest of ONLY the provenance coordinates.
    pub fn provenance_root(&self) -> Result<Digest, ReceiptRefusalV1> {
        self.validate()?;
        let mut writer = CanonWriter::new();
        writer.str("fln.receipt.provenance/1");
        write_provenance(&mut writer, &self.provenance);
        Ok(hash(Domain::Receipt, &writer.into_bytes()))
    }

    /// Domain-separated semantic receipt root (`Domain::Receipt`).
    ///
    /// Covers schema, provenance, policy, canonical seats, and consensus status.
    /// Completely invariant to [`OperationalEnvelopeV1`].
    pub fn semantic_root(&self) -> Result<Digest, ReceiptRefusalV1> {
        self.validate()?;
        let mut writer = CanonWriter::new();
        writer.schema(SCHEMA_CONSENSUS_RECEIPT);
        writer.str("fln.receipt.semantic/1");
        write_provenance(&mut writer, &self.provenance);
        write_consensus_policy(&mut writer, self.consensus_policy);
        write_seats(&mut writer, &self.seats);
        write_consensus_status(&mut writer, &self.consensus_status);
        Ok(hash(Domain::Receipt, &writer.into_bytes()))
    }

    /// Separate operational-metadata digest (`Domain::OperationalMeta`).
    pub fn operational_root(&self) -> Result<Option<Digest>, ReceiptRefusalV1> {
        self.validate()?;
        let Some(op) = &self.operational else {
            return Ok(None);
        };
        let mut writer = CanonWriter::new();
        writer.str("fln.receipt.operational/1");
        write_operational(&mut writer, op);
        Ok(Some(hash(Domain::OperationalMeta, &writer.into_bytes())))
    }

    /// Outer publication root joining semantic and operational roots without
    /// letting operational metadata rewrite [`semantic_root`](Self::semantic_root).
    pub fn publication_root(&self) -> Result<Digest, ReceiptRefusalV1> {
        let sem = self.semantic_root()?;
        let op = self.operational_root()?;
        let mut hasher = DomainHasher::new(Domain::Receipt);
        hasher.update(b"fln.receipt.publication/1\0");
        hasher.update(&sem.0);
        match op {
            Some(op_digest) => {
                hasher.update(&[1]);
                hasher.update(&op_digest.0);
            }
            None => {
                hasher.update(&[0]);
            }
        }
        Ok(hasher.finalize())
    }

    /// Canonical schema-headed bytes. Invalid in-memory receipts are refused.
    pub fn to_canonical_bytes(&self) -> Result<Vec<u8>, ReceiptRefusalV1> {
        self.validate()?;
        let mut writer = CanonWriter::new();
        writer.schema(SCHEMA_CONSENSUS_RECEIPT);
        write_provenance(&mut writer, &self.provenance);
        write_consensus_policy(&mut writer, self.consensus_policy);
        write_seats(&mut writer, &self.seats);
        write_consensus_status(&mut writer, &self.consensus_status);
        writer.bool(self.operational.is_some());
        if let Some(op) = &self.operational {
            write_operational(&mut writer, op);
        }
        Ok(writer.into_bytes())
    }

    /// Total canonical decode with unlimited budget.
    pub fn from_canonical_bytes(bytes: &[u8]) -> ReceiptDecodeOutcomeV1 {
        Self::from_canonical_bytes_budgeted(bytes, DecodeBudget::unlimited())
    }

    /// Total canonical decode under the caller's structural budget (`FL-INV-07`).
    pub fn from_canonical_bytes_budgeted(
        bytes: &[u8],
        budget: DecodeBudget,
    ) -> ReceiptDecodeOutcomeV1 {
        let mut reader = CanonReader::with_budget(bytes, budget);

        macro_rules! read {
            ($expr:expr) => {
                match $expr {
                    Ok(value) => value,
                    Err(error) => {
                        return match reader.exhausted() {
                            Some(exhausted) => Outcome::Inconclusive(exhausted.into_inconclusive()),
                            None => Outcome::Complete(Err(ReceiptRefusalV1::Malformed(error))),
                        };
                    }
                }
            };
        }

        let schema_name = read!(reader.str());
        if schema_name != SCHEMA_CONSENSUS_RECEIPT.name {
            return Outcome::Complete(Err(ReceiptRefusalV1::SchemaNameMismatch));
        }
        let version = read!(reader.u16());
        if version != SCHEMA_CONSENSUS_RECEIPT.version {
            return Outcome::Complete(Err(ReceiptRefusalV1::UnsupportedVersion { seen: version }));
        }

        let provenance = read!(read_provenance(&mut reader));
        let consensus_policy = read!(read_consensus_policy(&mut reader));
        let seats = read!(read_seats(&mut reader));
        let consensus_status = read!(read_consensus_status(&mut reader));
        let has_operational = read!(reader.bool());
        let operational = if has_operational {
            Some(read!(read_operational(&mut reader)))
        } else {
            None
        };
        if let Err(error) = reader.finish() {
            return Outcome::Complete(Err(ReceiptRefusalV1::Malformed(error)));
        }

        let receipt = ConsensusReceiptV1 {
            authority: ReceiptAuthorityV1::ObservationalOnly,
            provenance,
            consensus_policy,
            seats,
            consensus_status,
            operational,
        };
        match receipt.validate() {
            Ok(()) => Outcome::Complete(Ok(receipt)),
            Err(refusal) => Outcome::Complete(Err(refusal)),
        }
    }

    /// Verify this receipt against a replay expectation (environment, mode,
    /// epoch, policy, declaration/input roots, optional certificate/cartridge,
    /// and pinned engine build roots).
    pub fn verify_replay_binding(
        &self,
        expected: &ReceiptReplayExpectationV1,
    ) -> Result<(), ReceiptReplayMismatchV1> {
        if self.validate().is_err() {
            return Err(ReceiptReplayMismatchV1::InvalidReceiptStructure);
        }
        if self.provenance.epoch != expected.epoch {
            return Err(ReceiptReplayMismatchV1::EpochMismatch {
                expected: expected.epoch,
                found: self.provenance.epoch,
            });
        }
        if self.provenance.mode != expected.mode {
            return Err(ReceiptReplayMismatchV1::ModeMismatch {
                expected: expected.mode,
                found: self.provenance.mode,
            });
        }
        if self.provenance.reproducibility != expected.reproducibility {
            return Err(ReceiptReplayMismatchV1::ReproducibilityMismatch {
                expected: expected.reproducibility,
                found: self.provenance.reproducibility,
            });
        }
        if self.provenance.build_profile != expected.build_profile {
            return Err(ReceiptReplayMismatchV1::BuildProfileMismatch {
                expected: expected.build_profile,
                found: self.provenance.build_profile,
            });
        }
        if self.consensus_policy != expected.consensus_policy {
            return Err(ReceiptReplayMismatchV1::ConsensusPolicyMismatch {
                expected: expected.consensus_policy,
                found: self.consensus_policy,
            });
        }
        if self.provenance.environment_root != expected.environment_root {
            return Err(ReceiptReplayMismatchV1::EnvironmentRootMismatch);
        }
        if self.provenance.input_root != expected.input_root {
            return Err(ReceiptReplayMismatchV1::InputRootMismatch);
        }
        if self.provenance.declaration_root != expected.declaration_root {
            return Err(ReceiptReplayMismatchV1::DeclarationRootMismatch);
        }
        if self.provenance.policy_root != expected.policy_root {
            return Err(ReceiptReplayMismatchV1::PolicyRootMismatch);
        }
        if let Some(exp_deps) = &expected.expected_dependency_roots
            && self.provenance.dependency_roots != *exp_deps
        {
            return Err(ReceiptReplayMismatchV1::DependencyRootsMismatch);
        }
        if let Some(exp_cert) = expected.certificate_digest
            && self.provenance.certificate_digest != Some(exp_cert)
        {
            return Err(ReceiptReplayMismatchV1::CertificateDigestMismatch);
        }
        if let Some(exp_cart) = expected.cartridge_manifest_root
            && self.provenance.cartridge_manifest_root != Some(exp_cart)
        {
            return Err(ReceiptReplayMismatchV1::CartridgeManifestRootMismatch);
        }
        for (&seat_kind, &expected_build_root) in &expected.expected_engine_builds {
            let mut saw_kind = false;
            for seat in self.seats.iter().filter(|s| s.seat == seat_kind) {
                saw_kind = true;
                if seat.engine_build_root != expected_build_root {
                    return Err(ReceiptReplayMismatchV1::StaleEngineBuildRoot { seat: seat_kind });
                }
            }
            if !saw_kind {
                return Err(ReceiptReplayMismatchV1::MissingExpectedSeat { seat: seat_kind });
            }
        }
        if expected.require_agreed && self.consensus_status.is_halted() {
            return Err(ReceiptReplayMismatchV1::ConsensusHalted);
        }
        Ok(())
    }
}

/// Replay expectation checked against a decoded [`ConsensusReceiptV1`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceiptReplayExpectationV1 {
    pub epoch: EpochId,
    pub mode: Mode,
    pub reproducibility: ReproducibilityProfile,
    pub build_profile: BuildProfileId,
    pub consensus_policy: ConsensusPolicyV1,
    pub environment_root: ContentRoot,
    pub input_root: ContentRoot,
    pub declaration_root: ContentRoot,
    pub policy_root: ContentRoot,
    pub expected_dependency_roots: Option<Vec<ContentRoot>>,
    pub certificate_digest: Option<Digest>,
    pub cartridge_manifest_root: Option<Digest>,
    pub expected_engine_builds: BTreeMap<ReceiptSeatKindV1, ContentRoot>,
    pub require_agreed: bool,
}

/// Typed mismatch during replay binding verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReceiptReplayMismatchV1 {
    InvalidReceiptStructure,
    EpochMismatch {
        expected: EpochId,
        found: EpochId,
    },
    ModeMismatch {
        expected: Mode,
        found: Mode,
    },
    ReproducibilityMismatch {
        expected: ReproducibilityProfile,
        found: ReproducibilityProfile,
    },
    BuildProfileMismatch {
        expected: BuildProfileId,
        found: BuildProfileId,
    },
    ConsensusPolicyMismatch {
        expected: ConsensusPolicyV1,
        found: ConsensusPolicyV1,
    },
    EnvironmentRootMismatch,
    InputRootMismatch,
    DeclarationRootMismatch,
    PolicyRootMismatch,
    DependencyRootsMismatch,
    CertificateDigestMismatch,
    CartridgeManifestRootMismatch,
    MissingExpectedSeat {
        seat: ReceiptSeatKindV1,
    },
    StaleEngineBuildRoot {
        seat: ReceiptSeatKindV1,
    },
    ConsensusHalted,
}

/// Result of a successful failure-atomic receipt publication.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublishedReceiptV1 {
    pub path: PathBuf,
    pub semantic_root: Digest,
    pub publication_root: Digest,
    pub bytes_written: usize,
}

/// Typed error from failure-atomic receipt publication.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReceiptPublishError {
    InvalidFileName,
    InvalidReceipt(ReceiptRefusalV1),
    HaltedReceiptRefusedForAgreedLane,
    AgreedReceiptRefusedForQuarantineLane,
    RoundTripVerificationFailed,
    Io(String),
}

/// Failure-atomic receipt publisher.
///
/// Guarantees that a cancelled or failed write never leaves a partial or
/// half-written receipt at the destination path, and that halted receipts can
/// never enter the agreed-receipt publication lane.
pub struct ReceiptPublisherV1;

impl ReceiptPublisherV1 {
    /// Atomically publish an agreed receipt (`AgreedAccepted` or `AgreedRejected`).
    /// Halted receipts are refused before any disk I/O occurs.
    pub fn publish_agreed(
        dir: &Path,
        file_name: &str,
        receipt: &ConsensusReceiptV1,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Outcome<Result<PublishedReceiptV1, ReceiptPublishError>> {
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled("receipt publish cancelled"));
        }
        if let Err(err) = receipt.validate() {
            return Outcome::Complete(Err(ReceiptPublishError::InvalidReceipt(err)));
        }
        if receipt.consensus_status.is_halted() {
            return Outcome::Complete(Err(ReceiptPublishError::HaltedReceiptRefusedForAgreedLane));
        }
        Self::publish_atomic(dir, file_name, receipt, cancel)
    }

    /// Atomically publish a halted receipt strictly into a quarantine directory
    /// for audit and diagnosis. Agreed receipts are refused here.
    pub fn publish_quarantined_halt(
        quarantine_dir: &Path,
        file_name: &str,
        receipt: &ConsensusReceiptV1,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Outcome<Result<PublishedReceiptV1, ReceiptPublishError>> {
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled(
                "quarantined receipt publish cancelled",
            ));
        }
        if let Err(err) = receipt.validate() {
            return Outcome::Complete(Err(ReceiptPublishError::InvalidReceipt(err)));
        }
        if !receipt.consensus_status.is_halted() {
            return Outcome::Complete(Err(
                ReceiptPublishError::AgreedReceiptRefusedForQuarantineLane,
            ));
        }
        Self::publish_atomic(quarantine_dir, file_name, receipt, cancel)
    }

    fn publish_atomic(
        dir: &Path,
        file_name: &str,
        receipt: &ConsensusReceiptV1,
        cancel: &mut dyn FnMut() -> bool,
    ) -> Outcome<Result<PublishedReceiptV1, ReceiptPublishError>> {
        if !is_safe_file_name(file_name) {
            return Outcome::Complete(Err(ReceiptPublishError::InvalidFileName));
        }
        if cancel() {
            return Outcome::Inconclusive(Inconclusive::cancelled(
                "receipt publish cancelled before encode",
            ));
        }
        let bytes = match receipt.to_canonical_bytes() {
            Ok(b) => b,
            Err(err) => return Outcome::Complete(Err(ReceiptPublishError::InvalidReceipt(err))),
        };
        let semantic_root = match receipt.semantic_root() {
            Ok(r) => r,
            Err(err) => return Outcome::Complete(Err(ReceiptPublishError::InvalidReceipt(err))),
        };
        let publication_root = match receipt.publication_root() {
            Ok(r) => r,
            Err(err) => return Outcome::Complete(Err(ReceiptPublishError::InvalidReceipt(err))),
        };

        // Pre-write self-check: decode our own bytes before touching disk.
        match ConsensusReceiptV1::from_canonical_bytes(&bytes) {
            Outcome::Complete(Ok(decoded))
                if decoded == *receipt && decoded.semantic_root().ok() == Some(semantic_root) => {}
            _ => {
                return Outcome::Complete(Err(ReceiptPublishError::RoundTripVerificationFailed));
            }
        }

        if let Err(err) = fs::create_dir_all(dir) {
            return Outcome::Complete(Err(ReceiptPublishError::Io(err.to_string())));
        }

        let seq = STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
        let staging_name = format!(".{file_name}.staging.{}.{seq}.tmp", std::process::id());
        let staging_path = dir.join(&staging_name);
        let final_path = dir.join(file_name);

        let write_result = (|| -> std::io::Result<()> {
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&staging_path)?;
            file.write_all(&bytes)?;
            file.sync_all()?;
            Ok(())
        })();

        if let Err(err) = write_result {
            let _ = fs::remove_file(&staging_path);
            return Outcome::Complete(Err(ReceiptPublishError::Io(err.to_string())));
        }

        if cancel() {
            let _ = fs::remove_file(&staging_path);
            return Outcome::Inconclusive(Inconclusive::cancelled(
                "receipt publish cancelled before atomic commit",
            ));
        }

        if let Err(err) = fs::rename(&staging_path, &final_path) {
            let _ = fs::remove_file(&staging_path);
            return Outcome::Complete(Err(ReceiptPublishError::Io(err.to_string())));
        }

        Outcome::Complete(Ok(PublishedReceiptV1 {
            path: final_path,
            semantic_root,
            publication_root,
            bytes_written: bytes.len(),
        }))
    }
}

// ---------------------------------------------------------------------------
// Internal validation & canonical wire encoding helpers
// ---------------------------------------------------------------------------

fn is_valid_token_identifier(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= MAX_IDENTIFIER_BYTES
        && s.bytes()
            .all(|b| b.is_ascii_graphic() && b != b'/' && b != b'\\')
}

fn is_valid_printable_identifier(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= MAX_IDENTIFIER_BYTES
        && s.bytes().all(|b| b.is_ascii_graphic() || b == b' ')
        && s.trim() == s
}

fn is_safe_file_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= MAX_IDENTIFIER_BYTES
        && !name.starts_with('.')
        && !name.contains('/')
        && !name.contains('\\')
        && !name.contains('\0')
        && name != "."
        && name != ".."
}

fn write_digest(writer: &mut CanonWriter, digest: Digest) {
    writer.bytes(&digest.0);
}

fn read_digest(reader: &mut CanonReader<'_>) -> Result<Digest, CanonError> {
    let raw = reader.bytes()?;
    let arr: [u8; 32] = raw
        .try_into()
        .map_err(|_| reader.reject("digest must be 32 bytes"))?;
    reader.charge_node()?;
    Ok(Digest(arr))
}

fn write_opt_digest(writer: &mut CanonWriter, digest: Option<Digest>) {
    writer.bool(digest.is_some());
    if let Some(d) = digest {
        write_digest(writer, d);
    }
}

fn read_opt_digest(reader: &mut CanonReader<'_>) -> Result<Option<Digest>, CanonError> {
    if reader.bool()? {
        Ok(Some(read_digest(reader)?))
    } else {
        Ok(None)
    }
}

fn write_root(writer: &mut CanonWriter, root: ContentRoot) {
    writer.bytes(&root.bytes());
}

fn read_root(reader: &mut CanonReader<'_>) -> Result<ContentRoot, CanonError> {
    Ok(ContentRoot::new(read_digest(reader)?.0))
}

fn write_opt_root(writer: &mut CanonWriter, root: Option<ContentRoot>) {
    writer.bool(root.is_some());
    if let Some(r) = root {
        write_root(writer, r);
    }
}

fn read_opt_root(reader: &mut CanonReader<'_>) -> Result<Option<ContentRoot>, CanonError> {
    if reader.bool()? {
        Ok(Some(read_root(reader)?))
    } else {
        Ok(None)
    }
}

fn write_mode(writer: &mut CanonWriter, mode: Mode) {
    let tag = match mode {
        Mode::Faithful => 0,
        Mode::Sound => 1,
        Mode::Frontier => 2,
    };
    writer.u8(tag);
}

fn read_mode(reader: &mut CanonReader<'_>) -> Result<Mode, CanonError> {
    match reader.u8()? {
        0 => Ok(Mode::Faithful),
        1 => Ok(Mode::Sound),
        2 => Ok(Mode::Frontier),
        _ => Err(reader.reject("unknown mode tag")),
    }
}

fn write_reproducibility(writer: &mut CanonWriter, repro: ReproducibilityProfile) {
    let tag = match repro {
        ReproducibilityProfile::Standard => 0,
        ReproducibilityProfile::Certified => 1,
    };
    writer.u8(tag);
}

fn read_reproducibility(
    reader: &mut CanonReader<'_>,
) -> Result<ReproducibilityProfile, CanonError> {
    match reader.u8()? {
        0 => Ok(ReproducibilityProfile::Standard),
        1 => Ok(ReproducibilityProfile::Certified),
        _ => Err(reader.reject("unknown reproducibility profile tag")),
    }
}

fn write_consensus_policy(writer: &mut CanonWriter, policy: ConsensusPolicyV1) {
    let tag = match policy {
        ConsensusPolicyV1::Standard => 0,
        ConsensusPolicyV1::Release => 1,
        ConsensusPolicyV1::Paranoid => 2,
        ConsensusPolicyV1::CompatibilityBenchmark => 3,
    };
    writer.u8(tag);
}

fn read_consensus_policy(reader: &mut CanonReader<'_>) -> Result<ConsensusPolicyV1, CanonError> {
    match reader.u8()? {
        0 => Ok(ConsensusPolicyV1::Standard),
        1 => Ok(ConsensusPolicyV1::Release),
        2 => Ok(ConsensusPolicyV1::Paranoid),
        3 => Ok(ConsensusPolicyV1::CompatibilityBenchmark),
        _ => Err(reader.reject("unknown consensus policy tag")),
    }
}

fn write_rejection(writer: &mut CanonWriter, rej: ClaimedRejectionV1) {
    let tag = match rej {
        ClaimedRejectionV1::IllTyped => 0,
        ClaimedRejectionV1::DefinitionalMismatch => 1,
        ClaimedRejectionV1::UniverseViolation => 2,
        ClaimedRejectionV1::PositivityViolation => 3,
        ClaimedRejectionV1::DeclarationConflict => 4,
        ClaimedRejectionV1::UnsafeDeclaration => 5,
    };
    writer.u8(tag);
}

fn read_rejection(reader: &mut CanonReader<'_>) -> Result<ClaimedRejectionV1, CanonError> {
    match reader.u8()? {
        0 => Ok(ClaimedRejectionV1::IllTyped),
        1 => Ok(ClaimedRejectionV1::DefinitionalMismatch),
        2 => Ok(ClaimedRejectionV1::UniverseViolation),
        3 => Ok(ClaimedRejectionV1::PositivityViolation),
        4 => Ok(ClaimedRejectionV1::DeclarationConflict),
        5 => Ok(ClaimedRejectionV1::UnsafeDeclaration),
        _ => Err(reader.reject("unknown rejection class tag")),
    }
}

fn write_fuel(writer: &mut CanonWriter, fuel: FuelProfileV1) {
    writer.u64(fuel.profile_id as u64);
    writer.u64((fuel.profile_id >> 64) as u64);
    writer.u64(fuel.heartbeats);
    writer.u64(fuel.recursion_depth);
    writer.u64(fuel.reduction_steps);
    writer.u64(fuel.expanded_weight);
    writer.u64(fuel.allocation_bytes);
}

fn read_fuel(reader: &mut CanonReader<'_>) -> Result<FuelProfileV1, CanonError> {
    let lo = u128::from(reader.u64()?);
    let hi = u128::from(reader.u64()?);
    let profile_id = lo | (hi << 64);
    let heartbeats = reader.u64()?;
    let recursion_depth = reader.u64()?;
    let reduction_steps = reader.u64()?;
    let expanded_weight = reader.u64()?;
    let allocation_bytes = reader.u64()?;
    reader.charge_node()?;
    Ok(FuelProfileV1 {
        profile_id,
        heartbeats,
        recursion_depth,
        reduction_steps,
        expanded_weight,
        allocation_bytes,
    })
}

fn write_u128(writer: &mut CanonWriter, val: u128) {
    writer.u64(val as u64);
    writer.u64((val >> 64) as u64);
}

fn read_u128(reader: &mut CanonReader<'_>) -> Result<u128, CanonError> {
    let lo = u128::from(reader.u64()?);
    let hi = u128::from(reader.u64()?);
    Ok(lo | (hi << 64))
}

fn write_provenance(writer: &mut CanonWriter, prov: &ReceiptProvenanceV1) {
    write_u128(writer, prov.epoch.get());
    write_mode(writer, prov.mode);
    write_reproducibility(writer, prov.reproducibility);
    write_u128(writer, prov.build_profile.get());
    write_root(writer, prov.environment_root);
    writer.u64(prov.dependency_roots.len() as u64);
    for &dep in &prov.dependency_roots {
        write_root(writer, dep);
    }
    write_root(writer, prov.input_root);
    write_root(writer, prov.declaration_root);
    write_root(writer, prov.policy_root);
    write_opt_digest(writer, prov.certificate_digest);
    write_opt_digest(writer, prov.cartridge_manifest_root);
}

fn read_provenance(reader: &mut CanonReader<'_>) -> Result<ReceiptProvenanceV1, CanonError> {
    let epoch = EpochId::new(read_u128(reader)?);
    let mode = read_mode(reader)?;
    let reproducibility = read_reproducibility(reader)?;
    let build_profile = BuildProfileId::new(read_u128(reader)?);
    let environment_root = read_root(reader)?;
    let dep_count = reader.u64()?;
    if dep_count > MAX_RECEIPT_DEPENDENCY_ROOTS as u64 {
        return Err(reader.reject("too many receipt dependency roots"));
    }
    let dep_len = dep_count as usize;
    let mut dependency_roots = Vec::with_capacity(dep_len.min(64));
    for _ in 0..dep_len {
        dependency_roots.push(read_root(reader)?);
    }
    let input_root = read_root(reader)?;
    let declaration_root = read_root(reader)?;
    let policy_root = read_root(reader)?;
    let certificate_digest = read_opt_digest(reader)?;
    let cartridge_manifest_root = read_opt_digest(reader)?;
    reader.charge_node()?;
    Ok(ReceiptProvenanceV1 {
        epoch,
        mode,
        reproducibility,
        build_profile,
        environment_root,
        dependency_roots,
        input_root,
        declaration_root,
        policy_root,
        certificate_digest,
        cartridge_manifest_root,
    })
}

fn write_seat_outcome(writer: &mut CanonWriter, outcome: &SeatOutcomeV1) {
    match outcome {
        SeatOutcomeV1::Accepted {
            proof_digest,
            certificate_digest,
        } => {
            writer.u8(0);
            write_opt_digest(writer, *proof_digest);
            write_opt_digest(writer, *certificate_digest);
        }
        SeatOutcomeV1::Rejected { reason } => {
            writer.u8(1);
            write_rejection(writer, *reason);
        }
        SeatOutcomeV1::Exhausted {
            kind,
            limit,
            observed,
            bound_comparable,
        } => {
            writer.u8(2);
            writer.u8(kind.wire_tag());
            writer.u64(*limit);
            writer.u64(*observed);
            writer.bool(*bound_comparable);
        }
        SeatOutcomeV1::NoAnswer { reason } => {
            writer.u8(3);
            writer.u8(reason.wire_tag());
        }
    }
}

fn read_seat_outcome(reader: &mut CanonReader<'_>) -> Result<SeatOutcomeV1, CanonError> {
    let outcome = match reader.u8()? {
        0 => SeatOutcomeV1::Accepted {
            proof_digest: read_opt_digest(reader)?,
            certificate_digest: read_opt_digest(reader)?,
        },
        1 => SeatOutcomeV1::Rejected {
            reason: read_rejection(reader)?,
        },
        2 => {
            let kind = SeatResourceKindV1::from_wire_tag(reader.u8()?)
                .ok_or_else(|| reader.reject("unknown seat resource kind tag"))?;
            let limit = reader.u64()?;
            let observed = reader.u64()?;
            let bound_comparable = reader.bool()?;
            SeatOutcomeV1::Exhausted {
                kind,
                limit,
                observed,
                bound_comparable,
            }
        }
        3 => {
            let reason = SeatNoAnswerReasonV1::from_wire_tag(reader.u8()?)
                .ok_or_else(|| reader.reject("unknown seat no-answer reason tag"))?;
            SeatOutcomeV1::NoAnswer { reason }
        }
        _ => return Err(reader.reject("unknown seat outcome tag")),
    };
    reader.charge_node()?;
    Ok(outcome)
}

fn write_seats(writer: &mut CanonWriter, seats: &[SeatEvidenceV1]) {
    writer.u64(seats.len() as u64);
    for seat in seats {
        writer.u8(seat.seat.wire_tag());
        writer.str(&seat.engine_id);
        writer.u16(seat.engine_version);
        write_root(writer, seat.engine_build_root);
        write_fuel(writer, seat.fuel);
        write_seat_outcome(writer, &seat.outcome);
        write_opt_root(writer, seat.replay_trace_root);
        writer.bool(seat.witness_attestation.is_some());
        if let Some(witness) = &seat.witness_attestation {
            writer.str(&witness.witness_id);
            write_digest(writer, witness.key_id);
            write_digest(writer, witness.attestation_digest);
        }
    }
}

fn read_bounded_ident(reader: &mut CanonReader<'_>) -> Result<String, CanonError> {
    let s = reader.str()?;
    if s.len() > MAX_IDENTIFIER_BYTES {
        return Err(reader.reject("identifier exceeds maximum byte length"));
    }
    Ok(s.to_owned())
}

fn read_seats(reader: &mut CanonReader<'_>) -> Result<Vec<SeatEvidenceV1>, CanonError> {
    let count = reader.u64()?;
    if count > MAX_RECEIPT_SEATS as u64 {
        return Err(reader.reject("too many receipt seats"));
    }
    let len = count as usize;
    let mut seats = Vec::with_capacity(len.min(16));
    for _ in 0..len {
        let seat = ReceiptSeatKindV1::from_wire_tag(reader.u8()?)
            .ok_or_else(|| reader.reject("unknown receipt seat tag"))?;
        let engine_id = read_bounded_ident(reader)?;
        let engine_version = reader.u16()?;
        let engine_build_root = read_root(reader)?;
        let fuel = read_fuel(reader)?;
        let outcome = read_seat_outcome(reader)?;
        let replay_trace_root = read_opt_root(reader)?;
        let has_witness = reader.bool()?;
        let witness_attestation = if has_witness {
            let witness_id = read_bounded_ident(reader)?;
            let key_id = read_digest(reader)?;
            let attestation_digest = read_digest(reader)?;
            reader.charge_node()?;
            Some(WitnessAttestationV1 {
                witness_id,
                key_id,
                attestation_digest,
            })
        } else {
            None
        };
        reader.charge_node()?;
        seats.push(SeatEvidenceV1 {
            seat,
            engine_id,
            engine_version,
            engine_build_root,
            fuel,
            outcome,
            replay_trace_root,
            witness_attestation,
        });
    }
    Ok(seats)
}

fn write_consensus_status(writer: &mut CanonWriter, status: &ConsensusStatusV1) {
    match status {
        ConsensusStatusV1::AgreedAccepted => writer.u8(0),
        ConsensusStatusV1::AgreedRejected { reason } => {
            writer.u8(1);
            write_rejection(writer, *reason);
        }
        ConsensusStatusV1::Halted(halt) => {
            writer.u8(2);
            match halt {
                ConsensusHaltReasonV1::Disagreement(ConsensusDisagreementV1::AcceptVsReject {
                    accept_seat,
                    accept_engine_id,
                    reject_seat,
                    reject_engine_id,
                    reject_reason,
                }) => {
                    writer.u8(0);
                    writer.u8(accept_seat.wire_tag());
                    writer.str(accept_engine_id);
                    writer.u8(reject_seat.wire_tag());
                    writer.str(reject_engine_id);
                    write_rejection(writer, *reject_reason);
                }
                ConsensusHaltReasonV1::Disagreement(
                    ConsensusDisagreementV1::RejectionClassConflict {
                        left_seat,
                        left_engine_id,
                        left_reason,
                        right_seat,
                        right_engine_id,
                        right_reason,
                    },
                ) => {
                    writer.u8(1);
                    writer.u8(left_seat.wire_tag());
                    writer.str(left_engine_id);
                    write_rejection(writer, *left_reason);
                    writer.u8(right_seat.wire_tag());
                    writer.str(right_engine_id);
                    write_rejection(writer, *right_reason);
                }
                ConsensusHaltReasonV1::ExhaustionNotComparable {
                    seat,
                    engine_id,
                    kind,
                } => {
                    writer.u8(2);
                    writer.u8(seat.wire_tag());
                    writer.str(engine_id);
                    writer.u8(kind.wire_tag());
                }
                ConsensusHaltReasonV1::ResourceExhausted {
                    seat,
                    engine_id,
                    kind,
                    limit,
                    observed,
                } => {
                    writer.u8(3);
                    writer.u8(seat.wire_tag());
                    writer.str(engine_id);
                    writer.u8(kind.wire_tag());
                    writer.u64(*limit);
                    writer.u64(*observed);
                }
                ConsensusHaltReasonV1::SeatNoAnswer {
                    seat,
                    engine_id,
                    reason,
                } => {
                    writer.u8(4);
                    writer.u8(seat.wire_tag());
                    writer.str(engine_id);
                    writer.u8(reason.wire_tag());
                }
                ConsensusHaltReasonV1::MissingRequiredSeat { seat } => {
                    writer.u8(5);
                    writer.u8(seat.wire_tag());
                }
                ConsensusHaltReasonV1::NoAuthoritativeEngineSeat => {
                    writer.u8(6);
                }
            }
        }
    }
}

fn read_consensus_status(reader: &mut CanonReader<'_>) -> Result<ConsensusStatusV1, CanonError> {
    let status = match reader.u8()? {
        0 => ConsensusStatusV1::AgreedAccepted,
        1 => ConsensusStatusV1::AgreedRejected {
            reason: read_rejection(reader)?,
        },
        2 => {
            let halt = match reader.u8()? {
                0 => {
                    let accept_seat = ReceiptSeatKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown accept seat tag"))?;
                    let accept_engine_id = read_bounded_ident(reader)?;
                    let reject_seat = ReceiptSeatKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown reject seat tag"))?;
                    let reject_engine_id = read_bounded_ident(reader)?;
                    let reject_reason = read_rejection(reader)?;
                    ConsensusHaltReasonV1::Disagreement(ConsensusDisagreementV1::AcceptVsReject {
                        accept_seat,
                        accept_engine_id,
                        reject_seat,
                        reject_engine_id,
                        reject_reason,
                    })
                }
                1 => {
                    let left_seat = ReceiptSeatKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown left seat tag"))?;
                    let left_engine_id = read_bounded_ident(reader)?;
                    let left_reason = read_rejection(reader)?;
                    let right_seat = ReceiptSeatKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown right seat tag"))?;
                    let right_engine_id = read_bounded_ident(reader)?;
                    let right_reason = read_rejection(reader)?;
                    ConsensusHaltReasonV1::Disagreement(
                        ConsensusDisagreementV1::RejectionClassConflict {
                            left_seat,
                            left_engine_id,
                            left_reason,
                            right_seat,
                            right_engine_id,
                            right_reason,
                        },
                    )
                }
                2 => {
                    let seat = ReceiptSeatKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown halt seat tag"))?;
                    let engine_id = read_bounded_ident(reader)?;
                    let kind = SeatResourceKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown halt resource kind tag"))?;
                    ConsensusHaltReasonV1::ExhaustionNotComparable {
                        seat,
                        engine_id,
                        kind,
                    }
                }
                3 => {
                    let seat = ReceiptSeatKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown halt seat tag"))?;
                    let engine_id = read_bounded_ident(reader)?;
                    let kind = SeatResourceKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown halt resource kind tag"))?;
                    let limit = reader.u64()?;
                    let observed = reader.u64()?;
                    ConsensusHaltReasonV1::ResourceExhausted {
                        seat,
                        engine_id,
                        kind,
                        limit,
                        observed,
                    }
                }
                4 => {
                    let seat = ReceiptSeatKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown halt seat tag"))?;
                    let engine_id = read_bounded_ident(reader)?;
                    let reason = SeatNoAnswerReasonV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown halt no-answer tag"))?;
                    ConsensusHaltReasonV1::SeatNoAnswer {
                        seat,
                        engine_id,
                        reason,
                    }
                }
                5 => {
                    let seat = ReceiptSeatKindV1::from_wire_tag(reader.u8()?)
                        .ok_or_else(|| reader.reject("unknown missing seat tag"))?;
                    ConsensusHaltReasonV1::MissingRequiredSeat { seat }
                }
                6 => ConsensusHaltReasonV1::NoAuthoritativeEngineSeat,
                _ => return Err(reader.reject("unknown consensus halt tag")),
            };
            ConsensusStatusV1::Halted(halt)
        }
        _ => return Err(reader.reject("unknown consensus status tag")),
    };
    reader.charge_node()?;
    Ok(status)
}

fn write_operational(writer: &mut CanonWriter, op: &OperationalEnvelopeV1) {
    writer.str(&op.worker_id);
    writer.u64(op.duration_micros);
    writer.u64(op.peak_memory_bytes);
    writer.u16(op.thread_count);
}

fn read_operational(reader: &mut CanonReader<'_>) -> Result<OperationalEnvelopeV1, CanonError> {
    let worker_id = read_bounded_ident(reader)?;
    let duration_micros = reader.u64()?;
    let peak_memory_bytes = reader.u64()?;
    let thread_count = reader.u16()?;
    reader.charge_node()?;
    Ok(OperationalEnvelopeV1 {
        worker_id,
        duration_micros,
        peak_memory_bytes,
        thread_count,
    })
}
