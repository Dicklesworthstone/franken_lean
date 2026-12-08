//! Named acceptance suite `receipt_tamper_fuzz` (bead `franken_lean-d2h5`).
//!
//! Adversarial codec, anti-forgery, truncation, bit-flip, version-rejection,
//! and decode-budget (FL-INV-07) testing over `ConsensusReceiptV1`.

#![forbid(unsafe_code)]

use fln_core::mode::{BuildProfileId, ContentRoot, EpochId, Mode, ReproducibilityProfile};
use fln_core::outcome::Outcome;
use fln_hash::canon::{DecodeBudget, SCHEMA_CONSENSUS_RECEIPT};
use fln_hash::certificate::{ClaimedRejectionV1, ConsensusPolicyV1, FuelProfileV1};
use fln_hash::domain::Digest;
use fln_hash::receipt::{
    ConsensusReceiptV1, ConsensusStatusV1, OperationalEnvelopeV1, ReceiptProvenanceV1,
    ReceiptRefusalV1, ReceiptRuleV1, ReceiptSeatKindV1, SeatEvidenceV1, SeatOutcomeV1,
};

fn root(b: u8) -> ContentRoot {
    ContentRoot::new([b; 32])
}

fn fuel() -> FuelProfileV1 {
    FuelProfileV1 {
        profile_id: 1,
        heartbeats: 1000,
        recursion_depth: 64,
        reduction_steps: 1000,
        expanded_weight: 2000,
        allocation_bytes: 1024 * 1024,
    }
}

fn sample_provenance() -> ReceiptProvenanceV1 {
    ReceiptProvenanceV1 {
        epoch: EpochId::new(1),
        mode: Mode::Sound,
        reproducibility: ReproducibilityProfile::Certified,
        build_profile: BuildProfileId::new(1),
        environment_root: root(1),
        dependency_roots: vec![root(2), root(3)],
        input_root: root(4),
        declaration_root: root(5),
        policy_root: root(6),
        certificate_digest: Some(Digest([7; 32])),
        cartridge_manifest_root: None,
    }
}

fn sample_receipt() -> ConsensusReceiptV1 {
    ConsensusReceiptV1::build(
        sample_provenance(),
        ConsensusPolicyV1::Standard,
        vec![
            SeatEvidenceV1 {
                seat: ReceiptSeatKindV1::KernelK1,
                engine_id: "k1".to_owned(),
                engine_version: 1,
                engine_build_root: root(0x11),
                fuel: fuel(),
                outcome: SeatOutcomeV1::Accepted {
                    proof_digest: Some(Digest([0x22; 32])),
                    certificate_digest: Some(Digest([7; 32])),
                },
                replay_trace_root: None,
                witness_attestation: None,
            },
            SeatEvidenceV1 {
                seat: ReceiptSeatKindV1::IndependentChecker,
                engine_id: "checker".to_owned(),
                engine_version: 1,
                engine_build_root: root(0x12),
                fuel: fuel(),
                outcome: SeatOutcomeV1::Accepted {
                    proof_digest: Some(Digest([0x22; 32])),
                    certificate_digest: Some(Digest([7; 32])),
                },
                replay_trace_root: None,
                witness_attestation: None,
            },
        ],
        Some(OperationalEnvelopeV1 {
            worker_id: "fuzz-worker".to_owned(),
            duration_micros: 500,
            peak_memory_bytes: 65_536,
            thread_count: 4,
        }),
    )
    .expect("sample receipt")
}

#[test]
fn forged_consensus_status_on_wire_or_in_memory_is_refused() {
    let prov = sample_provenance();
    let seats = vec![
        SeatEvidenceV1 {
            seat: ReceiptSeatKindV1::KernelK1,
            engine_id: "k1".to_owned(),
            engine_version: 1,
            engine_build_root: root(0x11),
            fuel: fuel(),
            outcome: SeatOutcomeV1::Accepted {
                proof_digest: None,
                certificate_digest: None,
            },
            replay_trace_root: None,
            witness_attestation: None,
        },
        SeatEvidenceV1 {
            seat: ReceiptSeatKindV1::IndependentChecker,
            engine_id: "checker".to_owned(),
            engine_version: 1,
            engine_build_root: root(0x12),
            fuel: fuel(),
            outcome: SeatOutcomeV1::Rejected {
                reason: ClaimedRejectionV1::IllTyped,
            },
            replay_trace_root: None,
            witness_attestation: None,
        },
    ];

    // Forged in-memory claim of AgreedAccepted over disagreeing seats MUST fail!
    let forged = ConsensusReceiptV1::from_parts(
        prov,
        ConsensusPolicyV1::Standard,
        seats,
        ConsensusStatusV1::AgreedAccepted,
        None,
    );
    assert_eq!(
        forged,
        Err(ReceiptRefusalV1::InvalidStructure {
            rule: ReceiptRuleV1::ConsensusStatusMismatch,
            index: 0,
        })
    );

    // Wire-level forgery: encode a receipt without operational metadata; its last 2 bytes are
    // `[consensus_status = 0 (AgreedAccepted), has_operational = 0]`.
    let no_op = sample_receipt().without_operational();
    let mut wire = no_op.to_canonical_bytes().unwrap();
    let n = wire.len();
    assert_eq!(wire[n - 2], 0, "expected AgreedAccepted tag");
    assert_eq!(wire[n - 1], 0, "expected has_operational = false");
    // Forge consensus status to AgreedRejected(IllTyped): replace tag 0 with [1, 0].
    wire.splice(n - 2..n - 1, [1u8, 0u8]);
    let decoded = ConsensusReceiptV1::from_canonical_bytes(&wire);
    assert_eq!(
        decoded,
        Outcome::Complete(Err(ReceiptRefusalV1::InvalidStructure {
            rule: ReceiptRuleV1::ConsensusStatusMismatch,
            index: 0,
        }))
    );
}

#[test]
fn unknown_schema_name_and_version_are_refused() {
    let valid = sample_receipt().to_canonical_bytes().unwrap();
    let version_offset = 8 + SCHEMA_CONSENSUS_RECEIPT.name.len();
    assert_eq!(
        u16::from_le_bytes([valid[version_offset], valid[version_offset + 1]]),
        SCHEMA_CONSENSUS_RECEIPT.version
    );

    for bad_ver in [0u16, 2, 7, u16::MAX] {
        let mut mutated = valid.clone();
        mutated[version_offset..version_offset + 2].copy_from_slice(&bad_ver.to_le_bytes());
        assert_eq!(
            ConsensusReceiptV1::from_canonical_bytes(&mutated),
            Outcome::Complete(Err(ReceiptRefusalV1::UnsupportedVersion { seen: bad_ver }))
        );
    }

    let mut wrong_name = valid.clone();
    wrong_name[8] ^= 0x01;
    assert_eq!(
        ConsensusReceiptV1::from_canonical_bytes(&wrong_name),
        Outcome::Complete(Err(ReceiptRefusalV1::SchemaNameMismatch))
    );
}

#[test]
fn every_truncation_trailing_byte_and_byte_mutation_never_panics_and_catches_tamper() {
    let valid = sample_receipt().to_canonical_bytes().unwrap();

    // Every strict prefix is rejected cleanly as Malformed (never panics).
    for prefix_len in 0..valid.len() {
        let res = ConsensusReceiptV1::from_canonical_bytes(&valid[..prefix_len]);
        assert!(
            matches!(res, Outcome::Complete(Err(_))),
            "truncated prefix of length {prefix_len} must be refused, got {res:?}"
        );
    }

    // Trailing garbage byte is refused cleanly.
    let mut trailing = valid.clone();
    trailing.push(0x00);
    assert!(matches!(
        ConsensusReceiptV1::from_canonical_bytes(&trailing),
        Outcome::Complete(Err(ReceiptRefusalV1::Malformed(_)))
    ));

    // Systematic single-byte mutation across every offset: either rejected, or
    // if it happened to land inside an arbitrary digest/counter field, the
    // decoded receipt's publication_root MUST differ from the original!
    let orig_pub = sample_receipt().publication_root().unwrap();
    for i in 0..valid.len() {
        let mut mutated = valid.clone();
        mutated[i] ^= 0x80;
        match ConsensusReceiptV1::from_canonical_bytes(&mutated) {
            Outcome::Complete(Err(_)) => {}
            Outcome::Complete(Ok(r)) => {
                assert_ne!(
                    r.publication_root().unwrap(),
                    orig_pub,
                    "byte flip at offset {i} decoded without changing publication_root!"
                );
            }
            Outcome::Inconclusive(_) | Outcome::InternalFault(_) => {
                panic!("unexpected non-complete outcome under unlimited budget at offset {i}");
            }
        }
    }

    // Deterministic pseudo-random fuzz corpus (512 inputs): zero panics, never Ok.
    let mut rng = 0x9e37_79b9_7f4a_7c15u64;
    for case in 0..512usize {
        let len = (case * 17) % 300;
        let mut buf = Vec::with_capacity(len);
        for _ in 0..len {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            buf.push((rng & 0xff) as u8);
        }
        let outcome = ConsensusReceiptV1::from_canonical_bytes(&buf);
        assert!(
            matches!(outcome, Outcome::Complete(Err(_))),
            "random fuzz buffer {case} unexpectedly decoded as valid receipt"
        );
    }
}

#[test]
fn tight_decode_budget_returns_inconclusive_under_fl_inv_07() {
    let valid = sample_receipt().to_canonical_bytes().unwrap();

    // Tight byte budget stops with Inconclusive (not Complete(Err)).
    let small_bytes = DecodeBudget::new((valid.len() / 2) as u64, u64::MAX);
    assert!(matches!(
        ConsensusReceiptV1::from_canonical_bytes_budgeted(&valid, small_bytes),
        Outcome::Inconclusive(_)
    ));

    // Tight node budget stops with Inconclusive (not Complete(Err)).
    let small_nodes = DecodeBudget::new(u64::MAX, 3);
    assert!(matches!(
        ConsensusReceiptV1::from_canonical_bytes_budgeted(&valid, small_nodes),
        Outcome::Inconclusive(_)
    ));
}
