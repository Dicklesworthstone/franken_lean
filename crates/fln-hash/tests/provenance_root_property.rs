//! Named acceptance suite `provenance_root_property` (bead `franken_lean-d2h5`).
//!
//! Proves the semantic/operational separation and complete sensitivity of
//! receipt roots:
//! - Every single semantic provenance, policy, and seat field moves `semantic_root`.
//! - Operational metadata (worker id, duration, peak memory, thread count,
//!   presence/absence) NEVER moves `semantic_root` or `provenance_root`, while
//!   strictly moving `operational_root` and `publication_root`.
//! - Non-canonical ordering (unsorted dependency roots, duplicate dependency
//!   roots, unsorted or duplicate seats) is structurally refused.

#![forbid(unsafe_code)]

use fln_core::mode::{BuildProfileId, ContentRoot, EpochId, Mode, ReproducibilityProfile};
use fln_hash::certificate::{ConsensusPolicyV1, FuelProfileV1};
use fln_hash::domain::Digest;
use fln_hash::receipt::{
    ConsensusReceiptV1, ConsensusStatusV1, OperationalEnvelopeV1, ReceiptProvenanceV1,
    ReceiptRefusalV1, ReceiptRuleV1, ReceiptSeatKindV1, SeatEvidenceV1, SeatOutcomeV1,
    WitnessAttestationV1,
};

fn root(b: u8) -> ContentRoot {
    ContentRoot::new([b; 32])
}

fn digest(b: u8) -> Digest {
    Digest([b; 32])
}

fn base_fuel() -> FuelProfileV1 {
    FuelProfileV1 {
        profile_id: 7,
        heartbeats: 100_000,
        recursion_depth: 256,
        reduction_steps: 250_000,
        expanded_weight: 1_000_000,
        allocation_bytes: 32 * 1024 * 1024,
    }
}

fn base_receipt() -> ConsensusReceiptV1 {
    let prov = ReceiptProvenanceV1 {
        epoch: EpochId::new(10),
        mode: Mode::Sound,
        reproducibility: ReproducibilityProfile::Certified,
        build_profile: BuildProfileId::new(3),
        environment_root: root(0x10),
        dependency_roots: vec![root(0x11), root(0x12)],
        input_root: root(0x20),
        declaration_root: root(0x30),
        policy_root: root(0x40),
        certificate_digest: Some(digest(0x50)),
        cartridge_manifest_root: Some(digest(0x60)),
    };
    let seats = vec![
        SeatEvidenceV1 {
            seat: ReceiptSeatKindV1::KernelK1,
            engine_id: "fln-kernel-k1".to_owned(),
            engine_version: 1,
            engine_build_root: root(0x70),
            fuel: base_fuel(),
            outcome: SeatOutcomeV1::Accepted {
                proof_digest: Some(digest(0x80)),
                certificate_digest: Some(digest(0x50)),
            },
            replay_trace_root: Some(root(0x90)),
            witness_attestation: None,
        },
        SeatEvidenceV1 {
            seat: ReceiptSeatKindV1::IndependentChecker,
            engine_id: "fln-checker".to_owned(),
            engine_version: 2,
            engine_build_root: root(0x71),
            fuel: base_fuel(),
            outcome: SeatOutcomeV1::Accepted {
                proof_digest: Some(digest(0x80)),
                certificate_digest: Some(digest(0x50)),
            },
            replay_trace_root: None,
            witness_attestation: Some(WitnessAttestationV1 {
                witness_id: "w-1".to_owned(),
                key_id: digest(0xa0),
                attestation_digest: digest(0xa1),
            }),
        },
    ];
    let op = OperationalEnvelopeV1 {
        worker_id: "host-a".to_owned(),
        duration_micros: 1_000,
        peak_memory_bytes: 4_096,
        thread_count: 1,
    };
    ConsensusReceiptV1::build(prov, ConsensusPolicyV1::Standard, seats, Some(op))
        .expect("base receipt")
}

#[test]
fn operational_envelope_never_moves_semantic_or_provenance_root() {
    let base = base_receipt();
    let base_sem = base.semantic_root().expect("base semantic root");
    let base_prov = base.provenance_root().expect("base provenance root");
    let base_op = base.operational_root().expect("base op root").unwrap();
    let base_pub = base.publication_root().expect("base pub root");

    let variants = [
        base.without_operational(),
        {
            let mut r = base.clone();
            r.operational.as_mut().unwrap().worker_id = "host-b".to_owned();
            r
        },
        {
            let mut r = base.clone();
            r.operational.as_mut().unwrap().duration_micros = 999_999;
            r
        },
        {
            let mut r = base.clone();
            r.operational.as_mut().unwrap().peak_memory_bytes = 999_999_999;
            r
        },
        {
            let mut r = base.clone();
            r.operational.as_mut().unwrap().thread_count = 32;
            r
        },
    ];

    for (idx, variant) in variants.iter().enumerate() {
        assert_eq!(
            variant.semantic_root().unwrap(),
            base_sem,
            "variant {idx} moved semantic_root"
        );
        assert_eq!(
            variant.provenance_root().unwrap(),
            base_prov,
            "variant {idx} moved provenance_root"
        );
        assert_ne!(
            variant.operational_root().unwrap(),
            Some(base_op),
            "variant {idx} did not change operational_root"
        );
        assert_ne!(
            variant.publication_root().unwrap(),
            base_pub,
            "variant {idx} did not change publication_root"
        );
    }
}

#[test]
fn every_semantic_provenance_policy_and_seat_field_moves_semantic_root() {
    let base = base_receipt();
    let base_sem = base.semantic_root().unwrap();
    let base_prov = base.provenance_root().unwrap();

    // Provenance mutations must move BOTH provenance_root and semantic_root.
    type Mutator = (&'static str, fn(&mut ConsensusReceiptV1));
    let prov_mutators: &[Mutator] = &[
        ("epoch", |r| r.provenance.epoch = EpochId::new(11)),
        ("mode", |r| r.provenance.mode = Mode::Faithful),
        ("reproducibility", |r| {
            r.provenance.reproducibility = ReproducibilityProfile::Standard
        }),
        ("build_profile", |r| {
            r.provenance.build_profile = BuildProfileId::new(4)
        }),
        ("environment_root", |r| {
            r.provenance.environment_root = root(0xfe)
        }),
        ("dependency_roots", |r| {
            r.provenance.dependency_roots.push(root(0x13))
        }),
        ("input_root", |r| r.provenance.input_root = root(0xfd)),
        ("declaration_root", |r| {
            r.provenance.declaration_root = root(0xfc)
        }),
        ("policy_root", |r| r.provenance.policy_root = root(0xfb)),
        ("certificate_digest", |r| {
            r.provenance.certificate_digest = None
        }),
        ("cartridge_manifest_root", |r| {
            r.provenance.cartridge_manifest_root = Some(digest(0x61))
        }),
    ];

    for &(label, mutate) in prov_mutators {
        let mut r = base.clone();
        mutate(&mut r);
        assert_ne!(
            r.provenance_root().unwrap(),
            base_prov,
            "mutating {label} failed to move provenance_root"
        );
        assert_ne!(
            r.semantic_root().unwrap(),
            base_sem,
            "mutating {label} failed to move semantic_root"
        );
    }

    // Policy and seat mutations must move semantic_root while keeping provenance_root fixed.
    let seat_mutators: &[Mutator] = &[
        ("consensus_policy", |r| {
            r.consensus_policy = ConsensusPolicyV1::Release
        }),
        ("engine_id", |r| {
            r.seats[0].engine_id = "fln-kernel-k1-alt".to_owned()
        }),
        ("engine_version", |r| r.seats[0].engine_version = 2),
        ("engine_build_root", |r| {
            r.seats[0].engine_build_root = root(0xee)
        }),
        ("fuel_heartbeats", |r| r.seats[0].fuel.heartbeats += 1),
        ("replay_trace_root", |r| r.seats[0].replay_trace_root = None),
        ("witness_attestation", |r| {
            r.seats[1]
                .witness_attestation
                .as_mut()
                .unwrap()
                .attestation_digest = digest(0xa2)
        }),
    ];

    for &(label, mutate) in seat_mutators {
        let mut r = base.clone();
        mutate(&mut r);
        assert_eq!(
            r.provenance_root().unwrap(),
            base_prov,
            "mutating {label} unexpectedly moved provenance_root"
        );
        assert_ne!(
            r.semantic_root().unwrap(),
            base_sem,
            "mutating {label} failed to move semantic_root"
        );
    }
}

#[test]
fn non_canonical_ordering_and_duplicate_entries_are_refused() {
    let mut r = base_receipt();
    r.provenance.dependency_roots = vec![root(0x20), root(0x10)];
    assert_eq!(
        r.validate(),
        Err(ReceiptRefusalV1::InvalidStructure {
            rule: ReceiptRuleV1::DependencyRootsNotStrictlySorted,
            index: 1,
        })
    );

    let mut dup_dep = base_receipt();
    dup_dep.provenance.dependency_roots = vec![root(0x10), root(0x10)];
    assert_eq!(
        dup_dep.validate(),
        Err(ReceiptRefusalV1::InvalidStructure {
            rule: ReceiptRuleV1::DependencyRootsNotStrictlySorted,
            index: 1,
        })
    );

    // Duplicate (seat, engine_id) pair is refused.
    let base = base_receipt();
    let dup_seat = ConsensusReceiptV1::build(
        base.provenance.clone(),
        ConsensusPolicyV1::Standard,
        vec![base.seats[0].clone(), base.seats[0].clone()],
        None,
    );
    assert_eq!(
        dup_seat,
        Err(ReceiptRefusalV1::InvalidStructure {
            rule: ReceiptRuleV1::SeatsNotStrictlySorted,
            index: 1,
        })
    );

    // Zero thread count in operational metadata is refused.
    let mut zero_threads = base_receipt();
    zero_threads.operational.as_mut().unwrap().thread_count = 0;
    assert_eq!(
        zero_threads.validate(),
        Err(ReceiptRefusalV1::InvalidStructure {
            rule: ReceiptRuleV1::ZeroThreadCount,
            index: 0,
        })
    );

    // Unordered seats passed via `from_parts` are refused directly.
    let mut swapped = base.seats.clone();
    swapped.swap(0, 1);
    assert_eq!(
        ConsensusReceiptV1::from_parts(
            base.provenance,
            ConsensusPolicyV1::Standard,
            swapped,
            ConsensusStatusV1::AgreedAccepted,
            None,
        ),
        Err(ReceiptRefusalV1::InvalidStructure {
            rule: ReceiptRuleV1::SeatsNotStrictlySorted,
            index: 1,
        })
    );
}
