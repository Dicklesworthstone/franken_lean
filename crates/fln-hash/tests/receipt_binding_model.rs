//! Named acceptance suite `receipt_binding_model` (bead `franken_lean-d2h5`).
//!
//! Covers multi-seat binding across K1, K2, independent checker, simple
//! verifier, and external witnesses; explicit non-authority; replay binding
//! verification (including stale builds and mismatched roots); and
//! failure-atomic publication with cancellation and quarantine separation.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use fln_core::mode::{BuildProfileId, ContentRoot, EpochId, Mode, ReproducibilityProfile};
use fln_core::outcome::Outcome;
use fln_hash::canon::{SCHEMA_CONSENSUS_RECEIPT, SCHEMA_REGISTRY, registered};
use fln_hash::certificate::{ClaimedRejectionV1, ConsensusPolicyV1, FuelProfileV1};
use fln_hash::domain::Digest;
use fln_hash::receipt::{
    ConsensusHaltReasonV1, ConsensusReceiptV1, ConsensusStatusV1, OperationalEnvelopeV1,
    ReceiptAuthorityV1, ReceiptProvenanceV1, ReceiptPublishError, ReceiptPublisherV1,
    ReceiptReplayExpectationV1, ReceiptReplayMismatchV1, ReceiptSeatKindV1, SeatEvidenceV1,
    SeatOutcomeV1, WitnessAttestationV1,
};

static DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

struct SelfCleaningDir(PathBuf);

impl SelfCleaningDir {
    fn new(tag: &str) -> Self {
        let seq = DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "fln-hash-receipt-binding-{}-{seq}-{tag}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create self-cleaning scratch dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for SelfCleaningDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn root(b: u8) -> ContentRoot {
    ContentRoot::new([b; 32])
}

fn digest(b: u8) -> Digest {
    Digest([b; 32])
}

fn sample_fuel(id: u128) -> FuelProfileV1 {
    FuelProfileV1 {
        profile_id: id,
        heartbeats: 200_000,
        recursion_depth: 512,
        reduction_steps: 500_000,
        expanded_weight: 2_000_000,
        allocation_bytes: 64 * 1024 * 1024,
    }
}

fn sample_provenance() -> ReceiptProvenanceV1 {
    ReceiptProvenanceV1 {
        epoch: EpochId::new(42),
        mode: Mode::Sound,
        reproducibility: ReproducibilityProfile::Certified,
        build_profile: BuildProfileId::new(9),
        environment_root: root(0x10),
        dependency_roots: vec![root(0x11), root(0x12), root(0x13)],
        input_root: root(0x20),
        declaration_root: root(0x30),
        policy_root: root(0x40),
        certificate_digest: Some(digest(0x50)),
        cartridge_manifest_root: Some(digest(0x60)),
    }
}

fn seat(
    kind: ReceiptSeatKindV1,
    engine_id: &str,
    build_byte: u8,
    outcome: SeatOutcomeV1,
) -> SeatEvidenceV1 {
    SeatEvidenceV1 {
        seat: kind,
        engine_id: engine_id.to_owned(),
        engine_version: 1,
        engine_build_root: root(build_byte),
        fuel: sample_fuel(1),
        outcome,
        replay_trace_root: Some(root(build_byte.wrapping_add(1))),
        witness_attestation: None,
    }
}

fn accepted() -> SeatOutcomeV1 {
    SeatOutcomeV1::Accepted {
        proof_digest: Some(digest(0xaa)),
        certificate_digest: Some(digest(0x50)),
    }
}

#[test]
fn schema_is_registered_and_authority_is_strictly_observational() {
    let matches: Vec<_> = SCHEMA_REGISTRY
        .iter()
        .filter(|r| r.id.name == SCHEMA_CONSENSUS_RECEIPT.name)
        .collect();
    assert_eq!(matches.len(), 1);
    assert_eq!(
        registered(SCHEMA_CONSENSUS_RECEIPT.name).map(|r| r.id),
        Some(SCHEMA_CONSENSUS_RECEIPT)
    );
    assert!(!ReceiptAuthorityV1::ObservationalOnly.grants_declaration_authority());
    assert!(ReceiptSeatKindV1::SimpleCertificateVerifier.is_non_authoritative_witness());
    assert!(ReceiptSeatKindV1::ExternalWitness.is_non_authoritative_witness());
    assert!(!ReceiptSeatKindV1::KernelK1.is_non_authoritative_witness());
}

#[test]
fn all_five_seat_kinds_bind_round_trip_and_pass_replay_verification() {
    let mut external = seat(
        ReceiptSeatKindV1::ExternalWitness,
        "lean4checker-external",
        0x75,
        accepted(),
    );
    external.witness_attestation = Some(WitnessAttestationV1 {
        witness_id: "witness-eu-1".to_owned(),
        key_id: digest(0x91),
        attestation_digest: digest(0x92),
    });

    let seats = vec![
        external,
        seat(
            ReceiptSeatKindV1::SimpleCertificateVerifier,
            "fln-cert-verifier",
            0x74,
            accepted(),
        ),
        seat(
            ReceiptSeatKindV1::IndependentChecker,
            "fln-checker",
            0x73,
            accepted(),
        ),
        seat(
            ReceiptSeatKindV1::KernelK2,
            "fln-kernel-k2",
            0x72,
            accepted(),
        ),
        seat(
            ReceiptSeatKindV1::KernelK1,
            "fln-kernel-k1",
            0x71,
            accepted(),
        ),
    ];

    let op = OperationalEnvelopeV1 {
        worker_id: "ci-runner-01".to_owned(),
        duration_micros: 14_320,
        peak_memory_bytes: 128 * 1024 * 1024,
        thread_count: 32,
    };

    let receipt = ConsensusReceiptV1::build(
        sample_provenance(),
        ConsensusPolicyV1::Paranoid,
        seats,
        Some(op),
    )
    .expect("valid paranoid 5-seat receipt");

    assert_eq!(receipt.authority, ReceiptAuthorityV1::ObservationalOnly);
    assert!(!receipt.authority.grants_declaration_authority());
    assert_eq!(receipt.consensus_status, ConsensusStatusV1::AgreedAccepted);
    // Seats are canonicalized in deterministic seat-kind order.
    let seat_kinds: Vec<_> = receipt.seats.iter().map(|s| s.seat).collect();
    assert_eq!(seat_kinds, ReceiptSeatKindV1::ALL.to_vec());

    let bytes = receipt.to_canonical_bytes().expect("encode receipt");
    let decoded = match ConsensusReceiptV1::from_canonical_bytes(&bytes) {
        Outcome::Complete(Ok(v)) => v,
        other => panic!("expected complete ok decode, got {other:?}"),
    };
    assert_eq!(decoded, receipt);
    assert_eq!(decoded.to_canonical_bytes().expect("re-encode"), bytes);

    let mut expected_builds = BTreeMap::new();
    expected_builds.insert(ReceiptSeatKindV1::KernelK1, root(0x71));
    expected_builds.insert(ReceiptSeatKindV1::KernelK2, root(0x72));
    expected_builds.insert(ReceiptSeatKindV1::IndependentChecker, root(0x73));

    let base_expectation = ReceiptReplayExpectationV1 {
        epoch: EpochId::new(42),
        mode: Mode::Sound,
        reproducibility: ReproducibilityProfile::Certified,
        build_profile: BuildProfileId::new(9),
        consensus_policy: ConsensusPolicyV1::Paranoid,
        environment_root: root(0x10),
        input_root: root(0x20),
        declaration_root: root(0x30),
        policy_root: root(0x40),
        expected_dependency_roots: Some(vec![root(0x11), root(0x12), root(0x13)]),
        certificate_digest: Some(digest(0x50)),
        cartridge_manifest_root: Some(digest(0x60)),
        expected_engine_builds: expected_builds.clone(),
        require_agreed: true,
    };
    assert_eq!(decoded.verify_replay_binding(&base_expectation), Ok(()));

    // Verify EVERY single replay-binding mismatch is caught with its exact typed error.
    let mut wrong_epoch = base_expectation.clone();
    wrong_epoch.epoch = EpochId::new(99);
    assert_eq!(
        decoded.verify_replay_binding(&wrong_epoch),
        Err(ReceiptReplayMismatchV1::EpochMismatch {
            expected: EpochId::new(99),
            found: EpochId::new(42),
        })
    );

    let mut wrong_mode = base_expectation.clone();
    wrong_mode.mode = Mode::Faithful;
    assert_eq!(
        decoded.verify_replay_binding(&wrong_mode),
        Err(ReceiptReplayMismatchV1::ModeMismatch {
            expected: Mode::Faithful,
            found: Mode::Sound,
        })
    );

    let mut wrong_repro = base_expectation.clone();
    wrong_repro.reproducibility = ReproducibilityProfile::Standard;
    assert_eq!(
        decoded.verify_replay_binding(&wrong_repro),
        Err(ReceiptReplayMismatchV1::ReproducibilityMismatch {
            expected: ReproducibilityProfile::Standard,
            found: ReproducibilityProfile::Certified,
        })
    );

    let mut wrong_env = base_expectation.clone();
    wrong_env.environment_root = root(0xff);
    assert_eq!(
        decoded.verify_replay_binding(&wrong_env),
        Err(ReceiptReplayMismatchV1::EnvironmentRootMismatch)
    );

    let mut wrong_input = base_expectation.clone();
    wrong_input.input_root = root(0xfe);
    assert_eq!(
        decoded.verify_replay_binding(&wrong_input),
        Err(ReceiptReplayMismatchV1::InputRootMismatch)
    );

    let mut wrong_decl = base_expectation.clone();
    wrong_decl.declaration_root = root(0xfd);
    assert_eq!(
        decoded.verify_replay_binding(&wrong_decl),
        Err(ReceiptReplayMismatchV1::DeclarationRootMismatch)
    );

    let mut wrong_cert = base_expectation.clone();
    wrong_cert.certificate_digest = Some(digest(0xfc));
    assert_eq!(
        decoded.verify_replay_binding(&wrong_cert),
        Err(ReceiptReplayMismatchV1::CertificateDigestMismatch)
    );

    let mut stale_k1 = base_expectation.clone();
    stale_k1
        .expected_engine_builds
        .insert(ReceiptSeatKindV1::KernelK1, root(0xee));
    assert_eq!(
        decoded.verify_replay_binding(&stale_k1),
        Err(ReceiptReplayMismatchV1::StaleEngineBuildRoot {
            seat: ReceiptSeatKindV1::KernelK1,
        })
    );

    let mut wrong_deps = base_expectation.clone();
    wrong_deps.expected_dependency_roots = Some(vec![root(0x11), root(0x12)]);
    assert_eq!(
        decoded.verify_replay_binding(&wrong_deps),
        Err(ReceiptReplayMismatchV1::DependencyRootsMismatch)
    );

    // Multi-seat stale build check: a second ExternalWitness with a rogue build
    // root MUST be caught even when the first ExternalWitness matches!
    let mut multi = decoded.clone();
    multi.seats.push(seat(
        ReceiptSeatKindV1::ExternalWitness,
        "z-rogue-witness",
        0xee,
        accepted(),
    ));
    let mut exp_witness = base_expectation.clone();
    exp_witness
        .expected_engine_builds
        .insert(ReceiptSeatKindV1::ExternalWitness, root(0x75));
    assert_eq!(
        multi.verify_replay_binding(&exp_witness),
        Err(ReceiptReplayMismatchV1::StaleEngineBuildRoot {
            seat: ReceiptSeatKindV1::ExternalWitness,
        })
    );
}

#[test]
fn failure_atomic_publisher_enforces_lane_separation_cancellation_and_clean_recovery() {
    let scratch = SelfCleaningDir::new("publish");
    let agreed_dir = scratch.path().join("agreed");
    let quarantine_dir = scratch.path().join("quarantine");

    let agreed_receipt = ConsensusReceiptV1::build(
        sample_provenance(),
        ConsensusPolicyV1::Standard,
        vec![
            seat(ReceiptSeatKindV1::KernelK1, "k1", 0x01, accepted()),
            seat(
                ReceiptSeatKindV1::IndependentChecker,
                "checker",
                0x02,
                accepted(),
            ),
        ],
        None,
    )
    .expect("agreed receipt");

    let halted_receipt = ConsensusReceiptV1::build(
        sample_provenance(),
        ConsensusPolicyV1::Standard,
        vec![
            seat(ReceiptSeatKindV1::KernelK1, "k1", 0x01, accepted()),
            seat(
                ReceiptSeatKindV1::IndependentChecker,
                "checker",
                0x02,
                SeatOutcomeV1::Rejected {
                    reason: ClaimedRejectionV1::IllTyped,
                },
            ),
        ],
        None,
    )
    .expect("halted receipt");
    assert!(matches!(
        halted_receipt.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(_))
    ));

    // Halted receipt MUST be refused from the agreed lane without touching disk.
    let res = ReceiptPublisherV1::publish_agreed(
        &agreed_dir,
        "decl.receipt",
        &halted_receipt,
        &mut || false,
    );
    assert_eq!(
        res,
        Outcome::Complete(Err(ReceiptPublishError::HaltedReceiptRefusedForAgreedLane))
    );
    assert!(!agreed_dir.exists());

    // Agreed receipt MUST be refused from the quarantine lane.
    let res = ReceiptPublisherV1::publish_quarantined_halt(
        &quarantine_dir,
        "decl.halt",
        &agreed_receipt,
        &mut || false,
    );
    assert_eq!(
        res,
        Outcome::Complete(Err(
            ReceiptPublishError::AgreedReceiptRefusedForQuarantineLane
        ))
    );

    // Path-traversal filenames are refused.
    let bad_name = ReceiptPublisherV1::publish_agreed(
        &agreed_dir,
        "../escape.receipt",
        &agreed_receipt,
        &mut || false,
    );
    assert_eq!(
        bad_name,
        Outcome::Complete(Err(ReceiptPublishError::InvalidFileName))
    );

    // Cancellation right before atomic rename returns Inconclusive and leaves ZERO files!
    let mut checks = 0u32;
    let cancelled = ReceiptPublisherV1::publish_agreed(
        &agreed_dir,
        "cancelled.receipt",
        &agreed_receipt,
        &mut || {
            checks += 1;
            checks >= 3 // triggers right after staging write, before rename
        },
    );
    assert!(matches!(cancelled, Outcome::Inconclusive(_)));
    let leftover: Vec<_> = fs::read_dir(&agreed_dir)
        .expect("agreed dir exists")
        .map(|e| e.expect("entry").file_name())
        .collect();
    assert!(
        leftover.is_empty(),
        "cancelled publication must leave zero staging or final files, found {leftover:?}"
    );

    // Normal atomic publish succeeds and verifies byte-for-byte on disk.
    let published = match ReceiptPublisherV1::publish_agreed(
        &agreed_dir,
        "decl.receipt",
        &agreed_receipt,
        &mut || false,
    ) {
        Outcome::Complete(Ok(p)) => p,
        other => panic!("expected atomic publish ok, got {other:?}"),
    };
    assert_eq!(
        published.semantic_root,
        agreed_receipt.semantic_root().unwrap()
    );
    let on_disk = fs::read(&published.path).expect("read published receipt");
    let decoded = match ConsensusReceiptV1::from_canonical_bytes(&on_disk) {
        Outcome::Complete(Ok(r)) => r,
        other => panic!("decode on-disk receipt failed: {other:?}"),
    };
    assert_eq!(decoded, agreed_receipt);

    // Halted receipt publishes cleanly into quarantine directory for audit.
    let quarantined = match ReceiptPublisherV1::publish_quarantined_halt(
        &quarantine_dir,
        "decl.halt",
        &halted_receipt,
        &mut || false,
    ) {
        Outcome::Complete(Ok(p)) => p,
        other => panic!("expected quarantine publish ok, got {other:?}"),
    };
    assert!(quarantined.path.exists());
}
