//! Named acceptance suite `consensus_disagreement_matrix` (bead `franken_lean-d2h5`).
//!
//! Proves Bet B3 and FL-INV-07 across every seat/outcome/policy combination:
//! - Disagreement halts and is NEVER outvoted (even 50 agreeing seats vs 1 dissenter).
//! - Disagreement strictly dominates exhaustion, non-answers, and missing seats.
//! - Comparable and incomparable exhaustions both halt (and stay cleanly typed).
//! - Non-answers and missing required seats always halt.
//! - Witnesses and simple verifiers alone can NEVER produce `AgreedAccepted`.
//! - Parallel seat collection across {1, 8, 32} threads is bit-for-bit identical (FL-INV-01).

#![forbid(unsafe_code)]

use std::thread;

use fln_core::mode::{BuildProfileId, ContentRoot, EpochId, Mode, ReproducibilityProfile};
use fln_hash::certificate::{ClaimedRejectionV1, ConsensusPolicyV1, FuelProfileV1};
use fln_hash::domain::Digest;
use fln_hash::receipt::{
    ConsensusDisagreementV1, ConsensusHaltReasonV1, ConsensusReceiptV1, ConsensusStatusV1,
    ReceiptProvenanceV1, ReceiptSeatKindV1, SeatEvidenceV1, SeatNoAnswerReasonV1, SeatOutcomeV1,
    SeatResourceKindV1, WitnessAttestationV1, evaluate_consensus,
};

fn root(b: u8) -> ContentRoot {
    ContentRoot::new([b; 32])
}

fn fuel() -> FuelProfileV1 {
    FuelProfileV1 {
        profile_id: 1,
        heartbeats: 100_000,
        recursion_depth: 256,
        reduction_steps: 250_000,
        expanded_weight: 1_000_000,
        allocation_bytes: 16 * 1024 * 1024,
    }
}

fn prov() -> ReceiptProvenanceV1 {
    ReceiptProvenanceV1 {
        epoch: EpochId::new(1),
        mode: Mode::Sound,
        reproducibility: ReproducibilityProfile::Standard,
        build_profile: BuildProfileId::new(1),
        environment_root: root(1),
        dependency_roots: vec![root(2)],
        input_root: root(3),
        declaration_root: root(4),
        policy_root: root(5),
        certificate_digest: None,
        cartridge_manifest_root: None,
    }
}

fn make_seat(kind: ReceiptSeatKindV1, id: &str, outcome: SeatOutcomeV1) -> SeatEvidenceV1 {
    SeatEvidenceV1 {
        seat: kind,
        engine_id: id.to_owned(),
        engine_version: 1,
        engine_build_root: root(9),
        fuel: fuel(),
        outcome,
        replay_trace_root: None,
        witness_attestation: None,
    }
}

fn acc() -> SeatOutcomeV1 {
    SeatOutcomeV1::Accepted {
        proof_digest: Some(Digest([0x55; 32])),
        certificate_digest: None,
    }
}

fn rej(reason: ClaimedRejectionV1) -> SeatOutcomeV1 {
    SeatOutcomeV1::Rejected { reason }
}

#[test]
fn fifty_agreeing_seats_never_outvote_one_dissenter() {
    let mut seats = vec![
        make_seat(ReceiptSeatKindV1::KernelK1, "k1", acc()),
        make_seat(ReceiptSeatKindV1::KernelK2, "k2", acc()),
        make_seat(ReceiptSeatKindV1::IndependentChecker, "checker", acc()),
        make_seat(
            ReceiptSeatKindV1::SimpleCertificateVerifier,
            "simple-v",
            acc(),
        ),
    ];
    for i in 0..46 {
        let mut w = make_seat(
            ReceiptSeatKindV1::ExternalWitness,
            &format!("witness-{i:02}"),
            acc(),
        );
        w.witness_attestation = Some(WitnessAttestationV1 {
            witness_id: format!("w-{i:02}"),
            key_id: Digest([i as u8; 32]),
            attestation_digest: Digest([0xaa; 32]),
        });
        seats.push(w);
    }
    // Add ONE dissenting external witness.
    seats.push(make_seat(
        ReceiptSeatKindV1::ExternalWitness,
        "witness-99-dissenter",
        rej(ClaimedRejectionV1::UniverseViolation),
    ));

    for policy in [
        ConsensusPolicyV1::Standard,
        ConsensusPolicyV1::Release,
        ConsensusPolicyV1::Paranoid,
        ConsensusPolicyV1::CompatibilityBenchmark,
    ] {
        let receipt = ConsensusReceiptV1::build(prov(), policy, seats.clone(), None)
            .expect("halted receipt builds cleanly");
        assert!(receipt.consensus_status.is_halted());
        assert_eq!(
            receipt.consensus_status,
            ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(
                ConsensusDisagreementV1::AcceptVsReject {
                    accept_seat: ReceiptSeatKindV1::KernelK1,
                    accept_engine_id: "k1".to_owned(),
                    reject_seat: ReceiptSeatKindV1::ExternalWitness,
                    reject_engine_id: "witness-99-dissenter".to_owned(),
                    reject_reason: ClaimedRejectionV1::UniverseViolation,
                }
            ))
        );
    }
}

#[test]
fn disagreement_dominates_exhaustion_no_answer_and_missing_required_seats() {
    // Even if K2 is missing (required by Paranoid), simple verifier is NoAnswer,
    // and an external witness hit incomparable exhaustion, the K1 vs Checker
    // disagreement MUST still surface as Disagreement (never masked by noise!).
    let seats = vec![
        make_seat(ReceiptSeatKindV1::KernelK1, "k1", acc()),
        make_seat(
            ReceiptSeatKindV1::IndependentChecker,
            "checker",
            rej(ClaimedRejectionV1::PositivityViolation),
        ),
        make_seat(
            ReceiptSeatKindV1::SimpleCertificateVerifier,
            "verifier",
            SeatOutcomeV1::NoAnswer {
                reason: SeatNoAnswerReasonV1::Cancelled,
            },
        ),
        make_seat(
            ReceiptSeatKindV1::ExternalWitness,
            "ext",
            SeatOutcomeV1::Exhausted {
                kind: SeatResourceKindV1::Heartbeats,
                limit: 100,
                observed: 101,
                bound_comparable: false,
            },
        ),
    ];

    let status = evaluate_consensus(ConsensusPolicyV1::Paranoid, &seats);
    assert!(matches!(
        status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(
            ConsensusDisagreementV1::AcceptVsReject {
                reject_reason: ClaimedRejectionV1::PositivityViolation,
                ..
            }
        ))
    ));
}

#[test]
fn rejection_class_conflict_halts_while_unanimous_rejection_agrees() {
    let agreed_rej = ConsensusReceiptV1::build(
        prov(),
        ConsensusPolicyV1::Standard,
        vec![
            make_seat(
                ReceiptSeatKindV1::KernelK1,
                "k1",
                rej(ClaimedRejectionV1::IllTyped),
            ),
            make_seat(
                ReceiptSeatKindV1::IndependentChecker,
                "checker",
                rej(ClaimedRejectionV1::IllTyped),
            ),
        ],
        None,
    )
    .expect("agreed rejected");
    assert_eq!(
        agreed_rej.consensus_status,
        ConsensusStatusV1::AgreedRejected {
            reason: ClaimedRejectionV1::IllTyped,
        }
    );
    assert!(agreed_rej.consensus_status.is_agreed());

    let conflict = ConsensusReceiptV1::build(
        prov(),
        ConsensusPolicyV1::Standard,
        vec![
            make_seat(
                ReceiptSeatKindV1::KernelK1,
                "k1",
                rej(ClaimedRejectionV1::IllTyped),
            ),
            make_seat(
                ReceiptSeatKindV1::IndependentChecker,
                "checker",
                rej(ClaimedRejectionV1::DefinitionalMismatch),
            ),
        ],
        None,
    )
    .expect("rejection conflict");
    assert_eq!(
        conflict.consensus_status,
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::Disagreement(
            ConsensusDisagreementV1::RejectionClassConflict {
                left_seat: ReceiptSeatKindV1::KernelK1,
                left_engine_id: "k1".to_owned(),
                left_reason: ClaimedRejectionV1::IllTyped,
                right_seat: ReceiptSeatKindV1::IndependentChecker,
                right_engine_id: "checker".to_owned(),
                right_reason: ClaimedRejectionV1::DefinitionalMismatch,
            }
        ))
    );
}

#[test]
fn exhaustion_and_no_answer_always_halt_under_fl_inv_07() {
    for &kind in &SeatResourceKindV1::ALL {
        let incomparable = evaluate_consensus(
            ConsensusPolicyV1::Standard,
            &[
                make_seat(ReceiptSeatKindV1::KernelK1, "k1", acc()),
                make_seat(
                    ReceiptSeatKindV1::IndependentChecker,
                    "checker",
                    SeatOutcomeV1::Exhausted {
                        kind,
                        limit: 500,
                        observed: 501,
                        bound_comparable: false,
                    },
                ),
            ],
        );
        match incomparable {
            ConsensusStatusV1::Halted(
                ref h @ ConsensusHaltReasonV1::ExhaustionNotComparable {
                    seat,
                    kind: seen_kind,
                    ..
                },
            ) => {
                assert_eq!(seat, ReceiptSeatKindV1::IndependentChecker);
                assert_eq!(seen_kind, kind);
                assert!(!h.is_purely_resource());
            }
            other => panic!("expected ExhaustionNotComparable, got {other:?}"),
        }

        let comparable = evaluate_consensus(
            ConsensusPolicyV1::Standard,
            &[
                make_seat(ReceiptSeatKindV1::KernelK1, "k1", acc()),
                make_seat(
                    ReceiptSeatKindV1::IndependentChecker,
                    "checker",
                    SeatOutcomeV1::Exhausted {
                        kind,
                        limit: 500,
                        observed: 501,
                        bound_comparable: true,
                    },
                ),
            ],
        );
        match comparable {
            ConsensusStatusV1::Halted(
                ref h @ ConsensusHaltReasonV1::ResourceExhausted {
                    seat,
                    kind: seen_kind,
                    limit,
                    observed,
                    ..
                },
            ) => {
                assert_eq!(seat, ReceiptSeatKindV1::IndependentChecker);
                assert_eq!(seen_kind, kind);
                assert_eq!(limit, 500);
                assert_eq!(observed, 501);
                assert!(h.is_purely_resource());
            }
            other => panic!("expected ResourceExhausted, got {other:?}"),
        }
    }

    for &reason in &SeatNoAnswerReasonV1::ALL {
        let status = evaluate_consensus(
            ConsensusPolicyV1::Standard,
            &[
                make_seat(ReceiptSeatKindV1::KernelK1, "k1", acc()),
                make_seat(
                    ReceiptSeatKindV1::IndependentChecker,
                    "checker",
                    SeatOutcomeV1::NoAnswer { reason },
                ),
            ],
        );
        assert_eq!(
            status,
            ConsensusStatusV1::Halted(ConsensusHaltReasonV1::SeatNoAnswer {
                seat: ReceiptSeatKindV1::IndependentChecker,
                engine_id: "checker".to_owned(),
                reason,
            })
        );
    }
}

#[test]
fn witnesses_and_verifiers_alone_cannot_form_consensus_under_any_policy() {
    let witness_only = vec![
        make_seat(ReceiptSeatKindV1::SimpleCertificateVerifier, "sv", acc()),
        make_seat(ReceiptSeatKindV1::ExternalWitness, "w1", acc()),
        make_seat(ReceiptSeatKindV1::ExternalWitness, "w2", acc()),
    ];
    for policy in [
        ConsensusPolicyV1::Standard,
        ConsensusPolicyV1::Release,
        ConsensusPolicyV1::Paranoid,
        ConsensusPolicyV1::CompatibilityBenchmark,
    ] {
        let status = evaluate_consensus(policy, &witness_only);
        assert_eq!(
            status,
            ConsensusStatusV1::Halted(ConsensusHaltReasonV1::MissingRequiredSeat {
                seat: ReceiptSeatKindV1::KernelK1,
            })
        );
    }

    // Standard requires IndependentChecker in addition to K1.
    assert_eq!(
        evaluate_consensus(
            ConsensusPolicyV1::Standard,
            &[make_seat(ReceiptSeatKindV1::KernelK1, "k1", acc())],
        ),
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::MissingRequiredSeat {
            seat: ReceiptSeatKindV1::IndependentChecker,
        })
    );

    // Paranoid requires K1, K2, IndependentChecker, SimpleCertificateVerifier.
    assert_eq!(
        evaluate_consensus(
            ConsensusPolicyV1::Paranoid,
            &[
                make_seat(ReceiptSeatKindV1::KernelK1, "k1", acc()),
                make_seat(ReceiptSeatKindV1::IndependentChecker, "checker", acc()),
            ],
        ),
        ConsensusStatusV1::Halted(ConsensusHaltReasonV1::MissingRequiredSeat {
            seat: ReceiptSeatKindV1::KernelK2,
        })
    );
}

#[test]
fn parallel_seat_collection_across_1_8_32_threads_is_byte_identical() {
    let base_seats = vec![
        make_seat(ReceiptSeatKindV1::KernelK1, "k1", acc()),
        make_seat(ReceiptSeatKindV1::KernelK2, "k2", acc()),
        make_seat(ReceiptSeatKindV1::IndependentChecker, "checker", acc()),
        make_seat(ReceiptSeatKindV1::SimpleCertificateVerifier, "sv", acc()),
        make_seat(ReceiptSeatKindV1::ExternalWitness, "w-alpha", acc()),
        make_seat(ReceiptSeatKindV1::ExternalWitness, "w-beta", acc()),
    ];
    let baseline = ConsensusReceiptV1::build(
        prov(),
        ConsensusPolicyV1::Paranoid,
        base_seats.clone(),
        None,
    )
    .expect("baseline");
    let baseline_bytes = baseline.to_canonical_bytes().expect("baseline bytes");
    let baseline_root = baseline.semantic_root().expect("baseline root");

    for threads in [1usize, 8, 32] {
        let mut handles = Vec::with_capacity(threads);
        for tid in 0..threads {
            let mut permuted = base_seats.clone();
            let rot = tid % permuted.len();
            permuted.rotate_left(rot);
            if tid % 2 == 1 {
                permuted.reverse();
            }
            handles.push(thread::spawn(move || {
                let r =
                    ConsensusReceiptV1::build(prov(), ConsensusPolicyV1::Paranoid, permuted, None)
                        .expect("thread receipt");
                (
                    r.to_canonical_bytes().expect("bytes"),
                    r.semantic_root().expect("root"),
                )
            }));
        }
        for handle in handles {
            let (bytes, sem_root) = handle.join().expect("thread join");
            assert_eq!(
                bytes, baseline_bytes,
                "FL-INV-01 violation at {threads} threads"
            );
            assert_eq!(
                sem_root, baseline_root,
                "FL-INV-01 semantic_root violation at {threads} threads"
            );
        }
    }
}
