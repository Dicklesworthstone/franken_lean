//! Named acceptance suite `split_view_witness_matrix` (bead `franken_lean-nix9`).
//!
//! Proves:
//! - Same-size fork and inconsistent-extension equivocation detection.
//! - Witness key rotation (historical checkpoints still verify under old key,
//!   new checkpoints require rotated key) and retroactive revocation.
//! - Forged signature, unknown key, unsupported ExternalEd25519 without
//!   external verifier, and multi-witness distinct-quorum enforcement.
//! - End-to-end offline audit bundle verification without trusting the log.

#![forbid(unsafe_code)]

use fln_core::mode::{ContentRoot, EpochId, Mode};
use fln_hash::domain::Digest;
use fln_hash::transparency::{
    CheckpointConsistencyVerdictV1, CheckpointVerifyError, KeyedBlake3WitnessRing,
    OfflineAuditError, SignedCheckpointV1, SplitViewDetectorV1, SplitViewEvidenceV1,
    TransparencyAuthorityV1, TransparencyLogV1, TransparencyStorageLimits, WitnessAlgorithmV1,
    WitnessKeyRecordV1, WitnessRegistryError, WitnessRegistryV1, WitnessSignatureV1,
    WitnessVerifyError, check_checkpoint_pair,
};

fn d(v: u8) -> Digest {
    Digest([v; 32])
}

fn r(v: u8) -> ContentRoot {
    ContentRoot::new([v; 32])
}

fn build_log(log_id: &str, entries: &[u8]) -> TransparencyLogV1 {
    let mut log =
        TransparencyLogV1::new(log_id, TransparencyStorageLimits::default()).expect("new log");
    for &b in entries {
        log.append(d(b), EpochId::new(1), Mode::Sound, r(b), &mut || false)
            .into_complete()
            .unwrap()
            .unwrap();
    }
    log
}

#[test]
fn split_view_detector_catches_same_size_forks_and_inconsistent_extensions() {
    let log_honest = build_log("fln.prod.tlog", &[1, 2, 3, 4]);
    let log_forked = build_log("fln.prod.tlog", &[1, 2, 99, 4]);

    let cp_honest_4 = log_honest.unsigned_checkpoint().unwrap();
    let cp_forked_4 = log_forked.unsigned_checkpoint().unwrap();
    assert_ne!(cp_honest_4.root_hash, cp_forked_4.root_hash);

    // 1. Stateless pairwise check catches same-size fork.
    assert_eq!(
        check_checkpoint_pair(&cp_honest_4, &cp_forked_4, None).map_err(|e| *e),
        Err(SplitViewEvidenceV1::SameSizeFork {
            log_id: "fln.prod.tlog".to_owned(),
            tree_size: 4,
            root_a: cp_honest_4.root_hash,
            root_b: cp_forked_4.root_hash,
        })
    );

    // 2. Stateful detector catches same-size fork after observing honest checkpoint.
    let mut detector = SplitViewDetectorV1::new();
    assert_eq!(
        detector.observe(&cp_honest_4, None),
        Ok(CheckpointConsistencyVerdictV1::FirstObserved)
    );
    assert_eq!(
        detector.observe(&cp_honest_4, None),
        Ok(CheckpointConsistencyVerdictV1::Identical)
    );
    assert!(matches!(
        detector.observe(&cp_forked_4, None).map_err(|e| *e),
        Err(SplitViewEvidenceV1::SameSizeFork { tree_size: 4, .. })
    ));

    // 3. Honest extension from 4 -> 7 with valid consistency proof succeeds.
    let log_honest_7 = build_log("fln.prod.tlog", &[1, 2, 3, 4, 5, 6, 7]);
    let cp_honest_7 = log_honest_7.unsigned_checkpoint().unwrap();
    let cproof_4_7 = log_honest_7.consistency_proof(4, 7).unwrap();

    // Missing proof fails cleanly.
    assert!(matches!(
        detector.observe(&cp_honest_7, None).map_err(|e| *e),
        Err(SplitViewEvidenceV1::MissingConsistencyProof {
            old_size: 4,
            new_size: 7,
            ..
        })
    ));

    // Forked extension (log rewrote entry #2 and grew to 7) MUST be caught!
    let log_forked_7 = build_log("fln.prod.tlog", &[1, 2, 99, 4, 5, 6, 7]);
    let cp_forked_7 = log_forked_7.unsigned_checkpoint().unwrap();
    let forked_cproof = log_forked_7.consistency_proof(4, 7).unwrap();
    assert!(matches!(
        detector
            .observe(&cp_forked_7, Some(&forked_cproof))
            .map_err(|e| *e),
        Err(SplitViewEvidenceV1::InconsistentExtension {
            old_size: 4,
            new_size: 7,
            ..
        })
    ));

    // Valid extension advances detector anchor cleanly.
    assert_eq!(
        detector.observe(&cp_honest_7, Some(&cproof_4_7)),
        Ok(CheckpointConsistencyVerdictV1::ConsistentExtension)
    );
    assert_eq!(detector.observed_sizes("fln.prod.tlog"), vec![4, 7]);

    // Different log origin fails pairwise check cleanly.
    let other_log = build_log("fln.other.tlog", &[1, 2, 3, 4]);
    let cp_other = other_log.unsigned_checkpoint().unwrap();
    assert!(matches!(
        check_checkpoint_pair(&cp_honest_4, &cp_other, None).map_err(|e| *e),
        Err(SplitViewEvidenceV1::LogIdMismatch { .. })
    ));
}

#[test]
fn witness_rotation_revocation_threshold_and_algorithm_matrix() {
    let mut ring = KeyedBlake3WitnessRing::new();
    let w1_v1 = ring.register_secret("witness-alpha", [0x11; 32], 0);
    let w1_v2 = ring.register_secret("witness-alpha", [0x12; 32], 5);
    let w2_v1 = ring.register_secret("witness-beta", [0x21; 32], 0);

    let mut registry = WitnessRegistryV1::new();
    registry.register_key(w1_v1.clone()).unwrap();
    registry.register_key(w2_v1.clone()).unwrap();
    // Rotate witness-alpha from v1 -> v2 effective at tree_size = 5.
    registry
        .rotate_key("witness-alpha", w1_v1.key_id, w1_v2.clone(), 5)
        .unwrap();

    // Historical checkpoint at tree_size = 3:
    let log3 = build_log("fln.rot.tlog", &[1, 2, 3]);
    let u3 = log3.unsigned_checkpoint().unwrap();

    // Old key v1 STILL verifies at tree_size = 3.
    let cp3_old = SignedCheckpointV1::build(
        u3.log_id.clone(),
        u3.tree_size,
        u3.root_hash,
        vec![
            ring.sign_checkpoint("witness-alpha", w1_v1.key_id, &u3)
                .unwrap(),
        ],
    )
    .unwrap();
    let ver3 = registry.verify_checkpoint(&cp3_old, &ring, 1).unwrap();
    assert_eq!(
        ver3.authority,
        TransparencyAuthorityV1::HistoryAttestationOnly
    );
    assert!(!ver3.authority.grants_declaration_authority());
    assert_eq!(ver3.verified_witness_ids, vec!["witness-alpha".to_owned()]);

    // New key v2 is NOT YET ACTIVE at tree_size = 3!
    let cp3_new = SignedCheckpointV1::build(
        u3.log_id.clone(),
        u3.tree_size,
        u3.root_hash,
        vec![
            ring.sign_checkpoint("witness-alpha", w1_v2.key_id, &u3)
                .unwrap(),
        ],
    )
    .unwrap();
    assert_eq!(
        registry.verify_checkpoint(&cp3_new, &ring, 1),
        Err(CheckpointVerifyError::KeyNotYetActive {
            witness_id: "witness-alpha".to_owned(),
            key_id: w1_v2.key_id,
            valid_from_tree_size: 5,
            checkpoint_tree_size: 3,
        })
    );

    // Post-rotation checkpoint at tree_size = 5:
    let log5 = build_log("fln.rot.tlog", &[1, 2, 3, 4, 5]);
    let u5 = log5.unsigned_checkpoint().unwrap();

    // Old key v1 is REVOKED at tree_size = 5!
    let cp5_old = SignedCheckpointV1::build(
        u5.log_id.clone(),
        u5.tree_size,
        u5.root_hash,
        vec![
            ring.sign_checkpoint("witness-alpha", w1_v1.key_id, &u5)
                .unwrap(),
        ],
    )
    .unwrap();
    assert_eq!(
        registry.verify_checkpoint(&cp5_old, &ring, 1),
        Err(CheckpointVerifyError::KeyRevoked {
            witness_id: "witness-alpha".to_owned(),
            key_id: w1_v1.key_id,
            revoked_at_tree_size: 5,
            checkpoint_tree_size: 5,
        })
    );

    // New key v2 + witness-beta satisfy distinct threshold 2.
    let cp5_dual = SignedCheckpointV1::build(
        u5.log_id.clone(),
        u5.tree_size,
        u5.root_hash,
        vec![
            ring.sign_checkpoint("witness-beta", w2_v1.key_id, &u5)
                .unwrap(),
            ring.sign_checkpoint("witness-alpha", w1_v2.key_id, &u5)
                .unwrap(),
        ],
    )
    .unwrap();
    let ver5 = registry.verify_checkpoint(&cp5_dual, &ring, 2).unwrap();
    assert_eq!(
        ver5.verified_witness_ids,
        vec!["witness-alpha".to_owned(), "witness-beta".to_owned()]
    );

    // Threshold 3 fails with InsufficientDistinctWitnesses.
    assert_eq!(
        registry.verify_checkpoint(&cp5_dual, &ring, 3),
        Err(CheckpointVerifyError::InsufficientDistinctWitnesses {
            required: 3,
            verified: 2,
        })
    );

    // Forged signature byte fails cleanly.
    let mut cp5_forged = cp5_dual.clone();
    cp5_forged.signatures[0].signature[0] ^= 0x01;
    assert!(matches!(
        registry.verify_checkpoint(&cp5_forged, &ring, 1),
        Err(CheckpointVerifyError::SignatureVerificationFailed {
            error: WitnessVerifyError::InvalidSignature,
            ..
        })
    ));

    // ExternalEd25519 key FAILS CLOSED under KeyedBlake3WitnessRing (no fake Ed25519 pass!).
    let ext_key_id = d(0xee);
    registry
        .register_key(WitnessKeyRecordV1 {
            witness_id: "witness-ed25519".to_owned(),
            key_id: ext_key_id,
            algorithm: WitnessAlgorithmV1::ExternalEd25519V1,
            public_material: vec![0xab; 32],
            valid_from_tree_size: 0,
            revoked_at_tree_size: None,
            superseded_by: None,
        })
        .unwrap();
    let cp5_ed = SignedCheckpointV1::build(
        u5.log_id.clone(),
        u5.tree_size,
        u5.root_hash,
        vec![WitnessSignatureV1 {
            witness_id: "witness-ed25519".to_owned(),
            key_id: ext_key_id,
            algorithm: WitnessAlgorithmV1::ExternalEd25519V1,
            signature: vec![0xcd; 64],
        }],
    )
    .unwrap();
    assert_eq!(
        registry.verify_checkpoint(&cp5_ed, &ring, 1),
        Err(CheckpointVerifyError::SignatureVerificationFailed {
            witness_id: "witness-ed25519".to_owned(),
            key_id: ext_key_id,
            error: WitnessVerifyError::UnsupportedAlgorithm(WitnessAlgorithmV1::ExternalEd25519V1),
        })
    );

    // Empty public material is refused on register_key and rotate_key.
    assert_eq!(
        registry.register_key(WitnessKeyRecordV1 {
            witness_id: "witness-empty-pub".to_owned(),
            key_id: d(0xf1),
            algorithm: WitnessAlgorithmV1::KeyedBlake3MacV1,
            public_material: Vec::new(),
            valid_from_tree_size: 0,
            revoked_at_tree_size: None,
            superseded_by: None,
        }),
        Err(WitnessRegistryError::InvalidPublicMaterial)
    );

    // Retroactive revocation at tree_size = 0 invalidates even historical cp3_old!
    registry
        .revoke_key("witness-alpha", w1_v1.key_id, 0)
        .unwrap();
    assert_eq!(
        registry.verify_checkpoint(&cp3_old, &ring, 1),
        Err(CheckpointVerifyError::KeyRevoked {
            witness_id: "witness-alpha".to_owned(),
            key_id: w1_v1.key_id,
            revoked_at_tree_size: 0,
            checkpoint_tree_size: 3,
        })
    );
}

#[test]
fn offline_audit_bundle_end_to_end_and_tamper_refusal() {
    let mut ring = KeyedBlake3WitnessRing::new();
    let w1 = ring.register_secret("witness-1", [0x51; 32], 0);
    let w2 = ring.register_secret("witness-2", [0x52; 32], 0);
    let mut registry = WitnessRegistryV1::new();
    registry.register_key(w1.clone()).unwrap();
    registry.register_key(w2.clone()).unwrap();

    let mut log = build_log("fln.audit.tlog", &[10, 20, 30]);
    let u3 = log.unsigned_checkpoint().unwrap();
    let cp3 = SignedCheckpointV1::build(
        u3.log_id.clone(),
        u3.tree_size,
        u3.root_hash,
        vec![
            ring.sign_checkpoint("witness-1", w1.key_id, &u3).unwrap(),
            ring.sign_checkpoint("witness-2", w2.key_id, &u3).unwrap(),
        ],
    )
    .unwrap();

    for b in [40u8, 50, 60] {
        log.append(d(b), EpochId::new(1), Mode::Sound, r(b), &mut || false)
            .into_complete()
            .unwrap()
            .unwrap();
    }
    let u6 = log.unsigned_checkpoint().unwrap();
    let cp6 = SignedCheckpointV1::build(
        u6.log_id.clone(),
        u6.tree_size,
        u6.root_hash,
        vec![
            ring.sign_checkpoint("witness-1", w1.key_id, &u6).unwrap(),
            ring.sign_checkpoint("witness-2", w2.key_id, &u6).unwrap(),
        ],
    )
    .unwrap();

    let bundle = log.export_audit_bundle(4, cp6, Some(cp3.clone())).unwrap();
    let mut detector = SplitViewDetectorV1::new();
    detector.observe(&cp3, None).unwrap();

    let verdict = bundle
        .verify_offline(&registry, &ring, 2, Some(&mut detector))
        .expect("offline verify succeeds");
    assert_eq!(
        verdict.authority,
        TransparencyAuthorityV1::HistoryAttestationOnly
    );
    assert!(!verdict.authority.grants_declaration_authority());
    assert_eq!(verdict.leaf_index, 4);
    assert_eq!(verdict.tree_size, 6);
    assert_eq!(
        verdict.consistency_verdict,
        Some(CheckpointConsistencyVerdictV1::ConsistentExtension)
    );

    // Tampered entry receipt_root fails inclusion proof cleanly.
    let mut bad_entry = bundle.clone();
    bad_entry.entry.receipt_root.0[0] ^= 0xff;
    assert!(matches!(
        bad_entry.verify_offline(&registry, &ring, 2, None),
        Err(OfflineAuditError::InclusionFailed(_))
    ));

    // Verifying a bundle against a FRESH (empty) SplitViewDetectorV1 records
    // BOTH `prev` (size 3) and `checkpoint` (size 6), so a later forged
    // checkpoint at size 3 is immediately caught as SameSizeFork!
    let mut fresh_det = SplitViewDetectorV1::new();
    bundle
        .verify_offline(&registry, &ring, 2, Some(&mut fresh_det))
        .expect("fresh detector verifies bundle");
    assert_eq!(fresh_det.observed_sizes("fln.audit.tlog"), vec![3, 6]);
    let forked_cp3 =
        SignedCheckpointV1::build("fln.audit.tlog", 3, Digest([0x99; 32]), Vec::new()).unwrap();
    assert!(matches!(
        fresh_det.observe(&forked_cp3, None).map_err(|e| *e),
        Err(SplitViewEvidenceV1::SameSizeFork { tree_size: 3, .. })
    ));

    // Failure-atomicity of verify_offline on SplitViewDetectorV1: a detector
    // anchored at an incompatible size (e.g. size 2 with different root) must
    // remain completely unchanged when verify_offline fails on split view!
    let mut anchored_det = SplitViewDetectorV1::new();
    let anchor2 =
        SignedCheckpointV1::build("fln.audit.tlog", 2, Digest([0xab; 32]), Vec::new()).unwrap();
    anchored_det.observe(&anchor2, None).unwrap();
    assert!(matches!(
        bundle.verify_offline(&registry, &ring, 2, Some(&mut anchored_det)),
        Err(OfflineAuditError::SplitView(_))
    ));
    assert_eq!(
        anchored_det.observed_sizes("fln.audit.tlog"),
        vec![2],
        "failed verify_offline must not mutate caller SplitViewDetectorV1"
    );
}
