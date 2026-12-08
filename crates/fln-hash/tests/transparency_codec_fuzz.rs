//! Named acceptance suite `transparency_codec_fuzz` (bead `franken_lean-nix9`).
//!
//! Adversarial codec, version-rejection, schema-registry, truncation,
//! single-byte tamper, random fuzz, and `DecodeBudget` (`FL-INV-07`) testing
//! over `SignedCheckpointV1` and `TransparencyAuditBundleV1`.

#![forbid(unsafe_code)]

use fln_core::mode::{ContentRoot, EpochId, Mode};
use fln_core::outcome::Outcome;
use fln_hash::canon::{
    DecodeBudget, SCHEMA_REGISTRY, SCHEMA_TRANSPARENCY_AUDIT_BUNDLE,
    SCHEMA_TRANSPARENCY_CHECKPOINT, registered,
};
use fln_hash::domain::Digest;
use fln_hash::transparency::{
    KeyedBlake3WitnessRing, SignedCheckpointV1, TransparencyAuditBundleV1, TransparencyLogV1,
    TransparencyRefusalV1, TransparencyRuleV1, TransparencyStorageLimits, empty_tree_root,
};

fn sample_bundle_and_checkpoint() -> (SignedCheckpointV1, TransparencyAuditBundleV1) {
    let mut ring = KeyedBlake3WitnessRing::new();
    let w = ring.register_secret("witness-fuzz", [0x77; 32], 0);
    let mut log =
        TransparencyLogV1::new("fln.fuzz.tlog", TransparencyStorageLimits::default()).unwrap();
    for i in 0u8..3 {
        log.append(
            Digest([i + 1; 32]),
            EpochId::new(1),
            Mode::Sound,
            ContentRoot::new([i + 10; 32]),
            &mut || false,
        )
        .into_complete()
        .unwrap()
        .unwrap();
    }
    let u3 = log.unsigned_checkpoint().unwrap();
    let cp3 = SignedCheckpointV1::build(
        u3.log_id.clone(),
        u3.tree_size,
        u3.root_hash,
        vec![ring.sign_checkpoint("witness-fuzz", w.key_id, &u3).unwrap()],
    )
    .unwrap();

    log.append(
        Digest([4; 32]),
        EpochId::new(1),
        Mode::Sound,
        ContentRoot::new([14; 32]),
        &mut || false,
    )
    .into_complete()
    .unwrap()
    .unwrap();
    let u4 = log.unsigned_checkpoint().unwrap();
    let cp4 = SignedCheckpointV1::build(
        u4.log_id.clone(),
        u4.tree_size,
        u4.root_hash,
        vec![ring.sign_checkpoint("witness-fuzz", w.key_id, &u4).unwrap()],
    )
    .unwrap();

    let bundle = log.export_audit_bundle(2, cp4.clone(), Some(cp3)).unwrap();
    (cp4, bundle)
}

#[test]
fn schemas_are_registered_and_reject_unknown_versions_and_names() {
    for schema in [
        SCHEMA_TRANSPARENCY_CHECKPOINT,
        SCHEMA_TRANSPARENCY_AUDIT_BUNDLE,
    ] {
        let count = SCHEMA_REGISTRY
            .iter()
            .filter(|r| r.id.name == schema.name)
            .count();
        assert_eq!(count, 1);
        assert_eq!(registered(schema.name).map(|r| r.id), Some(schema));
    }

    let (cp, bundle) = sample_bundle_and_checkpoint();

    let cp_bytes = cp.to_canonical_bytes().unwrap();
    let cp_ver_off = 8 + SCHEMA_TRANSPARENCY_CHECKPOINT.name.len();
    for bad in [0u16, 2, 99, u16::MAX] {
        let mut m = cp_bytes.clone();
        m[cp_ver_off..cp_ver_off + 2].copy_from_slice(&bad.to_le_bytes());
        assert_eq!(
            SignedCheckpointV1::from_canonical_bytes(&m),
            Outcome::Complete(Err(TransparencyRefusalV1::UnsupportedVersion { seen: bad }))
        );
    }
    let mut bad_cp_name = cp_bytes.clone();
    bad_cp_name[8] ^= 0x01;
    assert_eq!(
        SignedCheckpointV1::from_canonical_bytes(&bad_cp_name),
        Outcome::Complete(Err(TransparencyRefusalV1::SchemaNameMismatch))
    );

    let b_bytes = bundle.to_canonical_bytes().unwrap();
    let b_ver_off = 8 + SCHEMA_TRANSPARENCY_AUDIT_BUNDLE.name.len();
    for bad in [0u16, 2, u16::MAX] {
        let mut m = b_bytes.clone();
        m[b_ver_off..b_ver_off + 2].copy_from_slice(&bad.to_le_bytes());
        assert_eq!(
            TransparencyAuditBundleV1::from_canonical_bytes(&m),
            Outcome::Complete(Err(TransparencyRefusalV1::UnsupportedVersion { seen: bad }))
        );
    }
    let mut bad_b_name = b_bytes.clone();
    bad_b_name[8] ^= 0x01;
    assert_eq!(
        TransparencyAuditBundleV1::from_canonical_bytes(&bad_b_name),
        Outcome::Complete(Err(TransparencyRefusalV1::SchemaNameMismatch))
    );

    // Structural refusal: tree_size == 0 with non-empty root is refused.
    assert_eq!(
        SignedCheckpointV1::build("fln.fuzz.tlog", 0, Digest([0xaa; 32]), Vec::new()),
        Err(TransparencyRefusalV1::InvalidStructure {
            rule: TransparencyRuleV1::EmptyTreeNonCanonicalRoot,
            index: 0,
        })
    );
    assert!(SignedCheckpointV1::build("fln.fuzz.tlog", 0, empty_tree_root(), Vec::new()).is_ok());
}

#[test]
fn truncations_trailing_bytes_bit_flips_and_random_fuzz_never_panic() {
    let (cp, bundle) = sample_bundle_and_checkpoint();
    let cp_bytes = cp.to_canonical_bytes().unwrap();
    let b_bytes = bundle.to_canonical_bytes().unwrap();

    // Every strict prefix of checkpoint and bundle is rejected cleanly.
    for len in 0..cp_bytes.len() {
        assert!(matches!(
            SignedCheckpointV1::from_canonical_bytes(&cp_bytes[..len]),
            Outcome::Complete(Err(_))
        ));
    }
    for len in 0..b_bytes.len() {
        assert!(matches!(
            TransparencyAuditBundleV1::from_canonical_bytes(&b_bytes[..len]),
            Outcome::Complete(Err(_))
        ));
    }

    // Trailing byte refused.
    let mut cp_trail = cp_bytes.clone();
    cp_trail.push(0);
    assert!(matches!(
        SignedCheckpointV1::from_canonical_bytes(&cp_trail),
        Outcome::Complete(Err(TransparencyRefusalV1::Malformed(_)))
    ));
    let mut b_trail = b_bytes.clone();
    b_trail.push(0);
    assert!(matches!(
        TransparencyAuditBundleV1::from_canonical_bytes(&b_trail),
        Outcome::Complete(Err(TransparencyRefusalV1::Malformed(_)))
    ));

    // Every single-byte flip across both artifacts either fails decode or changes value.
    for i in 0..cp_bytes.len() {
        let mut m = cp_bytes.clone();
        m[i] ^= 0x80;
        if let Outcome::Complete(Ok(decoded)) = SignedCheckpointV1::from_canonical_bytes(&m) {
            assert_ne!(
                decoded, cp,
                "byte flip at checkpoint offset {i} had no effect"
            );
        }
    }
    for i in 0..b_bytes.len() {
        let mut m = b_bytes.clone();
        m[i] ^= 0x80;
        if let Outcome::Complete(Ok(decoded)) = TransparencyAuditBundleV1::from_canonical_bytes(&m)
        {
            assert_ne!(
                decoded, bundle,
                "byte flip at bundle offset {i} had no effect"
            );
        }
    }

    // 512 deterministic pseudo-random fuzz inputs against both decoders: zero panics, never Ok.
    let mut rng = 0xd1b5_4a32_d192_ed03u64;
    for case in 0..512usize {
        let len = (case * 23) % 400;
        let mut buf = Vec::with_capacity(len);
        for _ in 0..len {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            buf.push((rng & 0xff) as u8);
        }
        assert!(matches!(
            SignedCheckpointV1::from_canonical_bytes(&buf),
            Outcome::Complete(Err(_))
        ));
        assert!(matches!(
            TransparencyAuditBundleV1::from_canonical_bytes(&buf),
            Outcome::Complete(Err(_))
        ));
    }
}

#[test]
fn tight_decode_budgets_return_inconclusive_under_fl_inv_07() {
    let (cp, bundle) = sample_bundle_and_checkpoint();
    let cp_bytes = cp.to_canonical_bytes().unwrap();
    let b_bytes = bundle.to_canonical_bytes().unwrap();

    assert!(matches!(
        SignedCheckpointV1::from_canonical_bytes_budgeted(
            &cp_bytes,
            DecodeBudget::new((cp_bytes.len() / 2) as u64, u64::MAX),
        ),
        Outcome::Inconclusive(_)
    ));
    assert!(matches!(
        SignedCheckpointV1::from_canonical_bytes_budgeted(
            &cp_bytes,
            DecodeBudget::new(u64::MAX, 1),
        ),
        Outcome::Inconclusive(_)
    ));

    assert!(matches!(
        TransparencyAuditBundleV1::from_canonical_bytes_budgeted(
            &b_bytes,
            DecodeBudget::new((b_bytes.len() / 2) as u64, u64::MAX),
        ),
        Outcome::Inconclusive(_)
    ));
    assert!(matches!(
        TransparencyAuditBundleV1::from_canonical_bytes_budgeted(
            &b_bytes,
            DecodeBudget::new(u64::MAX, 3),
        ),
        Outcome::Inconclusive(_)
    ));
}
