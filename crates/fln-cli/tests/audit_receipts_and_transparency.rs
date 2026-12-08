//! Real-binary CLI integration tests for `fln audit --receipt`,
//! `fln audit --transparency-log`, and `fln audit --audit-bundle`
//! (beads `franken_lean-d2h5`, `franken_lean-nix9`, `franken_lean-gii`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use fln_core::mode::{BuildProfileId, ContentRoot, EpochId, Mode, ReproducibilityProfile};
use fln_core::outcome::Outcome;
use fln_hash::certificate::{ClaimedRejectionV1, ConsensusPolicyV1, FuelProfileV1};
use fln_hash::domain::{Domain, hash};
use fln_hash::receipt::{
    ConsensusReceiptV1, ReceiptProvenanceV1, ReceiptPublisherV1, ReceiptSeatKindV1, SeatEvidenceV1,
    SeatOutcomeV1,
};
use fln_hash::transparency::{
    KeyedBlake3WitnessRing, TransparencyAuditBundleV1, TransparencyLogStoreV1,
    TransparencyStorageLimits,
};

static NEXT_SCRATCH: AtomicU64 = AtomicU64::new(0);

struct TempScratch {
    root: PathBuf,
}

impl TempScratch {
    fn new(tag: &str) -> Self {
        let seq = NEXT_SCRATCH.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "fln-cli-audit-receipts-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root).expect("create scratch dir");
        Self { root }
    }

    fn path(&self) -> &Path {
        &self.root
    }
}

impl Drop for TempScratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn root_of(tag: &str) -> ContentRoot {
    ContentRoot::new(hash(Domain::DeclContent, tag.as_bytes()).0)
}

fn fuel() -> FuelProfileV1 {
    FuelProfileV1 {
        profile_id: 7,
        heartbeats: 200_000,
        recursion_depth: 1_024,
        reduction_steps: 2_000_000,
        expanded_weight: 65_536,
        allocation_bytes: 256 * 1024 * 1024,
    }
}

fn build_receipt(disagree: bool) -> ConsensusReceiptV1 {
    let prov = ReceiptProvenanceV1 {
        epoch: EpochId::new(1),
        mode: Mode::Sound,
        reproducibility: ReproducibilityProfile::Standard,
        build_profile: BuildProfileId::new(7),
        environment_root: root_of("env-base"),
        dependency_roots: Vec::new(),
        input_root: root_of("input-mod"),
        declaration_root: root_of("decl-target"),
        policy_root: root_of("policy-release"),
        certificate_digest: None,
        cartridge_manifest_root: None,
    };
    let k1 = SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::KernelK1,
        engine_id: "fln-kernel-k1".to_owned(),
        engine_version: 1,
        engine_build_root: root_of("k1-build"),
        fuel: fuel(),
        outcome: SeatOutcomeV1::Accepted {
            proof_digest: None,
            certificate_digest: None,
        },
        replay_trace_root: None,
        witness_attestation: None,
    };
    let checker = SeatEvidenceV1 {
        seat: ReceiptSeatKindV1::IndependentChecker,
        engine_id: "fln-checker".to_owned(),
        engine_version: 1,
        engine_build_root: root_of("checker-build"),
        fuel: fuel(),
        outcome: if disagree {
            SeatOutcomeV1::Rejected {
                reason: ClaimedRejectionV1::IllTyped,
            }
        } else {
            SeatOutcomeV1::Accepted {
                proof_digest: None,
                certificate_digest: None,
            }
        },
        replay_trace_root: None,
        witness_attestation: None,
    };
    ConsensusReceiptV1::build(prov, ConsensusPolicyV1::Release, vec![k1, checker], None)
        .expect("build receipt")
}

#[test]
fn fln_audit_receipt_verifies_agreed_refuses_halted_and_catches_tampering() {
    let scratch = TempScratch::new("receipt");
    let agreed_dir = scratch.path().join("agreed");
    let quarantine_dir = scratch.path().join("quarantine");
    let mut never_cancel = || false;

    let agreed = build_receipt(false);
    let agreed_pub = match ReceiptPublisherV1::publish_agreed(
        &agreed_dir,
        "agreed.rcpt",
        &agreed,
        &mut never_cancel,
    ) {
        Outcome::Complete(Ok(p)) => p,
        other => panic!("publish agreed failed: {other:?}"),
    };

    // 1. Agreed receipt -> exit 0 + JSON schema + semanticRoot matches.
    let out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--receipt", "--json"])
        .arg(&agreed_pub.path)
        .output()
        .expect("run fln audit --receipt");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let stdout = String::from_utf8(out.stdout).expect("utf8 stdout");
    assert!(
        stdout.contains("\"schema\":\"fln.audit-receipt/1\""),
        "{stdout}"
    );
    assert!(stdout.contains("\"agreed\":true"), "{stdout}");
    assert!(
        stdout.contains("\"authority\":\"observational_only\""),
        "{stdout}"
    );
    assert!(
        stdout.contains(&agreed_pub.semantic_root.to_hex()),
        "{stdout}"
    );

    // 2. Halted disagreement receipt -> exit 1 + halted:true!
    let halted = build_receipt(true);
    let halted_pub = match ReceiptPublisherV1::publish_quarantined_halt(
        &quarantine_dir,
        "halted.rcpt",
        &halted,
        &mut never_cancel,
    ) {
        Outcome::Complete(Ok(p)) => p,
        other => panic!("publish halted failed: {other:?}"),
    };
    let halted_out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--receipt", "--json"])
        .arg(&halted_pub.path)
        .output()
        .expect("run fln audit --receipt halted");
    assert_eq!(halted_out.status.code(), Some(1), "{halted_out:?}");
    let halted_stdout = String::from_utf8(halted_out.stdout).expect("utf8");
    assert!(halted_stdout.contains("\"halted\":true"), "{halted_stdout}");
    assert!(
        halted_stdout.contains("\"agreed\":false"),
        "{halted_stdout}"
    );

    // 3. Tight `--max-bytes 16` triggers FL-INV-07 exit 3 (inconclusive/resource).
    let tight_out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--receipt", "--json", "--max-bytes", "16"])
        .arg(&agreed_pub.path)
        .output()
        .expect("run fln audit --receipt tight budget");
    assert_eq!(tight_out.status.code(), Some(3), "{tight_out:?}");

    // 4. Tampered bytes -> exit 1!
    let mut bad_bytes = fs::read(&agreed_pub.path).expect("read receipt");
    let last = bad_bytes.len() - 1;
    bad_bytes[last] ^= 0xff;
    let tampered = scratch.path().join("tampered.rcpt");
    fs::write(&tampered, &bad_bytes).expect("write tampered");
    let tamper_out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--receipt", "--json"])
        .arg(&tampered)
        .output()
        .expect("run fln audit --receipt tampered");
    assert_eq!(tamper_out.status.code(), Some(1), "{tamper_out:?}");
}

#[test]
fn fln_audit_transparency_log_is_strictly_read_only_and_audit_bundle_verifies_merkle_proofs() {
    let scratch = TempScratch::new("tlog");
    let log_dir = scratch.path().join("tlog");
    let mut never_cancel = || false;

    let (mut store, _) = match TransparencyLogStoreV1::open_and_recover(
        &log_dir,
        "fln.cli.audit.tlog",
        TransparencyStorageLimits::default(),
        &mut never_cancel,
    ) {
        Outcome::Complete(Ok(v)) => v,
        other => panic!("open log failed: {other:?}"),
    };
    let mut cp_first = None;
    for i in 0u64..3 {
        let receipt_root = hash(Domain::OperationalMeta, format!("rcpt-{i}").as_bytes());
        let decl_root = root_of(&format!("decl-{i}"));
        match store.append_durable(
            receipt_root,
            EpochId::new(1),
            Mode::Sound,
            decl_root,
            &mut never_cancel,
        ) {
            Outcome::Complete(Ok(_)) => {}
            other => panic!("append failed: {other:?}"),
        }
        if i == 0 {
            cp_first = Some(
                store
                    .log()
                    .unsigned_checkpoint()
                    .expect("checkpoint at size 1"),
            );
        }
    }

    let mut ring = KeyedBlake3WitnessRing::new();
    let w1 = ring.register_secret("witness-cli", [0x55; 32], 0);
    let mut prev_cp = cp_first.expect("size-1 checkpoint");
    let prev_sig = ring
        .sign_checkpoint("witness-cli", w1.key_id, &prev_cp)
        .expect("sign prev checkpoint");
    prev_cp.signatures = vec![prev_sig];
    let mut cp = store
        .log()
        .unsigned_checkpoint()
        .expect("unsigned checkpoint");
    let sig = ring
        .sign_checkpoint("witness-cli", w1.key_id, &cp)
        .expect("sign checkpoint");
    cp.signatures = vec![sig];
    match store.persist_checkpoint(cp.clone(), &mut never_cancel) {
        Outcome::Complete(Ok(())) => {}
        other => panic!("persist checkpoint failed: {other:?}"),
    }

    // 1. Clean log directory -> exit 0 + verified checkpoint.
    let log_out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--transparency-log", "--json"])
        .arg(&log_dir)
        .output()
        .expect("run fln audit --transparency-log");
    assert_eq!(log_out.status.code(), Some(0), "{log_out:?}");
    let log_stdout = String::from_utf8(log_out.stdout).expect("utf8");
    assert!(
        log_stdout.contains("\"schema\":\"fln.audit-transparency-log/1\""),
        "{log_stdout}"
    );
    assert!(log_stdout.contains("\"treeSize\":3"), "{log_stdout}");
    assert!(log_stdout.contains("\"readOnly\":true"), "{log_stdout}");
    assert!(
        log_stdout.contains("\"checkpointVerified\":true"),
        "{log_stdout}"
    );

    // 2. Export offline TransparencyAuditBundleV1 with BOTH inclusion and
    // consistency proof -> exit 0 on valid proofs, exit 1 on tampered inclusion
    // or tampered consistency proof (split-view fork).
    let proof = store
        .log()
        .inclusion_proof(1, cp.tree_size)
        .expect("inclusion proof");
    let cproof = store
        .log()
        .consistency_proof(prev_cp.tree_size, cp.tree_size)
        .expect("consistency proof");
    let bundle = TransparencyAuditBundleV1 {
        checkpoint: cp,
        entry: store.log().entry(1).expect("entry 1").clone(),
        inclusion_proof: proof,
        consistency: Some((prev_cp, cproof)),
    };
    let bundle_path = scratch.path().join("leaf1.bundle");
    let bundle_bytes = bundle.to_canonical_bytes().expect("encode bundle");
    fs::write(&bundle_path, &bundle_bytes).expect("write bundle");

    let b_out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--audit-bundle", "--json"])
        .arg(&bundle_path)
        .output()
        .expect("run fln audit --audit-bundle");
    assert_eq!(b_out.status.code(), Some(0), "{b_out:?}");
    let b_stdout = String::from_utf8(b_out.stdout).expect("utf8");
    assert!(
        b_stdout.contains("\"inclusionProofVerified\":true"),
        "{b_stdout}"
    );
    assert!(
        b_stdout.contains("\"consistencyProofVerified\":true"),
        "{b_stdout}"
    );
    assert!(
        b_stdout.contains("\"witnessSignaturesVerified\":false"),
        "must honestly disclose witness signatures were not key-verified without a registry: {b_stdout}"
    );

    // Tamper the receipt_root inside the bundle's entry -> Merkle inclusion proof MUST fail (exit 1)!
    let mut bad_bundle = bundle.clone();
    bad_bundle.entry.receipt_root.0[0] ^= 0x01;
    let bad_bundle_path = scratch.path().join("bad.bundle");
    fs::write(
        &bad_bundle_path,
        bad_bundle
            .to_canonical_bytes()
            .expect("encode tampered bundle"),
    )
    .expect("write bad bundle");
    let bad_b_out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--audit-bundle", "--json"])
        .arg(&bad_bundle_path)
        .output()
        .expect("run fln audit --audit-bundle tampered");
    assert_eq!(bad_b_out.status.code(), Some(1), "{bad_b_out:?}");
    assert!(
        String::from_utf8_lossy(&bad_b_out.stdout).contains("inclusion_proof_invalid"),
        "{bad_b_out:?}"
    );

    // Tamper the previous checkpoint root inside the consistency proof -> split-view MUST fail (exit 1)!
    let mut fork_bundle = bundle;
    if let Some((ref mut prev, _)) = fork_bundle.consistency {
        prev.root_hash.0[0] ^= 0x01;
    }
    let fork_bundle_path = scratch.path().join("fork.bundle");
    fs::write(
        &fork_bundle_path,
        fork_bundle
            .to_canonical_bytes()
            .expect("encode fork bundle"),
    )
    .expect("write fork bundle");
    let fork_out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--audit-bundle", "--json"])
        .arg(&fork_bundle_path)
        .output()
        .expect("run fln audit --audit-bundle fork");
    assert_eq!(fork_out.status.code(), Some(1), "{fork_out:?}");
    assert!(
        String::from_utf8_lossy(&fork_out.stdout).contains("consistency_proof_invalid"),
        "{fork_out:?}"
    );

    // 3. Read-only guarantee: append a genuine torn tail (`FLNT` WAL magic prefix)
    // to entries.tlog, run `fln audit --transparency-log`, assert exit 1 AND assert
    // the WAL file size was NOT mutated/truncated on disk!
    let wal_path = log_dir.join("entries.tlog");
    let orig_wal = fs::read(&wal_path).expect("read wal");
    let mut wal_bytes = orig_wal.clone();
    wal_bytes.extend_from_slice(b"FLNT\x69\x00");
    fs::write(&wal_path, &wal_bytes).expect("write torn tail");
    let size_before = fs::metadata(&wal_path).expect("meta before").len();

    let torn_out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--transparency-log", "--json"])
        .arg(&log_dir)
        .output()
        .expect("run fln audit --transparency-log torn");
    assert_eq!(torn_out.status.code(), Some(1), "{torn_out:?}");
    let torn_stdout = String::from_utf8(torn_out.stdout).expect("utf8");
    assert!(torn_stdout.contains("\"tornTailBytes\":6"), "{torn_stdout}");
    assert!(torn_stdout.contains("\"clean\":false"), "{torn_stdout}");
    let size_after = fs::metadata(&wal_path).expect("meta after").len();
    assert_eq!(
        size_before, size_after,
        "read-only audit MUST NOT mutate or truncate entries.tlog on disk!"
    );

    // 4. Corrupt trailing garbage (bad magic) must fail closed as CorruptFrame
    // AND leave the file untouched on disk.
    let mut bad_wal = orig_wal;
    bad_wal.extend_from_slice(b"JUNK\x00\x00");
    fs::write(&wal_path, &bad_wal).expect("write bad tail");
    let bad_before = fs::metadata(&wal_path).expect("meta bad before").len();
    let bad_out = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["audit", "--transparency-log", "--json"])
        .arg(&log_dir)
        .output()
        .expect("run fln audit --transparency-log corrupt");
    assert_eq!(bad_out.status.code(), Some(1), "{bad_out:?}");
    assert!(
        String::from_utf8_lossy(&bad_out.stdout).contains("corrupt_or_unreadable_log"),
        "{bad_out:?}"
    );
    assert_eq!(
        bad_before,
        fs::metadata(&wal_path).expect("meta bad after").len()
    );
}
