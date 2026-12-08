//! Named acceptance suite `transparency_append_model` (bead `franken_lean-nix9`).
//!
//! Covers append-only entry logging, O(log N) compact frontier equivalence,
//! explicit and bounded-window compaction with root continuity, storage-limit
//! and cancellation `Inconclusive` semantics (FL-INV-07), and crash-safe WAL
//! persistence, torn-tail recovery, and fail-closed corruption detection.

#![forbid(unsafe_code)]

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use fln_core::mode::{ContentRoot, EpochId, Mode};
use fln_core::outcome::Outcome;
use fln_hash::domain::Digest;
use fln_hash::transparency::{
    CompactFrontierV1, KeyedBlake3WitnessRing, LogStoreError, SignedCheckpointV1,
    TransparencyAuthorityV1, TransparencyLogError, TransparencyLogStoreV1, TransparencyLogV1,
    TransparencyStorageLimits, compute_merkle_root, empty_tree_root,
};

static DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

struct SelfCleaningDir(PathBuf);

impl SelfCleaningDir {
    fn new(tag: &str) -> Self {
        let seq = DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "fln-hash-tlog-append-{}-{seq}-{tag}",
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

fn digest_for(i: u64) -> Digest {
    let mut b = [0u8; 32];
    b[0..8].copy_from_slice(&i.to_le_bytes());
    b[8..16].copy_from_slice(&(i ^ 0x5a5a_a5a5_5a5a_a5a5).to_le_bytes());
    Digest(b)
}

fn root_for(i: u64) -> ContentRoot {
    ContentRoot::new(digest_for(i.wrapping_add(1000)).0)
}

#[test]
fn compact_frontier_matches_full_merkle_root_and_stays_bounded_through_64_entries() {
    let mut frontier = CompactFrontierV1::empty();
    assert_eq!(frontier.tree_size(), 0);
    assert_eq!(frontier.root_hash(), empty_tree_root());
    assert!(frontier.peaks().is_empty());

    let mut leaves = Vec::new();
    for i in 0u64..65 {
        let mut log =
            TransparencyLogV1::new("fln.test.frontier", TransparencyStorageLimits::default())
                .expect("log");
        for j in 0..i {
            let entry = match log.append(
                digest_for(j),
                EpochId::new(1),
                Mode::Sound,
                root_for(j),
                &mut || false,
            ) {
                Outcome::Complete(Ok(e)) => e,
                other => panic!("append failed: {other:?}"),
            };
            assert_eq!(entry.log_index, j);
        }
        assert_eq!(log.tree_size(), i);
        assert_eq!(log.root_hash(), frontier.root_hash());
        assert_eq!(log.root_hash(), compute_merkle_root(&leaves));
        assert_eq!(frontier.peaks().len(), i.count_ones() as usize);
        assert!(frontier.peaks().len() <= 64);

        if i < 64 {
            let entry = match log.append(
                digest_for(i),
                EpochId::new(1),
                Mode::Sound,
                root_for(i),
                &mut || false,
            ) {
                Outcome::Complete(Ok(e)) => e,
                other => panic!("append failed: {other:?}"),
            };
            let leaf = entry.leaf_hash();
            leaves.push(leaf);
            frontier.push_leaf_hash(leaf);
        }
    }
}

#[test]
fn compaction_and_bounded_retention_preserve_exact_root_continuity() {
    let mut full = TransparencyLogV1::new(
        "fln.test.compact",
        TransparencyStorageLimits {
            max_total_entries: 1000,
            max_retained_entries: 1000,
            max_checkpoints: 32,
        },
    )
    .expect("full log");

    let mut bounded = TransparencyLogV1::new(
        "fln.test.compact",
        TransparencyStorageLimits {
            max_total_entries: 1000,
            max_retained_entries: 5,
            max_checkpoints: 3,
        },
    )
    .expect("bounded log");

    for i in 0u64..20 {
        full.append(
            digest_for(i),
            EpochId::new(1),
            Mode::Sound,
            root_for(i),
            &mut || false,
        )
        .into_complete()
        .unwrap()
        .unwrap();
        bounded
            .append(
                digest_for(i),
                EpochId::new(1),
                Mode::Sound,
                root_for(i),
                &mut || false,
            )
            .into_complete()
            .unwrap()
            .unwrap();
        assert_eq!(bounded.tree_size(), full.tree_size());
        assert_eq!(
            bounded.root_hash(),
            full.root_hash(),
            "root diverged after compaction at size {}",
            i + 1
        );
        assert!(bounded.retained_len() <= 5);
    }

    assert_eq!(bounded.retained_from(), 15);
    assert_eq!(
        bounded.entry(0),
        Err(TransparencyLogError::EntryCompacted {
            index: 0,
            retained_from: 15,
        })
    );
    assert_eq!(bounded.entry(15).expect("retained").log_index, 15);
    assert_eq!(
        bounded.entry(20),
        Err(TransparencyLogError::EntryOutOfRange {
            index: 20,
            tree_size: 20,
        })
    );

    // Explicit compaction on the full log preserves exact root and future appends.
    let report = full.compact_before(10).expect("compact_before 10");
    assert_eq!(report.evicted_entries, 10);
    assert_eq!(report.retained_from, 10);
    assert_eq!(report.root_hash, bounded.root_hash());

    full.append(
        digest_for(99),
        EpochId::new(1),
        Mode::Sound,
        root_for(99),
        &mut || false,
    )
    .into_complete()
    .unwrap()
    .unwrap();
    bounded
        .append(
            digest_for(99),
            EpochId::new(1),
            Mode::Sound,
            root_for(99),
            &mut || false,
        )
        .into_complete()
        .unwrap()
        .unwrap();
    assert_eq!(full.root_hash(), bounded.root_hash());
}

#[test]
fn storage_limit_and_cancellation_return_inconclusive_without_mutating_log() {
    let mut log = TransparencyLogV1::new(
        "fln.test.limits",
        TransparencyStorageLimits {
            max_total_entries: 2,
            max_retained_entries: 16,
            max_checkpoints: 8,
        },
    )
    .expect("log");

    // Cancelled append leaves tree_size == 0.
    let cancelled = log.append(
        digest_for(0),
        EpochId::new(1),
        Mode::Sound,
        root_for(0),
        &mut || true,
    );
    assert!(matches!(cancelled, Outcome::Inconclusive(_)));
    assert_eq!(log.tree_size(), 0);

    // Two normal appends succeed.
    for i in 0..2 {
        assert!(matches!(
            log.append(
                digest_for(i),
                EpochId::new(1),
                Mode::Sound,
                root_for(i),
                &mut || false
            ),
            Outcome::Complete(Ok(_))
        ));
    }
    let root_at_2 = log.root_hash();

    // Third append hits max_total_entries -> typed Inconclusive, log unchanged.
    let exhausted = log.append(
        digest_for(2),
        EpochId::new(1),
        Mode::Sound,
        root_for(2),
        &mut || false,
    );
    assert!(matches!(exhausted, Outcome::Inconclusive(_)));
    assert_eq!(log.tree_size(), 2);
    assert_eq!(log.root_hash(), root_at_2);
}

#[test]
fn durable_store_recovers_clean_restart_torn_tail_and_refuses_midlog_corruption() {
    let scratch = SelfCleaningDir::new("wal");
    let log_dir = scratch.path().join("tlog");
    let mut ring = KeyedBlake3WitnessRing::new();
    let rec = ring.register_secret("witness-wal", [0x33; 32], 0);

    let (expected_root, wal_path, cp_path) = {
        let (mut store, report) = match TransparencyLogStoreV1::open_and_recover(
            &log_dir,
            "fln.durable.tlog",
            TransparencyStorageLimits::default(),
            &mut || false,
        ) {
            Outcome::Complete(Ok(v)) => v,
            other => panic!("initial open failed: {other:?}"),
        };
        assert_eq!(report.recovered_entries, 0);
        assert_eq!(report.truncated_tail_bytes, 0);
        assert!(!report.checkpoint_verified);

        for i in 0..5 {
            store
                .append_durable(
                    digest_for(i),
                    EpochId::new(7),
                    Mode::Sound,
                    root_for(i),
                    &mut || false,
                )
                .into_complete()
                .unwrap()
                .unwrap();
        }
        let u = store.log().unsigned_checkpoint().unwrap();
        let sig = ring.sign_checkpoint("witness-wal", rec.key_id, &u).unwrap();
        let signed =
            SignedCheckpointV1::build(u.log_id, u.tree_size, u.root_hash, vec![sig]).unwrap();
        assert_eq!(
            signed.authority,
            TransparencyAuthorityV1::HistoryAttestationOnly
        );
        assert!(!signed.authority.grants_declaration_authority());

        store
            .persist_checkpoint(signed, &mut || false)
            .into_complete()
            .unwrap()
            .unwrap();
        (
            store.log().root_hash(),
            store.wal_path().to_path_buf(),
            store.checkpoint_path().to_path_buf(),
        )
    };

    // 1. Clean restart recovers all 5 entries and verifies checkpoint.
    {
        let (store, report) = match TransparencyLogStoreV1::open_and_recover(
            &log_dir,
            "fln.durable.tlog",
            TransparencyStorageLimits::default(),
            &mut || false,
        ) {
            Outcome::Complete(Ok(v)) => v,
            other => panic!("clean restart failed: {other:?}"),
        };
        assert_eq!(report.recovered_entries, 5);
        assert_eq!(report.truncated_tail_bytes, 0);
        assert_eq!(report.root_hash, expected_root);
        assert!(report.checkpoint_verified);
        assert_eq!(store.log().tree_size(), 5);
    }

    // 2. Simulate crash mid-append: append a torn partial frame ("FLNT" + len=105 + 5 bytes).
    {
        let mut f = OpenOptions::new().append(true).open(&wal_path).unwrap();
        f.write_all(b"FLNT").unwrap();
        f.write_all(&105u32.to_le_bytes()).unwrap();
        f.write_all(&[0xaa, 0xbb, 0xcc, 0xdd, 0xee]).unwrap();
        f.sync_all().unwrap();
    }
    {
        let (mut store, report) = match TransparencyLogStoreV1::open_and_recover(
            &log_dir,
            "fln.durable.tlog",
            TransparencyStorageLimits::default(),
            &mut || false,
        ) {
            Outcome::Complete(Ok(v)) => v,
            other => panic!("torn-tail recovery failed: {other:?}"),
        };
        assert_eq!(report.recovered_entries, 5);
        assert_eq!(report.truncated_tail_bytes, 13);
        assert_eq!(report.root_hash, expected_root);
        assert!(report.checkpoint_verified);
        // Subsequent append works cleanly after torn-tail truncation!
        store
            .append_durable(
                digest_for(5),
                EpochId::new(7),
                Mode::Sound,
                root_for(5),
                &mut || false,
            )
            .into_complete()
            .unwrap()
            .unwrap();
        assert_eq!(store.log().tree_size(), 6);

        // Persisting a forged historical checkpoint (tree_size < log.tree_size())
        // with a bogus root MUST be refused before touching disk!
        let forged_hist =
            SignedCheckpointV1::build("fln.durable.tlog", 3, Digest([0xde; 32]), Vec::new())
                .unwrap();
        assert_eq!(
            store.persist_checkpoint(forged_hist, &mut || false),
            Outcome::Complete(Err(LogStoreError::CheckpointRootMismatch))
        );
    }

    // 2b. Random non-magic garbage tail (< 8 bytes, e.g. "XYZ") MUST fail closed
    //     as CorruptFrame rather than being silently truncated as a torn header!
    let wal_before_garbage = fs::read(&wal_path).unwrap();
    {
        let mut f = OpenOptions::new().append(true).open(&wal_path).unwrap();
        f.write_all(b"XYZ").unwrap();
        f.sync_all().unwrap();
        let res = TransparencyLogStoreV1::open_and_recover(
            &log_dir,
            "fln.durable.tlog",
            TransparencyStorageLimits::default(),
            &mut || false,
        );
        assert!(matches!(
            res,
            Outcome::Complete(Err(LogStoreError::CorruptFrame { .. }))
        ));
    }
    fs::write(&wal_path, &wal_before_garbage).unwrap();

    // 2c. A 1-bit flip in frame #0's payload_len header MUST fail closed as
    //     CorruptFrame and MUST NOT masquerade as a torn tail and wipe the WAL!
    {
        let mut flipped_len = wal_before_garbage.clone();
        let orig_size = flipped_len.len();
        flipped_len[7] ^= 0x01; // mutates frame #0 payload_len from 105 -> 16_777_321
        fs::write(&wal_path, &flipped_len).unwrap();
        let res = TransparencyLogStoreV1::open_and_recover(
            &log_dir,
            "fln.durable.tlog",
            TransparencyStorageLimits::default(),
            &mut || false,
        );
        assert!(matches!(
            res,
            Outcome::Complete(Err(LogStoreError::CorruptFrame { offset: 0, .. }))
        ));
        assert_eq!(
            fs::metadata(&wal_path).unwrap().len() as usize,
            orig_size,
            "corrupt payload_len must not truncate WAL on disk"
        );
    }
    fs::write(&wal_path, &wal_before_garbage).unwrap();

    // 3. Corrupted checkpoint root MUST fail closed AND must not destructively
    //    truncate a torn WAL tail when recovery fails!
    let saved_cp = fs::read(&cp_path).unwrap();
    {
        let mut wal_with_torn = wal_before_garbage.clone();
        wal_with_torn.extend_from_slice(b"FL");
        fs::write(&wal_path, &wal_with_torn).unwrap();

        let bad_cp =
            SignedCheckpointV1::build("fln.durable.tlog", 5, Digest([0xff; 32]), Vec::new())
                .unwrap();
        fs::write(&cp_path, bad_cp.to_canonical_bytes().unwrap()).unwrap();
        let res = TransparencyLogStoreV1::open_and_recover(
            &log_dir,
            "fln.durable.tlog",
            TransparencyStorageLimits::default(),
            &mut || false,
        );
        assert!(matches!(
            res,
            Outcome::Complete(Err(LogStoreError::CheckpointRootMismatch))
        ));
        assert_eq!(
            fs::read(&wal_path).unwrap().len(),
            wal_with_torn.len(),
            "failed recovery must not destructively truncate WAL"
        );
    }
    fs::write(&wal_path, &wal_before_garbage).unwrap();
    fs::write(&cp_path, &saved_cp).unwrap();

    // 4. Mid-log WAL byte corruption MUST fail closed with CorruptFrame.
    {
        let mut wal_bytes = fs::read(&wal_path).unwrap();
        wal_bytes[20] ^= 0xff;
        fs::write(&wal_path, &wal_bytes).unwrap();
        let res = TransparencyLogStoreV1::open_and_recover(
            &log_dir,
            "fln.durable.tlog",
            TransparencyStorageLimits::default(),
            &mut || false,
        );
        assert!(matches!(
            res,
            Outcome::Complete(Err(LogStoreError::CorruptFrame { offset: 0, .. }))
        ));
    }
}
