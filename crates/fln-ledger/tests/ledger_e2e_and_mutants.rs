//! End-to-end no-mock verification & mutation-kill suite for `fln-ledger`
//! (Bet B1, Plan §13, FL-INV-01 / FL-INV-05 / FL-INV-07).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::thread;

use fln_core::mode::Mode;
use fln_core::name::Name;
use fln_core::options::{DataValue, KVMap};
use fln_hash::domain::{Digest, Domain, hash};
use fln_hash::root::LogicalRoot;
use fln_ledger::{
    BodyClass, BuildEnvironmentFacts, CacheOutcome, CacheSyncOutcome, CasCandidate, CasStore,
    ChangeClass, DeclDepEdge, DeclRecordInput, DemandKind, DemandNodeInput, DependencyEdgeKind,
    DeterminismClass, DiskCasStore, DiskCasView, Epoch, EpochDeltaCensus, HermeticityLevel,
    LEDGER_WIRE_MAGIC, LedgerError, LedgerGraph, LedgerInconclusive, LedgerLimits, LedgerPlane,
    RetentionTier, RewriteIndexKey, ValidationEvidence, WRITER_LOCK_FILE_NAME, assess_hermeticity,
    compute_epoch_bridge, decode_ledger_record, encode_ledger_record,
};

fn n(parts: &[&str]) -> Name {
    Name::from_components(parts.iter().copied())
}

fn d(tag: &str) -> Digest {
    hash(Domain::Fixture, tag.as_bytes())
}

fn base_input(
    name: &[&str],
    stmt: &str,
    val: Option<&str>,
    body_class: BodyClass,
) -> DeclRecordInput {
    DeclRecordInput {
        name: n(name),
        statement_hash: d(stmt),
        value_hash: val.map(d),
        body_class,
        dep_edges: Vec::new(),
        options_hash: DeclRecordInput::options_digest(&KVMap::new()),
        read_options: Vec::new(),
        epoch: Epoch(432),
        mode: Mode::Sound,
    }
}

fn unique_temp_dir(label: &str) -> PathBuf {
    let pid = std::process::id();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!("fln_ledger_{label}_{pid}_{nanos}"));
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn decl_hash_is_complete_over_every_semantic_input_and_order_independent_over_deps() {
    let dep_a = d("dep_a");
    let dep_b = d("dep_b");
    let mut opts = KVMap::new();
    opts.insert(n(&["autoImplicit"]), DataValue::OfBool(false));

    let mk = |edges: Vec<DeclDepEdge>, read_opts: Vec<Name>| DeclRecordInput {
        name: n(&["Math", "foo"]),
        statement_hash: d("stmt_foo"),
        value_hash: Some(d("val_foo")),
        body_class: BodyClass::Definition,
        dep_edges: edges,
        options_hash: DeclRecordInput::options_digest(&opts),
        read_options: read_opts,
        epoch: Epoch(432),
        mode: Mode::Sound,
    };

    let e1 = DeclDepEdge {
        dependency: dep_a,
        kind: DependencyEdgeKind::ReadsType,
    };
    let e2 = DeclDepEdge {
        dependency: dep_b,
        kind: DependencyEdgeKind::Unfolds,
    };

    // Permutation of dep_edges and read_options must yield bit-identical hash (FL-INV-01).
    let (r1, _, _, _) = mk(vec![e1, e2, e1], vec![n(&["optB"]), n(&["optA"])]).into_record();
    let (r2, _, _, _) =
        mk(vec![e2, e1], vec![n(&["optA"]), n(&["optB"]), n(&["optA"])]).into_record();
    assert_eq!(r1.hash, r2.hash);
    assert_eq!(r1.dep_hashes, r2.dep_hashes);

    // Mutating ANY semantic dimension must change the hash (kills omitted-input mutants).
    let mut mutants = Vec::new();
    let mut m_name = mk(vec![e1, e2], vec![n(&["optA"])]);
    m_name.name = n(&["Math", "bar"]);
    mutants.push(("name", m_name.into_record().0.hash));

    let mut m_stmt = mk(vec![e1, e2], vec![n(&["optA"])]);
    m_stmt.statement_hash = d("stmt_foo_v2");
    mutants.push(("statement_hash", m_stmt.into_record().0.hash));

    let mut m_val = mk(vec![e1, e2], vec![n(&["optA"])]);
    m_val.value_hash = Some(d("val_foo_v2"));
    mutants.push(("value_hash", m_val.into_record().0.hash));

    let mut m_class = mk(vec![e1, e2], vec![n(&["optA"])]);
    m_class.body_class = BodyClass::Opaque;
    mutants.push(("body_class", m_class.into_record().0.hash));

    let mut m_edge_kind = mk(
        vec![
            e1,
            DeclDepEdge {
                dependency: dep_b,
                kind: DependencyEdgeKind::ReadsType,
            },
        ],
        vec![n(&["optA"])],
    );
    m_edge_kind.read_options = vec![n(&["optA"]), n(&["optB"])];
    mutants.push(("dep_edge_kind", m_edge_kind.into_record().0.hash));

    let mut m_opts = mk(vec![e1, e2], vec![n(&["optA"]), n(&["optB"])]);
    m_opts.options_hash = DeclRecordInput::options_digest(&KVMap::new());
    mutants.push(("options_hash", m_opts.into_record().0.hash));

    let mut m_epoch = mk(vec![e1, e2], vec![n(&["optA"]), n(&["optB"])]);
    m_epoch.epoch = Epoch(433);
    mutants.push(("epoch", m_epoch.into_record().0.hash));

    let mut m_mode = mk(vec![e1, e2], vec![n(&["optA"]), n(&["optB"])]);
    m_mode.mode = Mode::Faithful;
    mutants.push(("mode", m_mode.into_record().0.hash));

    for (label, digest) in mutants {
        assert_ne!(digest, r1.hash, "mutating `{label}` must change decl_hash");
    }

    // Canonical wire codec round-trip + mutation kills.
    let encoded = encode_ledger_record(&r1);
    let decoded = decode_ledger_record(&encoded, LedgerLimits::default()).expect("decode record");
    assert_eq!(decoded, r1);

    // Bad magic.
    let mut bad_magic = encoded.clone();
    bad_magic[0] ^= 0xff;
    assert!(matches!(
        decode_ledger_record(&bad_magic, LedgerLimits::default()),
        Err(LedgerError::Encoding(_))
    ));
    // Unsupported version.
    let mut bad_ver = encoded.clone();
    bad_ver[8..12].copy_from_slice(&99u32.to_le_bytes());
    assert_eq!(
        decode_ledger_record(&bad_ver, LedgerLimits::default()),
        Err(LedgerError::UnsupportedVersion(99))
    );
    // Truncation.
    assert!(decode_ledger_record(&encoded[..encoded.len() - 1], LedgerLimits::default()).is_err());
    // Trailing garbage.
    let mut trailing = encoded.clone();
    trailing.push(0);
    assert!(decode_ledger_record(&trailing, LedgerLimits::default()).is_err());
    // Tight byte budget yields typed Inconclusive (FL-INV-07).
    assert_eq!(
        decode_ledger_record(
            &encoded,
            LedgerLimits {
                max_bytes: 8,
                ..LedgerLimits::default()
            }
        ),
        Err(LedgerError::Inconclusive(LedgerInconclusive::ByteLimit))
    );
    assert_eq!(LEDGER_WIRE_MAGIC, b"FLNLDGR1");
}

#[test]
fn invalidation_matrix_early_cutoff_and_build_explain_match_section_13_2() {
    let mut graph = LedgerGraph::new();

    // Module `ModA` has 3 declarations:
    //  - `ModA.thm` (Theorem)
    //  - `ModA.opaqueDef` (Opaque)
    //  - `ModA.reducibleDef` (Definition)
    //  - `ModA.unrelatedSibling` (Definition — same file, zero dep edges!)
    let thm = graph
        .insert_input(
            base_input(
                &["ModA", "thm"],
                "stmt_thm",
                Some("proof_v1"),
                BodyClass::Theorem,
            ),
            Some(n(&["ModA"])),
        )
        .expect("insert thm");
    let opq = graph
        .insert_input(
            base_input(
                &["ModA", "opaqueDef"],
                "stmt_opq",
                Some("body_v1"),
                BodyClass::Opaque,
            ),
            Some(n(&["ModA"])),
        )
        .expect("insert opq");
    let red = graph
        .insert_input(
            base_input(
                &["ModA", "reducibleDef"],
                "stmt_red",
                Some("red_v1"),
                BodyClass::Definition,
            ),
            Some(n(&["ModA"])),
        )
        .expect("insert red");
    let sibling = graph
        .insert_input(
            base_input(
                &["ModA", "unrelatedSibling"],
                "stmt_sib",
                Some("sib_v1"),
                BodyClass::Definition,
            ),
            Some(n(&["ModA"])),
        )
        .expect("insert sibling");

    // Module `ModB` imports `ModA`:
    //  - `ModB.usesThm` reads `ModA.thm` (ReadsType)
    //  - `ModB.usesOpq` reads `ModA.opaqueDef` (ReadsValue)
    //  - `ModB.typeOnlyRed` reads `ModA.reducibleDef` (ReadsType only!)
    //  - `ModB.unfoldsRed` unfolds `ModA.reducibleDef` (Unfolds)
    //  - `ModB.opaqueUser` has an OpaqueBarrier edge to `ModA.thm`
    let mut uses_thm_in = base_input(
        &["ModB", "usesThm"],
        "stmt_ut",
        Some("ut"),
        BodyClass::Theorem,
    );
    uses_thm_in.dep_edges.push(DeclDepEdge {
        dependency: thm,
        kind: DependencyEdgeKind::ReadsType,
    });
    let uses_thm = graph.insert_input(uses_thm_in, Some(n(&["ModB"]))).unwrap();

    let mut uses_opq_in = base_input(
        &["ModB", "usesOpq"],
        "stmt_uo",
        Some("uo"),
        BodyClass::Definition,
    );
    uses_opq_in.dep_edges.push(DeclDepEdge {
        dependency: opq,
        kind: DependencyEdgeKind::ReadsValue,
    });
    let uses_opq = graph.insert_input(uses_opq_in, Some(n(&["ModB"]))).unwrap();

    let mut type_only_in = base_input(
        &["ModB", "typeOnlyRed"],
        "stmt_tr",
        Some("tr"),
        BodyClass::Theorem,
    );
    type_only_in.dep_edges.push(DeclDepEdge {
        dependency: red,
        kind: DependencyEdgeKind::ReadsType,
    });
    type_only_in.read_options.push(n(&["pp", "all"]));
    let type_only = graph
        .insert_input(type_only_in, Some(n(&["ModB"])))
        .unwrap();

    let mut unfolds_in = base_input(
        &["ModB", "unfoldsRed"],
        "stmt_ur",
        Some("ur"),
        BodyClass::Definition,
    );
    unfolds_in.dep_edges.push(DeclDepEdge {
        dependency: red,
        kind: DependencyEdgeKind::Unfolds,
    });
    let unfolds = graph.insert_input(unfolds_in, Some(n(&["ModB"]))).unwrap();

    // Downstream of `ModB.unfoldsRed`: `ModC.leaf`
    let mut leaf_in = base_input(
        &["ModC", "leaf"],
        "stmt_leaf",
        Some("leaf"),
        BodyClass::Theorem,
    );
    leaf_in.dep_edges.push(DeclDepEdge {
        dependency: unfolds,
        kind: DependencyEdgeKind::ReadsType,
    });
    let leaf = graph.insert_input(leaf_in, Some(n(&["ModC"]))).unwrap();

    // 1. Proof-only edit on Theorem `ModA.thm`: ZERO downstream invalidated!
    let proof_cone = graph
        .compute_invalidation_cone(
            thm,
            ChangeClass::Proof,
            None,
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(proof_cone.affected, vec![thm]);
    assert_eq!(proof_cone.bypassed, 8);
    assert!(!proof_cone.affected.contains(&uses_thm));

    // 2. Body edit on Opaque `ModA.opaqueDef`: ZERO downstream invalidated!
    let opq_cone = graph
        .compute_invalidation_cone(
            opq,
            ChangeClass::Body,
            None,
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(opq_cone.affected, vec![opq]);
    assert!(!opq_cone.affected.contains(&uses_opq));

    // 3. Body edit on reducible Definition `ModA.reducibleDef`:
    //    invalidates `unfoldsRed` + `ModC.leaf`, does NOT invalidate `typeOnlyRed` or `unrelatedSibling`!
    let red_body_cone = graph
        .compute_invalidation_cone(
            red,
            ChangeClass::Body,
            None,
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(red_body_cone.affected, vec![red, unfolds, leaf]);
    assert!(!red_body_cone.affected.contains(&type_only));
    assert!(!red_body_cone.affected.contains(&sibling));

    // 4. Interface edit on `ModA.reducibleDef`: invalidates BOTH `typeOnlyRed` and `unfoldsRed` + `leaf`,
    //    while bypassing `unrelatedSibling`, `thm`, `opq`, `usesThm`, `usesOpq`!
    let red_iface_cone = graph
        .compute_invalidation_cone(
            red,
            ChangeClass::Interface,
            None,
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert!(red_iface_cone.affected.contains(&type_only));
    assert!(red_iface_cone.affected.contains(&unfolds));
    assert!(red_iface_cone.affected.contains(&leaf));
    assert!(!red_iface_cone.affected.contains(&sibling));

    // 5. Targeted Option change (`pp.all`) only invalidates `typeOnlyRed` (which declared reading it).
    let opt_cone = graph
        .compute_invalidation_cone(
            red,
            ChangeClass::Options,
            Some(&n(&["pp", "all"])),
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(opt_cone.affected, vec![red, type_only]);

    // 6. OpaqueBarrier edge conservatively propagates even ChangeClass::Proof on a Theorem!
    let mut barrier_in = base_input(
        &["ModB", "opaqueBarrierUser"],
        "stmt_ob",
        Some("ob"),
        BodyClass::Theorem,
    );
    barrier_in.dep_edges.push(DeclDepEdge {
        dependency: thm,
        kind: DependencyEdgeKind::OpaqueBarrier,
    });
    let barrier = graph.insert_input(barrier_in, Some(n(&["ModB"]))).unwrap();
    let barrier_cone = graph
        .compute_invalidation_cone(
            thm,
            ChangeClass::Proof,
            None,
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(barrier_cone.affected, vec![thm, barrier]);

    // 7. `explain_rebuild` compares Reference file-cone (all of ModA, ModB, ModC) vs
    //    native true-cone (`reducibleDef`, `unfoldsRed`, `leaf`), giving exact causal chain.
    let dual = graph
        .explain_rebuild(
            red,
            ChangeClass::Body,
            None,
            &n(&["ModC", "leaf"]),
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(dual.target_explain.cache, CacheOutcome::Miss);
    assert_eq!(dual.target_explain.chain, vec![red, unfolds, leaf]);
    assert!(
        dual.reference_file_cone
            .contains(&n(&["ModA", "unrelatedSibling"]))
    );
    assert!(
        dual.bypassed_declarations
            .contains(&n(&["ModA", "unrelatedSibling"]))
    );
    assert!(
        dual.bypassed_declarations
            .contains(&n(&["ModB", "typeOnlyRed"]))
    );

    let hit_explain = graph
        .explain_rebuild(
            red,
            ChangeClass::Body,
            None,
            &n(&["ModB", "typeOnlyRed"]),
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(hit_explain.target_explain.cache, CacheOutcome::Hit);
    assert!(hit_explain.target_explain.chain.is_empty());

    // 8. Early cutoff: recompute `ModA.reducibleDef` (value changes), then `ModB.unfoldsRed`
    //    recomputes to the SAME `(statement_hash, value_hash)` -> `ModC.leaf` is SKIPPED!
    let report = graph
        .recompute_with_early_cutoff(
            red,
            ChangeClass::Body,
            None,
            None,
            LedgerLimits::default(),
            &mut || false,
            |old, remapped| {
                let mut edges = old.dep_edges.clone();
                for e in &mut edges {
                    if let Some(&new_dep) = remapped.get(&e.dependency) {
                        e.dependency = new_dep;
                    }
                }
                let new_val = if old.record.name == n(&["ModA", "reducibleDef"]) {
                    Some(d("red_v2_changed"))
                } else {
                    // `ModB.unfoldsRed` produces identical semantic output despite new input hash!
                    old.value_hash
                };
                Ok(DeclRecordInput {
                    name: old.record.name.clone(),
                    statement_hash: old.record.statement_hash,
                    value_hash: new_val,
                    body_class: old.record.body_class,
                    dep_edges: edges,
                    options_hash: DeclRecordInput::options_digest(&KVMap::new()),
                    read_options: old.read_options.clone(),
                    epoch: old.record.epoch,
                    mode: old.record.mode,
                })
            },
        )
        .unwrap();
    assert_eq!(
        report.recomputed,
        vec![n(&["ModA", "reducibleDef"]), n(&["ModB", "unfoldsRed"])]
    );
    assert_eq!(report.cut_off, vec![n(&["ModB", "unfoldsRed"])]);
    assert_eq!(report.skipped_by_cutoff, vec![n(&["ModC", "leaf"])]);

    // 9. Follow-up edit AFTER early cutoff: changing `ModB.unfoldsRed`'s Interface
    //    MUST STILL invalidate `ModC.leaf` even though `ModC.leaf` was skipped in step 8!
    let unfolds_v2 = graph
        .get_active(&n(&["ModB", "unfoldsRed"]))
        .unwrap()
        .record
        .hash;
    let followup_cone = graph
        .compute_invalidation_cone(
            unfolds_v2,
            ChangeClass::Interface,
            None,
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(followup_cone.affected, vec![unfolds_v2, leaf]);
}

#[test]
fn five_plane_t0_eviction_fl_inv_05_and_crash_recovery_disk_cas_kill_all_mutants() {
    let dir = unique_temp_dir("crash_recovery");
    let mut disk = DiskCasStore::open_and_recover(&dir, LedgerLimits::default()).unwrap();
    assert_eq!(disk.generation(), 0);
    assert_eq!(disk.swept_staging_files(), 0);

    // 1. Trust plane T0 root (must carry receipt_digest; never sole-copy evicted).
    let trust_cand = CasCandidate::from_bytes(
        LedgerPlane::Trust,
        RetentionTier::T0TrustedRoot,
        Epoch(432),
        Mode::Sound,
        100,
        10,
        b"kernel_consensus_receipt_bytes".to_vec(),
    );
    // Mutant kill: Trust-plane promotion without receipt_digest is rejected & quarantined.
    assert!(matches!(
        disk.promote_and_commit(trust_cand.clone(), 0, |_| Ok(ValidationEvidence {
            validator_id: "test".to_owned(),
            receipt_digest: None,
        })),
        Err(LedgerError::ValidationRejected(_))
    ));
    assert_eq!(disk.generation(), 0);
    assert_eq!(disk.store().quarantine_records().len(), 1);

    // Valid Trust T0 promotion succeeds.
    let trust_entry = disk
        .promote_and_commit(trust_cand, 0, |_| {
            Ok(ValidationEvidence {
                validator_id: "crucible+fln-checker".to_owned(),
                receipt_digest: Some(d("receipt_001")),
            })
        })
        .unwrap();
    assert_eq!(disk.generation(), 1);

    // Mutant kill: Stale generation publication is refused.
    let lang_cand = CasCandidate::from_bytes(
        LedgerPlane::Language,
        RetentionTier::T1ExpensiveReusable,
        Epoch(432),
        Mode::Sound,
        50,
        5,
        b"elaborated_decl_payload".to_vec(),
    );
    assert_eq!(
        disk.promote_and_commit(lang_cand.clone(), 0, |_| Ok(ValidationEvidence {
            validator_id: "elab".to_owned(),
            receipt_digest: None,
        })),
        Err(LedgerError::StaleGeneration {
            expected: 0,
            actual: 1
        })
    );
    let lang_entry = disk
        .promote_and_commit(lang_cand, 1, |_| {
            Ok(ValidationEvidence {
                validator_id: "elab".to_owned(),
                receipt_digest: None,
            })
        })
        .unwrap();
    assert_eq!(disk.generation(), 2);

    // Service-plane T4 hover artifact.
    let svc_cand = CasCandidate::from_bytes(
        LedgerPlane::Service,
        RetentionTier::T4Observational,
        Epoch(432),
        Mode::Sound,
        1,
        0,
        vec![0xAB; 256],
    );
    let svc_entry = disk
        .promote_and_commit(svc_cand, 2, |_| {
            Ok(ValidationEvidence {
                validator_id: "lantern-hover".to_owned(),
                receipt_digest: None,
            })
        })
        .unwrap();
    assert_eq!(disk.generation(), 3);

    // Mutant kill: Poisoned/tampered bytes cannot pass promote_candidate.
    let mut poisoned = CasCandidate::from_bytes(
        LedgerPlane::Build,
        RetentionTier::T2Interactive,
        Epoch(432),
        Mode::Sound,
        10,
        1,
        b"honest_flbc".to_vec(),
    );
    poisoned.bytes[0] ^= 0xff;
    assert!(matches!(
        disk.promote_and_commit(poisoned, 3, |_| Ok(ValidationEvidence {
            validator_id: "ok".to_owned(),
            receipt_digest: None,
        })),
        Err(LedgerError::HashMismatch { .. })
    ));

    // Five-plane eviction: evicting Service leaves Trust & Language intact.
    let evicted_svc = disk.store_mut().evict_plane(LedgerPlane::Service);
    assert_eq!(evicted_svc, vec![svc_entry.hash]);
    assert!(disk.store().get(&svc_entry.hash).is_none());
    assert!(disk.store().get(&trust_entry.hash).is_some());
    assert!(disk.store().get(&lang_entry.hash).is_some());
    disk.flush_manifest().unwrap();

    // Even under `budget_bytes = 0`, T0TrustedRoot is NEVER sole-copy evicted!
    let mut mem_copy = disk.store().clone();
    let ev_report = mem_copy.evict_to_budget(0);
    assert_eq!(ev_report.evicted, vec![lang_entry.hash]);
    assert!(mem_copy.get(&trust_entry.hash).is_some());
    assert_eq!(ev_report.retained_bytes, trust_entry.size_bytes);
    assert_eq!(ev_report.protected_t0_bytes, trust_entry.size_bytes);

    // Remote hydration: valid entry fetched, poisoned remote entry becomes miss + quarantine!
    let mut remote = BTreeMap::new();
    let good_remote = CasCandidate::from_bytes(
        LedgerPlane::Build,
        RetentionTier::T1ExpensiveReusable,
        Epoch(432),
        Mode::Sound,
        20,
        2,
        b"remote_good_index".to_vec(),
    );
    let mut bad_remote = CasCandidate::from_bytes(
        LedgerPlane::Build,
        RetentionTier::T1ExpensiveReusable,
        Epoch(432),
        Mode::Sound,
        20,
        2,
        b"remote_evil".to_vec(),
    );
    let bad_key = bad_remote.claimed_hash;
    bad_remote.bytes[0] ^= 0x55;
    remote.insert(good_remote.claimed_hash, good_remote.clone());
    remote.insert(bad_key, bad_remote);

    let sync_out = mem_copy.hydrate_remote(
        &[trust_entry.hash, good_remote.claimed_hash, bad_key],
        &remote,
        Epoch(432),
        Mode::Sound,
        |_| {
            Ok(ValidationEvidence {
                validator_id: "remote-sig".to_owned(),
                receipt_digest: None,
            })
        },
    );
    assert_eq!(
        sync_out,
        CacheSyncOutcome::Partial {
            fetched: 1,
            cached: 1,
            missing: 1
        }
    );
    assert!(mem_copy.get(&good_remote.claimed_hash).is_some());
    assert!(mem_copy.get(&bad_key).is_none());

    // Simulate crash on disk: plant 2 orphan staging `.tmp` files + corrupt the Language blob.
    fs::write(dir.join("staging").join("orphan-1.tmp"), b"half-written").unwrap();
    fs::write(dir.join("staging").join("orphan-2.tmp"), b"half-manifest").unwrap();
    let lang_hex = lang_entry.hash.to_hex();
    let lang_blob_path = dir
        .join("blobs")
        .join(&lang_hex[..2])
        .join(format!("{lang_hex}.blob"));
    fs::write(&lang_blob_path, b"CORRUPTED_ON_DISK").unwrap();

    drop(disk);
    let recovered = DiskCasStore::open_and_recover(&dir, LedgerLimits::default()).unwrap();
    assert_eq!(recovered.swept_staging_files(), 2);
    assert_eq!(recovered.generation(), 3);
    // Intact T0 Trust blob recovered cleanly; corrupted Language blob quarantined, never served!
    assert!(recovered.store().get(&trust_entry.hash).is_some());
    assert!(recovered.store().get(&lang_entry.hash).is_none());
    assert_eq!(recovered.store().quarantine_records().len(), 1);
    assert_eq!(
        recovered.store().quarantine_records()[0].claimed_hash,
        lang_entry.hash
    );

    // Clean up our own temp directory safely.
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rewrite_index_key_epoch_bridge_hermeticity_and_thread_determinism() {
    // 1. RewriteIndexKey binds all 7 dimensions.
    let base_key = RewriteIndexKey {
        simp_set_hash: [0x11; 32],
        builder_version: 1,
        schema_version: 1,
        epoch: Epoch(432),
        mode: Mode::Sound,
        cgse_policy_id: 7,
        logical_root: LogicalRoot(d("root_a")),
    };
    let k0 = base_key.digest();
    let mut keys = BTreeSet::new();
    keys.insert(k0);
    for mutated in [
        RewriteIndexKey {
            simp_set_hash: [0x22; 32],
            ..base_key
        },
        RewriteIndexKey {
            builder_version: 2,
            ..base_key
        },
        RewriteIndexKey {
            schema_version: 2,
            ..base_key
        },
        RewriteIndexKey {
            epoch: Epoch(433),
            ..base_key
        },
        RewriteIndexKey {
            mode: Mode::Frontier,
            ..base_key
        },
        RewriteIndexKey {
            cgse_policy_id: 8,
            ..base_key
        },
        RewriteIndexKey {
            logical_root: LogicalRoot(d("root_b")),
            ..base_key
        },
    ] {
        assert!(
            keys.insert(mutated.digest()),
            "RewriteIndexKey collision on dimension mutation"
        );
    }

    // 2. DemandNode hash determinism across read/effect order permutations.
    let d1 = DemandNodeInput {
        kind: DemandKind::Elaborate,
        impl_version: 1,
        plane: LedgerPlane::Language,
        retention: RetentionTier::T1ExpensiveReusable,
        epoch: Epoch(432),
        mode: Mode::Sound,
        inputs: vec![d("in1")],
        declared_reads: vec!["b.lean".to_owned(), "a.lean".to_owned()],
        declared_effects: vec!["x.olean".to_owned(), "a.olean".to_owned()],
        capability_digest: d("cap_0"),
        output_schema_version: 1,
        determinism: DeterminismClass::BitExact,
    }
    .build();
    let d2 = DemandNodeInput {
        kind: DemandKind::Elaborate,
        impl_version: 1,
        plane: LedgerPlane::Language,
        retention: RetentionTier::T1ExpensiveReusable,
        epoch: Epoch(432),
        mode: Mode::Sound,
        inputs: vec![d("in1")],
        declared_reads: vec!["a.lean".to_owned(), "b.lean".to_owned()],
        declared_effects: vec!["a.olean".to_owned(), "x.olean".to_owned()],
        capability_digest: d("cap_0"),
        output_schema_version: 1,
        determinism: DeterminismClass::BitExact,
    }
    .build();
    assert_eq!(d1.hash, d2.hash);

    // 3. Conservative EpochBridge: untouched subgraph bridges; anything transitively
    //    touching a changed declaration or changed option invalidates.
    let mut graph = LedgerGraph::new();
    let a = graph
        .insert_input(
            base_input(&["Clean", "a"], "sa", Some("va"), BodyClass::Definition),
            None,
        )
        .unwrap();
    let mut b_in = base_input(&["Clean", "b"], "sb", Some("vb"), BodyClass::Theorem);
    b_in.dep_edges.push(DeclDepEdge {
        dependency: a,
        kind: DependencyEdgeKind::ReadsType,
    });
    let b = graph.insert_input(b_in, None).unwrap();

    let dirty_root = graph
        .insert_input(
            base_input(&["Dirty", "root"], "sd", Some("vd"), BodyClass::Definition),
            None,
        )
        .unwrap();
    let mut dirty_child_in = base_input(&["Dirty", "child"], "sc", Some("vc"), BodyClass::Theorem);
    dirty_child_in.dep_edges.push(DeclDepEdge {
        dependency: dirty_root,
        kind: DependencyEdgeKind::ReadsType,
    });
    let dirty_child = graph.insert_input(dirty_child_in, None).unwrap();

    let mut census = EpochDeltaCensus::default();
    census.changed_declarations.insert(n(&["Dirty", "root"]));
    let bridge = compute_epoch_bridge(&graph, Epoch(432), Epoch(433), &census);
    assert!(bridge.bridged.contains(&a));
    assert!(bridge.bridged.contains(&b));
    assert!(bridge.invalidated.contains(&dirty_root));
    assert!(bridge.invalidated.contains(&dirty_child));

    // Global ABI break invalidates everything.
    census.global_abi_break = true;
    let global_bridge = compute_epoch_bridge(&graph, Epoch(432), Epoch(433), &census);
    assert!(global_bridge.bridged.is_empty());
    assert_eq!(global_bridge.invalidated.len(), 4);

    // 4. Hermeticity ladder H0-H4.
    assert_eq!(
        assess_hermeticity(BuildEnvironmentFacts::default()),
        HermeticityLevel::None
    );
    assert_eq!(
        assess_hermeticity(BuildEnvironmentFacts {
            inputs_content_addressed: true,
            ..Default::default()
        }),
        HermeticityLevel::ContentAddressed
    );
    assert_eq!(
        assess_hermeticity(BuildEnvironmentFacts {
            inputs_content_addressed: true,
            environment_declared: true,
            ..Default::default()
        }),
        HermeticityLevel::EnvironmentDeclared
    );
    assert_eq!(
        assess_hermeticity(BuildEnvironmentFacts {
            inputs_content_addressed: true,
            environment_declared: true,
            undeclared_effects_denied: true,
            air_gapped_reproducible: false,
        }),
        HermeticityLevel::EffectTracked
    );
    assert_eq!(
        assess_hermeticity(BuildEnvironmentFacts {
            inputs_content_addressed: true,
            environment_declared: true,
            undeclared_effects_denied: true,
            air_gapped_reproducible: true,
        }),
        HermeticityLevel::Reproducible
    );

    // 5. FL-INV-01 thread determinism across 1/8/32 threads for LogicalRoot + invalidation cone.
    let expected_root = graph.logical_root(None);
    let expected_cone = graph
        .compute_invalidation_cone(
            dirty_root,
            ChangeClass::Interface,
            None,
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    for threads in [1usize, 8, 32] {
        let results: Vec<(LogicalRoot, Vec<Digest>)> = thread::scope(|scope| {
            (0..threads)
                .map(|_| {
                    scope.spawn(|| {
                        let r = graph.logical_root(None);
                        let c = graph
                            .compute_invalidation_cone(
                                dirty_root,
                                ChangeClass::Interface,
                                None,
                                LedgerLimits::default(),
                                &mut || false,
                            )
                            .unwrap();
                        (r, c.affected)
                    })
                })
                .collect::<Vec<_>>()
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect()
        });
        for (r, c) in results {
            assert_eq!(r, expected_root);
            assert_eq!(c, expected_cone.affected);
        }
    }
    let _ = CasStore::new();
}

#[test]
fn fresh_eyes_regressions_transitive_option_propagation_and_oversized_recovery_bounds() {
    // 1. Transitive option propagation: `root -> optReader (reads pp.all) -> downstream (ReadsType optReader,
    //    does NOT read pp.all)`. Changing `pp.all` invalidates `optReader`, whose output may change, so
    //    `downstream` MUST be included in the invalidation cone (whereas an unrelated sibling is bypassed).
    let mut graph = LedgerGraph::new();
    let root = graph
        .insert_input(
            base_input(
                &["OptMod", "root"],
                "s_root",
                Some("v_root"),
                BodyClass::Definition,
            ),
            Some(n(&["OptMod"])),
        )
        .unwrap();
    let mut reader_in = base_input(
        &["OptMod", "optReader"],
        "s_reader",
        Some("v_reader"),
        BodyClass::Theorem,
    );
    reader_in.dep_edges.push(DeclDepEdge {
        dependency: root,
        kind: DependencyEdgeKind::ReadsType,
    });
    reader_in.read_options.push(n(&["pp", "all"]));
    let reader = graph.insert_input(reader_in, Some(n(&["OptMod"]))).unwrap();

    let mut downstream_in = base_input(
        &["OptMod", "downstream"],
        "s_down",
        Some("v_down"),
        BodyClass::Theorem,
    );
    downstream_in.dep_edges.push(DeclDepEdge {
        dependency: reader,
        kind: DependencyEdgeKind::ReadsType,
    });
    let downstream = graph
        .insert_input(downstream_in, Some(n(&["OptMod"])))
        .unwrap();

    let mut non_reader_in = base_input(
        &["OptMod", "nonReader"],
        "s_non",
        Some("v_non"),
        BodyClass::Theorem,
    );
    non_reader_in.dep_edges.push(DeclDepEdge {
        dependency: root,
        kind: DependencyEdgeKind::ReadsType,
    });
    let non_reader = graph
        .insert_input(non_reader_in, Some(n(&["OptMod"])))
        .unwrap();

    let cone = graph
        .compute_invalidation_cone(
            root,
            ChangeClass::Options,
            Some(&n(&["pp", "all"])),
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(cone.affected, vec![root, reader, downstream]);
    assert!(!cone.affected.contains(&non_reader));

    // 2. DiskCasStore::open_and_recover checks manifest/blob sizes via metadata BEFORE reading.
    let dir = unique_temp_dir("oversized_recovery");
    let mut disk = DiskCasStore::open_and_recover(&dir, LedgerLimits::default()).unwrap();
    let small_cand = CasCandidate::from_bytes(
        LedgerPlane::Build,
        RetentionTier::T2Interactive,
        Epoch(432),
        Mode::Sound,
        5,
        1,
        vec![0xCD; 512],
    );
    let entry = disk
        .promote_and_commit(small_cand, 0, |_| {
            Ok(ValidationEvidence {
                validator_id: "ok".to_owned(),
                receipt_digest: None,
            })
        })
        .unwrap();
    drop(disk);

    // Manifest size > max_bytes returns typed ByteLimit cleanly.
    let tiny_limits = LedgerLimits {
        max_bytes: 16,
        ..LedgerLimits::default()
    };
    assert_eq!(
        DiskCasStore::open_and_recover(&dir, tiny_limits).unwrap_err(),
        LedgerError::Inconclusive(LedgerInconclusive::ByteLimit)
    );

    // Manifest fits (e.g. <= 400 bytes), but 512-byte blob exceeds max_bytes -> quarantined without OOM.
    let blob_cap_limits = LedgerLimits {
        max_bytes: 400,
        ..LedgerLimits::default()
    };
    let recovered = DiskCasStore::open_and_recover(&dir, blob_cap_limits).unwrap();
    assert!(recovered.store().get(&entry.hash).is_none());
    assert_eq!(recovered.store().quarantine_records().len(), 1);
    assert!(
        recovered.store().quarantine_records()[0]
            .reason
            .contains("exceeds byte limit")
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn multi_edge_change_class_escalation_and_option_epoch_cutoff_never_skip_required_rebuilds() {
    // 1. Multi-edge escalation: `A` (Definition, Body change) -> `B` via BOTH `ReadsValue`
    //    (weaker: propagates `Body`) AND `Unfolds` (stronger: propagates `Interface`), and
    //    `C` depends on `B` via `ReadsType`. Because `ReadsValue < Unfolds` in BTreeSet order,
    //    visiting `B` only once with `Body` would silently drop `C`.
    let mut graph = LedgerGraph::new();
    let a = graph
        .insert_input(
            base_input(&["Esc", "a"], "sa", Some("va"), BodyClass::Definition),
            Some(n(&["Esc"])),
        )
        .unwrap();
    let mut b_in = base_input(&["Esc", "b"], "sb", Some("vb"), BodyClass::Definition);
    b_in.dep_edges.push(DeclDepEdge {
        dependency: a,
        kind: DependencyEdgeKind::ReadsValue,
    });
    b_in.dep_edges.push(DeclDepEdge {
        dependency: a,
        kind: DependencyEdgeKind::Unfolds,
    });
    let b = graph.insert_input(b_in, Some(n(&["Esc"]))).unwrap();
    let mut c_in = base_input(&["Esc", "c"], "sc", Some("vc"), BodyClass::Theorem);
    c_in.dep_edges.push(DeclDepEdge {
        dependency: b,
        kind: DependencyEdgeKind::ReadsType,
    });
    let c = graph.insert_input(c_in, Some(n(&["Esc"]))).unwrap();

    let cone = graph
        .compute_invalidation_cone(
            a,
            ChangeClass::Body,
            None,
            LedgerLimits::default(),
            &mut || false,
        )
        .unwrap();
    assert_eq!(
        cone.affected,
        vec![a, b, c],
        "stronger Unfolds->Interface edge must re-propagate out of B to C"
    );

    // 2. Options early cutoff: `root` cuts off (same statement+value hash), while downstream
    //    `opt_child` directly reads the changed option `pp.all`. `opt_child` MUST still be
    //    recomputed instead of skipped by cutoff.
    let mut opt_graph = LedgerGraph::new();
    let mut root_in = base_input(&["OptCut", "root"], "sr", Some("vr"), BodyClass::Definition);
    root_in.read_options.push(n(&["pp", "all"]));
    let root = opt_graph.insert_input(root_in, None).unwrap();

    let mut child_in = base_input(
        &["OptCut", "opt_child"],
        "sc",
        Some("vc"),
        BodyClass::Theorem,
    );
    child_in.dep_edges.push(DeclDepEdge {
        dependency: root,
        kind: DependencyEdgeKind::ReadsType,
    });
    child_in.read_options.push(n(&["pp", "all"]));
    let child = opt_graph.insert_input(child_in, None).unwrap();

    let mut grand_in = base_input(&["OptCut", "grand"], "sg", Some("vg"), BodyClass::Theorem);
    grand_in.dep_edges.push(DeclDepEdge {
        dependency: child,
        kind: DependencyEdgeKind::ReadsType,
    });
    let _grand = opt_graph.insert_input(grand_in, None).unwrap();

    let report = opt_graph
        .recompute_with_early_cutoff(
            root,
            ChangeClass::Options,
            Some(&n(&["pp", "all"])),
            None,
            LedgerLimits::default(),
            &mut || false,
            |entry, _map| {
                // `root` produces identical hashes (cuts off!), while `opt_child` changes under the option.
                let mut rebuilt = base_input(
                    &[
                        "OptCut",
                        &entry.record.name.to_display_string()["OptCut.".len()..],
                    ],
                    if entry.record.name == n(&["OptCut", "opt_child"]) {
                        "sc_changed"
                    } else if entry.record.name == n(&["OptCut", "root"]) {
                        "sr"
                    } else {
                        "sg"
                    },
                    entry.value_hash.map(|_| {
                        if entry.record.name == n(&["OptCut", "root"]) {
                            "vr"
                        } else {
                            "v_rebuilt"
                        }
                    }),
                    entry.record.body_class,
                );
                rebuilt.dep_edges = entry.dep_edges.clone();
                rebuilt.read_options = entry.read_options.clone();
                Ok(rebuilt)
            },
        )
        .unwrap();
    assert!(
        report.cut_off.contains(&n(&["OptCut", "root"])),
        "root itself cut off"
    );
    assert!(
        report.recomputed.contains(&n(&["OptCut", "opt_child"])),
        "opt_child directly reads the changed option and must not be skipped by root cutoff"
    );
    assert!(
        report.recomputed.contains(&n(&["OptCut", "grand"])),
        "grand depends on changed opt_child and must also recompute"
    );

    // 3. EpochBump early cutoff: even when `root` keeps identical hashes, downstream nodes
    //    still sit on the old epoch and must be recomputed.
    let epoch_report = opt_graph
        .recompute_with_early_cutoff(
            root,
            ChangeClass::EpochBump,
            None,
            None,
            LedgerLimits::default(),
            &mut || false,
            |entry, _map| {
                let mut rebuilt = base_input(
                    &[
                        "OptCut",
                        &entry.record.name.to_display_string()["OptCut.".len()..],
                    ],
                    "sr",
                    None,
                    entry.record.body_class,
                );
                rebuilt.epoch = Epoch(433);
                rebuilt.statement_hash = entry.record.statement_hash;
                rebuilt.value_hash = entry.value_hash;
                rebuilt.dep_edges = entry.dep_edges.clone();
                rebuilt.read_options = entry.read_options.clone();
                Ok(rebuilt)
            },
        )
        .unwrap();
    assert!(epoch_report.skipped_by_cutoff.is_empty());
    assert_eq!(epoch_report.recomputed.len(), 3);
}

#[test]
fn disk_cas_writer_lock_read_only_view_and_reclaiming_flush() {
    let dir = unique_temp_dir("view_lock_reclaim");
    let limits = LedgerLimits::default();
    let evidence = |_: &CasCandidate| -> Result<ValidationEvidence, String> {
        Ok(ValidationEvidence {
            validator_id: "test".to_owned(),
            receipt_digest: None,
        })
    };
    let blob = |digest: Digest| {
        let hex = digest.to_hex();
        dir.join("blobs")
            .join(&hex[..2])
            .join(format!("{hex}.blob"))
    };

    // A view of a directory that holds no cache is an empty ledger, and creates nothing.
    let absent = dir.join("absent");
    let empty = DiskCasView::open_read_only(&absent, limits).unwrap();
    assert_eq!((empty.store().len(), empty.generation()), (0, 0));
    assert!(!absent.exists(), "a read-only view created a directory");

    // The writer holds the exclusive lock for as long as the store is open.
    let mut disk = DiskCasStore::open_and_recover(&dir, limits).unwrap();
    let probe = fs::File::open(dir.join(WRITER_LOCK_FILE_NAME)).unwrap();
    assert!(
        matches!(probe.try_lock(), Err(fs::TryLockError::WouldBlock)),
        "a second writer could take the lock while the first is open"
    );
    let keep = disk
        .promote_and_commit(
            CasCandidate::from_bytes(
                LedgerPlane::Build,
                RetentionTier::T1ExpensiveReusable,
                Epoch(1),
                Mode::Sound,
                10,
                1,
                b"kept-build-product".to_vec(),
            ),
            0,
            evidence,
        )
        .unwrap();
    let evict = disk
        .promote_and_commit(
            CasCandidate::from_bytes(
                LedgerPlane::Service,
                RetentionTier::T4Observational,
                Epoch(1),
                Mode::Sound,
                1,
                0,
                b"evictable-telemetry".to_vec(),
            ),
            1,
            evidence,
        )
        .unwrap();

    // An interrupted put's blob that no manifest names, a file that is not a blob, and a
    // staging leftover.
    let orphan_bytes = b"blob-of-an-interrupted-put".to_vec();
    let orphan = blob(hash(Domain::ArtifactProduct, &orphan_bytes));
    fs::create_dir_all(orphan.parent().unwrap()).unwrap();
    fs::write(&orphan, &orphan_bytes).unwrap();
    let stranger = orphan.with_file_name("notes.txt");
    fs::write(&stranger, b"not a blob").unwrap();
    let leftover = dir.join("staging").join("blob-interrupted.tmp");
    fs::write(&leftover, b"half-written").unwrap();

    // A view reads while the writer is open (no waiting), verifies the committed entries,
    // counts the staging leftover, and changes nothing.
    let view = DiskCasView::open_read_only(&dir, limits).unwrap();
    assert_eq!(view.generation(), disk.generation());
    assert_eq!(view.store().len(), 2);
    assert_eq!(view.staging_files(), 1);
    assert!(leftover.exists() && orphan.exists() && stranger.exists());

    // Evicting and then flushing deletes the evicted blob and the orphan, nothing else.
    assert_eq!(
        disk.store_mut().evict_plane(LedgerPlane::Service),
        vec![evict.hash]
    );
    let report = disk.flush_manifest_and_reclaim().unwrap();
    assert_eq!(report.blob_files, 2, "{report:?}");
    assert_eq!(
        report.bytes,
        evict.size_bytes + orphan_bytes.len() as u64,
        "{report:?}"
    );
    assert!(!blob(evict.hash).exists() && !orphan.exists());
    assert!(blob(keep.hash).exists(), "a live blob was reclaimed");
    assert!(stranger.exists(), "a file that is not a blob was deleted");
    let after = DiskCasView::open_read_only(&dir, limits).unwrap();
    assert_eq!(after.store().len(), 1);
    assert!(after.store().quarantine_records().is_empty());

    // Dropping the store releases the lock; the next writer sweeps the staging leftover.
    drop(disk);
    probe
        .try_lock()
        .expect("dropping the store releases the writer lock");
    probe.unlock().unwrap();
    drop(DiskCasStore::open_and_recover(&dir, limits).unwrap());
    assert!(!leftover.exists(), "the next writer did not sweep staging");

    // A corrupt blob is quarantined by recovery and kept by the reclaim of the store that
    // quarantined it, so its bytes stay inspectable; the following writer reclaims it.
    fs::write(blob(keep.hash), b"corrupted bytes").unwrap();
    let quarantining = DiskCasStore::open_and_recover(&dir, limits).unwrap();
    assert_eq!(quarantining.store().quarantine_records().len(), 1);
    assert_eq!(
        quarantining
            .flush_manifest_and_reclaim()
            .unwrap()
            .blob_files,
        0
    );
    assert!(blob(keep.hash).exists(), "a quarantined blob was deleted");
    drop(quarantining);
    let next = DiskCasStore::open_and_recover(&dir, limits).unwrap();
    assert_eq!(next.flush_manifest_and_reclaim().unwrap().blob_files, 1);
    assert!(!blob(keep.hash).exists());
    drop(next);
    let _ = fs::remove_dir_all(&dir);
}
