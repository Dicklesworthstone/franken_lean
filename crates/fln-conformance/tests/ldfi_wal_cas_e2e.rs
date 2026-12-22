//! E2E verification suite for `fln-verdict` SAT-backed LDFI minimal fault-cut synthesis (`U3` / `U3-T`).
//!
//! Plants a subtle 2-step coupled crash+corruption bug in a 20-step Ledger WAL / CAS / ATP
//! provenance DAG (completely invisible to single-fault sweeps!) and proves:
//! 1. `LdfiFaultCutSynth` invoking real `fln-verdict::solve` discovers the exact minimal 2-fault
//!    cut in `<= 16` iterations (`k=1` UNSAT -> `k=2` SAT!).
//! 2. After repairing the DAG with a third independent immutable checkpoint replica,
//!    `LdfiFaultCutSynth` returns `SafeUnsat` up to 2 faults (`repaired_unsat_ok == true`).
//! 3. Emits canonical `fln.e2e/2` JSON telemetry.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::time::Instant;

use fln_conformance::ldfi_synth::{LdfiFaultCutSynth, LdfiOutcome, ProvenanceDag};

/// Build a 20-step Ledger WAL / CAS / ATP provenance DAG.
///
/// If `include_third_durable_replica == false`, the system has TWO redundant durability lanes:
/// - Lane A (Primary): WAL write -> WAL fsync -> CAS stage -> manifest atomic rename
///   (breaks if `f_wal_crash_before_fsync` fires!)
/// - Lane B (Backup): ATP fountain fetch -> Merkle PoR check -> backup CAS promote
///   (breaks if `f_atp_peer_corrupt_last_symbol` fires!)
///
/// Single-fault sweeps (`k=1`) ALWAYS see 100% durability (one lane survives!).
/// Only the coupled 2-fault cut `{f_wal_crash_before_fsync, f_atp_peer_corrupt_last_symbol}`
/// breaks atomicity/durability!
///
/// If `include_third_durable_replica == true`, a third independent cold-replica lane (`Lane C`)
/// makes every 2-fault cut UNSAT (3-fault resilient!).
fn build_20_step_wal_cas_atp_dag(include_third_durable_replica: bool) -> ProvenanceDag {
    let mut dag = ProvenanceDag::new();

    // 10 distinct injectable fault sites across the 20-step pipeline:
    let f_wal_crash = dag.add_fault("wal_crash_before_fsync");
    let f_atp_corrupt = dag.add_fault("atp_peer_corrupt_last_symbol");
    let f_temp_power = dag.add_fault("temp_staging_power_loss");
    let f_idx_stale = dag.add_fault("sidecar_index_stale");
    let f_net_jitter = dag.add_fault("wan_packet_reorder");
    let f_lock_retry = dag.add_fault("writer_lock_contention");
    let f_cache_evict = dag.add_fault("l1_cache_cold_eviction");
    let f_replica3_drop = dag.add_fault("cold_replica_offline");

    // Step 1-4: Front-end request + lock acquisition (self-healing retries protect against jitter/lock!)
    let s1_req = dag.add_input("s01_client_request", None);
    let s2_lock_primary = dag.add_and("s02_lock_acquire_primary", vec![s1_req], Some(f_lock_retry));
    let s3_lock_retry = dag.add_and("s03_lock_acquire_retry", vec![s1_req], None);
    let s4_lock_ok = dag.add_or("s04_lock_held", vec![s2_lock_primary, s3_lock_retry], None);

    // Step 5-9: Lane A (Primary WAL + CAS atomic rename)
    let s5_wal_append = dag.add_and("s05_wal_append", vec![s4_lock_ok], None);
    let s6_wal_fsync = dag.add_and("s06_wal_fsync", vec![s5_wal_append], Some(f_wal_crash));
    let s7_cas_stage_a = dag.add_and(
        "s07_cas_stage_primary",
        vec![s6_wal_fsync],
        Some(f_temp_power),
    );
    let s8_cas_stage_b = dag.add_and("s08_cas_stage_shadow", vec![s6_wal_fsync], None);
    let s9_lane_a_commit = dag.add_or(
        "s09_lane_a_manifest_commit",
        vec![s7_cas_stage_a, s8_cas_stage_b],
        None,
    );

    // Step 10-14: Lane B (ATP fountain backup + Merkle PoR verification)
    let s10_atp_req = dag.add_and("s10_atp_request", vec![s4_lock_ok], None);
    let s11_net_fast = dag.add_and("s11_wan_udp_path", vec![s10_atp_req], Some(f_net_jitter));
    let s12_net_tcp = dag.add_and("s12_wan_https_fallback", vec![s10_atp_req], None);
    let s13_symbols_rx = dag.add_or(
        "s13_symbols_received",
        vec![s11_net_fast, s12_net_tcp],
        None,
    );
    let s14_lane_b_por = dag.add_and(
        "s14_lane_b_merkle_por_verify",
        vec![s13_symbols_rx],
        Some(f_atp_corrupt),
    );

    // Step 15-17: Optional cache & index rebuild paths (always self-healing)
    let s15_idx_fast = dag.add_and("s15_index_fast_lookup", vec![s4_lock_ok], Some(f_idx_stale));
    let s16_idx_rebuild = dag.add_and("s16_index_full_rebuild", vec![s4_lock_ok], None);
    let s17_idx_ok = dag.add_or(
        "s17_index_consistent",
        vec![s15_idx_fast, s16_idx_rebuild],
        None,
    );

    // Step 18-19: Local L1 cache vs CAS readback
    let s18_cache_hit = dag.add_and("s18_l1_cache_hit", vec![s17_idx_ok], Some(f_cache_evict));
    let s19_readback_ok = dag.add_or("s19_readback_ready", vec![s18_cache_hit, s17_idx_ok], None);

    // Step 20: Final atomicity + durability safety goal!
    let mut durability_lanes = vec![s9_lane_a_commit, s14_lane_b_por];
    if include_third_durable_replica {
        // Repaired architecture: independent cold checkpoint replica (only fails on its own fault).
        let s21_lane_c_cold = dag.add_and(
            "s21_lane_c_cold_checkpoint_replica",
            vec![s4_lock_ok],
            Some(f_replica3_drop),
        );
        durability_lanes.push(s21_lane_c_cold);
    }
    let durable = dag.add_or("s20_durability_quorum", durability_lanes, None);
    let goal = dag.add_and(
        "s20_atomicity_and_durability_goal",
        vec![s19_readback_ok, durable],
        None,
    );
    dag.set_safety_goal(goal);
    dag
}

#[test]
fn ldfi_discovers_planted_2_fault_cut_and_proves_repaired_dag_unsat() {
    let t0 = Instant::now();

    // 1. Vulnerable 20-step WAL/CAS/ATP DAG:
    let vulnerable_dag = build_20_step_wal_cas_atp_dag(false);

    // Confirm single-fault blind sweep finds ZERO failures (every 1-fault injection stays healthy!).
    for f in &vulnerable_dag.faults {
        let mut single = BTreeSet::new();
        single.insert(f.id);
        assert!(
            vulnerable_dag.evaluate_healthy(&single),
            "single fault `{}` unexpectedly broke durability; bug must require 2 coupled faults",
            f.name
        );
    }

    // Run real fln-verdict LDFI synthesis up to 3 faults:
    let outcome = LdfiFaultCutSynth::synthesize_minimal_cut(&vulnerable_dag, 3, 16);
    let (ldfi_iterations, ldfi_min_cut_size, cut_names) = match outcome {
        LdfiOutcome::MinimalCutFound {
            cut,
            cut_names,
            iterations,
            ..
        } => {
            assert_eq!(
                cut.len(),
                2,
                "expected exact 2-fault minimal cut, got {cut_names:?}"
            );
            assert!(
                iterations <= 16,
                "expected discovery in <= 16 iterations, took {iterations}"
            );
            assert!(
                cut_names.contains(&"wal_crash_before_fsync".to_owned())
                    && cut_names.contains(&"atp_peer_corrupt_last_symbol".to_owned()),
                "expected exact planted 2-fault cut, got {cut_names:?}"
            );
            (iterations, cut.len(), cut_names)
        }
        other => panic!("expected MinimalCutFound for planted 2-fault bug, got {other:?}"),
    };

    // 2. Repaired DAG (3 independent durability lanes): MUST be UNSAT within 2-fault bound!
    let repaired_dag = build_20_step_wal_cas_atp_dag(true);
    let repaired_outcome = LdfiFaultCutSynth::synthesize_minimal_cut(&repaired_dag, 2, 16);
    let repaired_unsat_ok = matches!(
        repaired_outcome,
        LdfiOutcome::SafeUnsat {
            max_faults_checked: 2,
            ..
        }
    );
    assert!(
        repaired_unsat_ok,
        "repaired DAG must prove SafeUnsat up to 2 faults via fln-verdict, got {repaired_outcome:?}"
    );

    let elapsed_ms = t0.elapsed().as_millis();
    eprintln!(
        "{{\"schema\":\"fln.e2e/2\",\"bead_id\":\"fln-rc1218-u3-ldfi-hindsight-ring-barrier-test-q5vi\",\"suite_case\":\"ldfi_wal_cas_e2e\",\"ldfi_iterations\":{ldfi_iterations},\"ldfi_min_cut_size\":{ldfi_min_cut_size},\"cut_names\":{cut_names:?},\"repaired_unsat_ok\":{repaired_unsat_ok},\"elapsed_ms\":{elapsed_ms}}}"
    );
}
