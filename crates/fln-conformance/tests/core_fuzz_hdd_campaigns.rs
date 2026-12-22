//! Verification suite for budgeted product fuzz targets (`fln-olean`, `fln-kernel`/`fln-checker`,
//! `fln-parse`/`fln-elab`, `fln-comp`/`fln-vm`), Hierarchical Delta Debugging (HDD), T5 Concolic
//! branch-frontier guard solving, Family 27 Submodular corpus minimization, and 12/12
//! `ci/CAMPAIGN_OWNER_MATRIX.txt` activation (beads `fln-rc1218-bridge-program-gtxv.11` & `.12`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use fln_conformance::fuzz_campaigns::{
    minimize_corpus_submodular, run_all_12_matrix_adapters,
    run_deep_4_branch_concolic_differential, run_planted_bug_controls_4_domains,
    verify_seed_replay_determinism,
};

#[test]
fn planted_bugs_in_all_4_domains_are_found_within_500_seeds_and_shrunk_by_hdd() {
    let (c_olean, c_kernel, c_elab, c_vm, shrunk_lines, shrunk_nodes) =
        run_planted_bug_controls_4_domains().expect("all 4 planted bugs + HDD shrinks must pass");
    assert!(c_olean < 500, "fuzz_olean took {c_olean} seeds");
    assert!(c_kernel < 500, "fuzz_kernel took {c_kernel} seeds");
    assert!(c_elab < 500, "fuzz_source_elab took {c_elab} seeds");
    assert!(c_vm < 500, "fuzz_vm_flbc took {c_vm} seeds");
    assert!(
        shrunk_lines <= 10,
        "HDD must shrink 500-line failing Lean file to <= 10 lines, got {shrunk_lines}"
    );
    assert!(
        shrunk_nodes <= 15,
        "HDD must shrink 132-node Expr DAG to <= 15 nodes, got {shrunk_nodes}"
    );
}

#[test]
fn seed_replay_produces_bit_identical_streams_and_coverage() {
    assert!(verify_seed_replay_determinism(0x5EED_1218, 250));
}

#[test]
fn concolic_guard_solving_hits_deep_4_branch_guard_while_blind_random_misses_and_hdd_shrinks() {
    let rep = run_deep_4_branch_concolic_differential(0xC0C0_1218, 1_000);
    assert!(
        rep.blind_hit_step.is_none(),
        "blind random mutation should miss deep 4-branch guard in 1,000 steps"
    );
    let hit = rep
        .concolic_hit_step
        .expect("concolic solver MUST hit deep 4-branch guard within <= 1,000 steps");
    assert!(hit <= 1_000, "concolic hit step={hit} > 1000");
    assert!(rep.ledger.guards_solved >= 4);
    assert!(rep.ledger.deep_branches_reached >= 1);

    let shrunk_src = rep.shrunk_source.expect("HDD shrunk source");
    assert!(
        shrunk_src.final_lines <= 10,
        "expected <= 10 lines, got {}",
        shrunk_src.final_lines
    );
    let shrunk_expr = rep.shrunk_expr.expect("HDD shrunk expr");
    assert!(
        shrunk_expr.final_measure <= 15,
        "expected <= 15 nodes, got {}",
        shrunk_expr.final_measure
    );
}

#[test]
fn submodular_corpus_minimization_retains_99pct_coverage_in_at_most_20pct_size() {
    let mut raw_covs: Vec<BTreeSet<u64>> = Vec::with_capacity(200);
    for a in 0..15_u64 {
        let mut s = BTreeSet::new();
        for b in 0..10_u64 {
            s.insert(a * 10 + b);
        }
        raw_covs.push(s);
    }
    for r in 0..185_u64 {
        let mut s = BTreeSet::new();
        let base = (r % 15) * 10;
        for b in 0..5_u64 {
            s.insert(base + b);
        }
        raw_covs.push(s);
    }
    let rep = minimize_corpus_submodular(&raw_covs, 0.99);
    assert!(
        rep.coverage_retained_ratio >= 0.99,
        "retained ratio {} < 0.99",
        rep.coverage_retained_ratio
    );
    assert!(
        rep.corpus_minimized_ratio <= 0.20,
        "minimized ratio {} > 0.20",
        rep.corpus_minimized_ratio
    );
}

#[test]
fn all_12_campaign_owner_matrix_adapters_execute_green_with_zero_panics_or_divergences() {
    let root = fln_conformance::checked_workspace_root!();
    let reports = run_all_12_matrix_adapters(&root, 0x464C_4E11, 500);
    assert_eq!(reports.len(), 12);
    for r in &reports {
        assert_eq!(r.panics, 0, "adapter {} panicked", r.adapter);
        assert_eq!(r.divergences, 0, "adapter {} diverged", r.adapter);
        assert_eq!(r.status, "green", "adapter {} not green: {r:?}", r.adapter);
        let ndjson = r.to_ndjson();
        for field in [
            "\"adapter\":",
            "\"domain\":",
            "\"seed\":",
            "\"executions\":",
            "\"unique_paths\":",
            "\"panics\":",
            "\"divergences\":",
            "\"inconclusive_budget_hits\":",
            "\"concolic_guards_solved\":",
            "\"deep_branches_reached\":",
            "\"corpus_minimized_ratio\":",
            "\"elapsed_ms\":",
            "\"status\":",
        ] {
            assert!(
                ndjson.contains(field),
                "adapter {} NDJSON missing {field}: {ndjson}",
                r.adapter
            );
        }
    }
}
