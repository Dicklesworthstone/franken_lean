//! Integration test for Family-25 Multi-Controller Interference, 4-Tier
//! Timescale Separation, Cross-ISA Equivariant Variant Localization (T2), and
//! 10-Card Galaxy-Brain Counterfactual Falsification (beads `gtxv.57` & `gtxv.58`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use fln_conformance::controller_interference::{
    audit_four_tier_timescale_separation, run_bocpd_conformal_tension_drill,
    run_lantern_envoy_exp3_storm_drill, verify_all_10_galaxy_brain_cards_counterfactual,
};
use fln_conformance::variant_localization::{
    IsaTarget, VariantManifoldSchema, evaluate_cross_isa_localization,
};
use fln_hash::domain::{Digest, Domain, hash};

#[test]
fn all_10_galaxy_brain_cards_reproduce_and_counterfactuals_flip_decisions() {
    let rows = verify_all_10_galaxy_brain_cards_counterfactual()
        .expect("all 10 GalaxyBrainCardKind variants must pass counterfactual falsification");
    assert_eq!(rows.len(), 10);
    for r in rows {
        assert!(
            r.reproduced_exact,
            "card {} did not reproduce identically",
            r.card_id
        );
        assert!(
            r.counterfactual_flipped_decision,
            "card {} counterfactual did not flip decision",
            r.card_id
        );
    }
}

#[test]
fn cross_isa_1_byte_symmetry_break_widens_to_full_192_cell_manifold() {
    let schema = VariantManifoldSchema::canonical();
    assert_eq!(schema.total_cells(), 192);
    let root = hash(Domain::CacheKey, b"fiber-root-test");
    let mut map = BTreeMap::new();
    for isa in IsaTarget::ALL {
        map.insert(isa, root);
    }
    let clean = evaluate_cross_isa_localization(&schema, &map);
    assert!(!clean.ledger.widened_to_full_manifold);
    assert_eq!(clean.ledger.scheduled_cells, 48);

    let mut mutated = root.0;
    mutated[31] ^= 0x80;
    map.insert(IsaTarget::Aarch64Linux, Digest(mutated));
    let widened = evaluate_cross_isa_localization(&schema, &map);
    assert!(widened.ledger.widened_to_full_manifold);
    assert_eq!(widened.ledger.scheduled_cells, 192);
    assert!(!widened.ledger.symmetry_breaks.is_empty());
}

#[test]
fn family_25_bocpd_conformal_reconciles_40pct_shift_and_envoy_storm_has_zero_starvation() {
    let ts = audit_four_tier_timescale_separation(0);
    assert!(ts.separated_10x && !ts.oscillation_guard_tripped);
    assert!(audit_four_tier_timescale_separation(4).oscillation_guard_tripped);

    let bc = run_bocpd_conformal_tension_drill();
    assert!(bc.bocpd_fired_step.is_some());
    assert!(bc.recovery_samples_after_shift.unwrap_or(999) <= 50);
    assert!(bc.coupled_post_shift_coverage >= 0.90);
    assert!(bc.naive_stationary_mutant_coverage < 0.50);
    assert_eq!(bc.oscillation_count, 0);

    let storm = run_lantern_envoy_exp3_storm_drill();
    assert_eq!(
        storm.interactive_lsp_edits_admitted,
        storm.interactive_lsp_edits_submitted
    );
    assert!(storm.peak_rss_kib <= storm.rss_ceiling_kib);
    assert!(storm.speculative_branches_shed > 0);
    assert!(storm.escrow_denials > 0);
    assert_eq!(storm.oscillation_count, 0);
}
