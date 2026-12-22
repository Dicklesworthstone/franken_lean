//! Compiled zero-mock verification binary for End-to-End 10-Card Galaxy-Brain
//! Counterfactual Falsification, Families-Index Equivariant Variant Localization
//! (Breakthrough T2), and Family-25 Multi-Controller Interference Drills
//! (beads `gtxv.57` & `gtxv.58`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::process::ExitCode;
use std::time::Instant;

use fln_conformance::controller_interference::{
    audit_four_tier_timescale_separation, run_bocpd_conformal_tension_drill,
    run_lantern_envoy_exp3_storm_drill, verify_all_10_galaxy_brain_cards_counterfactual,
};
use fln_conformance::variant_localization::{
    IsaTarget, VariantManifoldSchema, evaluate_cross_isa_localization,
};
use fln_hash::domain::{Domain, hash};

fn main() -> ExitCode {
    let t0 = Instant::now();

    // 1. 10/10 Galaxy-Brain card reproduction & counterfactual falsification
    let cards = match verify_all_10_galaxy_brain_cards_counterfactual() {
        Ok(c) => c,
        Err(e) => {
            eprintln!("galaxy-interference-verify FAIL (10-cards): {e}");
            return ExitCode::from(1);
        }
    };

    // 2. Families-Index Equivariant Variant Localization + planted 1-byte cross-ISA drift!
    let schema = VariantManifoldSchema::canonical();
    if schema.total_cells() != 192 {
        eprintln!(
            "galaxy-interference-verify FAIL (manifold): expected 192 cells, got {}",
            schema.total_cells()
        );
        return ExitCode::from(1);
    }
    let root_ok = hash(Domain::CacheKey, b"canonical-fiber-logical-root-v1");
    let mut symmetric = BTreeMap::new();
    for isa in IsaTarget::ALL {
        symmetric.insert(isa, root_ok);
    }
    let loc_ok = evaluate_cross_isa_localization(&schema, &symmetric);
    if loc_ok.ledger.widened_to_full_manifold || loc_ok.ledger.scheduled_cells != 48 {
        eprintln!(
            "galaxy-interference-verify FAIL (symmetric): expected 48 localized orbits, got {:?}",
            loc_ok.ledger
        );
        return ExitCode::from(1);
    }

    // Plant a 1-byte difference between x86_64-linux and aarch64-linux!
    let mut mutated_bytes = root_ok.0;
    mutated_bytes[0] ^= 0x01;
    let mut broken = symmetric;
    broken.insert(
        IsaTarget::Aarch64Linux,
        fln_hash::domain::Digest(mutated_bytes),
    );
    let loc_broken = evaluate_cross_isa_localization(&schema, &broken);
    if !loc_broken.ledger.widened_to_full_manifold
        || loc_broken.ledger.scheduled_cells != 192
        || loc_broken.ledger.symmetry_breaks.is_empty()
    {
        eprintln!(
            "galaxy-interference-verify FAIL (symmetry-break): failed to widen to 192 cells: {:?}",
            loc_broken.ledger
        );
        return ExitCode::from(1);
    }

    // 3. 4-tier timescale separation + oscillation guard check
    let ts_ok = audit_four_tier_timescale_separation(0);
    let ts_osc = audit_four_tier_timescale_separation(5);
    if !ts_ok.separated_10x || ts_ok.oscillation_guard_tripped || !ts_osc.oscillation_guard_tripped
    {
        eprintln!("galaxy-interference-verify FAIL (timescale): {ts_ok:?} / {ts_osc:?}");
        return ExitCode::from(1);
    }

    // 4. Coupled Conformal (02) <-> BOCPD (09) +40% shift drill & planted stationary mutant!
    let bc = run_bocpd_conformal_tension_drill();
    let rec_samples = bc.recovery_samples_after_shift.unwrap_or(usize::MAX);
    if bc.bocpd_fired_step.is_none()
        || rec_samples > 50
        || bc.coupled_post_shift_coverage < 0.90
        || bc.naive_stationary_mutant_coverage >= 0.50
        || bc.oscillation_count > 0
    {
        eprintln!("galaxy-interference-verify FAIL (bocpd-conformal): {bc:?}");
        return ExitCode::from(1);
    }

    // 5. Coupled Lantern Lyapunov + Escrow + Anvil EXP3 100-branch Envoy storm!
    let storm = run_lantern_envoy_exp3_storm_drill();
    if storm.interactive_lsp_edits_admitted != storm.interactive_lsp_edits_submitted
        || storm.peak_rss_kib > storm.rss_ceiling_kib
        || storm.speculative_branches_shed == 0
        || storm.escrow_denials == 0
        || storm.oscillation_count > 0
    {
        eprintln!("galaxy-interference-verify FAIL (envoy-storm): {storm:?}");
        return ExitCode::from(1);
    }

    println!(
        "{{\"schema\":\"fln.galaxy-interference-verify/1\",\"cards_verified\":{},\"all_10_counterfactuals_flipped\":true,\"manifold_total_cells\":{},\"localized_orbit_cells\":{},\"symmetry_break_widened_cells\":{},\"symmetry_break_caught\":true,\"timescale_min_ratio_x\":{},\"bocpd_fired_step\":{},\"conformal_recovery_samples\":{},\"coupled_post_shift_coverage\":{:.4},\"naive_mutant_coverage\":{:.4},\"envoy_branches\":{},\"interactive_lsp_admitted\":{},\"interactive_lsp_submitted\":{},\"speculative_shed\":{},\"escrow_denials\":{},\"oscillation_count\":{},\"elapsed_ms\":{},\"verdict\":\"PASS\"}}",
        cards.len(),
        schema.total_cells(),
        loc_ok.ledger.scheduled_cells,
        loc_broken.ledger.scheduled_cells,
        ts_ok.min_adjacent_tier_ratio,
        bc.bocpd_fired_step.unwrap_or(0),
        rec_samples,
        bc.coupled_post_shift_coverage,
        bc.naive_stationary_mutant_coverage,
        storm.envoy_branches_submitted,
        storm.interactive_lsp_edits_admitted,
        storm.interactive_lsp_edits_submitted,
        storm.speculative_branches_shed,
        storm.escrow_denials,
        bc.oscillation_count + storm.oscillation_count,
        t0.elapsed().as_millis(),
    );
    ExitCode::SUCCESS
}
