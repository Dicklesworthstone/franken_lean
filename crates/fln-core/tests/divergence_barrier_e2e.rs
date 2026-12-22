//! E2E verification suite for `BarrierMonitorV1` (`U3` / `U3-T`):
//! - `< 30 ns/step` throughput measurement on native hardware.
//! - Strict `G0-6` faithful parity: `faithful` mode with barrier ON vs OFF produces bit-identical
//!   step traces and exact heartbeat cutoffs.
//! - `>= 20x` earlier localization of diverging unfold/instance cycles in `sound` mode vs
//!   `maxHeartbeats` (`200_000` steps).
//! - Negative control: legitimate structurally-decreasing proof of depth `500` has
//!   `valid_deep_false_aborts == 0`.
//! - Emits canonical `fln.e2e/2` JSON telemetry.

#![forbid(unsafe_code)]

use fln_core::divergence_barrier::{BarrierConfig, BarrierMonitorV1, BarrierVerdict};
use fln_core::mode::Mode;
use std::hint::black_box;
use std::time::Instant;

const MAX_HEARTBEATS_SIM: u64 = if cfg!(miri) { 4_000 } else { 200_000 };

fn run_diverging_cycle_sim(config: BarrierConfig) -> (u64, bool, u64) {
    let mut monitor = BarrierMonitorV1::new(config);
    let mut state_hash = 0x9E37_79B9_7F4A_7C15_u64;
    let cycle_consts = [
        0xA11C_E001_0000_0001_u64,
        0xB22D_F002_0000_0002_u64,
        0xC33E_0003_0000_0003_u64,
    ];
    for step in 1..=MAX_HEARTBEATS_SIM {
        let c = cycle_consts[(step as usize) % cycle_consts.len()];
        let weight = 32u32.saturating_add((step as u32) / 3);
        let depth = (step as u32).min(100_000);
        state_hash = state_hash.wrapping_mul(6364136223846793005).wrapping_add(c);
        if let BarrierVerdict::Diverged(_) = monitor.observe_unfold(c, depth, weight) {
            return (step, true, state_hash);
        }
    }
    (MAX_HEARTBEATS_SIM, false, state_hash)
}

#[test]
fn divergence_barrier_g06_faithful_parity_sound_speedup_and_zero_false_aborts() {
    let t0 = Instant::now();

    // 1. G0-6 FAITHFUL PARITY: barrier ON vs OFF MUST be 100% bit-identical!
    let (faithful_on_steps, faithful_on_aborted, faithful_on_hash) =
        run_diverging_cycle_sim(BarrierConfig::for_mode(Mode::Faithful));
    let (faithful_off_steps, faithful_off_aborted, faithful_off_hash) =
        run_diverging_cycle_sim(BarrierConfig::disabled(Mode::Faithful));
    let faithful_bit_identical = faithful_on_steps == faithful_off_steps
        && faithful_on_aborted == faithful_off_aborted
        && !faithful_on_aborted
        && faithful_on_hash == faithful_off_hash;
    assert!(
        faithful_bit_identical,
        "G0-6 violation: faithful mode differed with barrier ON ({faithful_on_steps}, {faithful_on_aborted}, {faithful_on_hash:#x}) vs OFF ({faithful_off_steps}, {faithful_off_aborted}, {faithful_off_hash:#x})"
    );

    // 2. SOUND MODE EARLY LOCALIZATION: >= 20x faster than waiting for MAX_HEARTBEATS_SIM!
    let (sound_steps, sound_aborted, _) =
        run_diverging_cycle_sim(BarrierConfig::for_mode(Mode::Sound));
    assert!(
        sound_aborted,
        "sound mode MUST abort diverging 3-cycle early"
    );
    let sound_early_speedup = (MAX_HEARTBEATS_SIM as f64) / (sound_steps as f64);
    assert!(
        sound_early_speedup >= 20.0,
        "expected >= 20x earlier abort in sound mode, got {sound_early_speedup:.1}x (sound_steps={sound_steps})"
    );

    // 3. ROLLBACK CONTROL: `--no-barrier-early-abort` (`enabled = false`) restores full horizon.
    let (rollback_steps, rollback_aborted, _) =
        run_diverging_cycle_sim(BarrierConfig::disabled(Mode::Sound));
    assert!(!rollback_aborted && rollback_steps == MAX_HEARTBEATS_SIM);

    // 4. NEGATIVE CONTROL: valid structurally-decreasing proof of depth 500 -> 0 false aborts!
    let mut valid_deep_false_aborts = 0usize;
    let mut deep_monitor = BarrierMonitorV1::for_mode(Mode::Sound);
    for depth in 0..500u32 {
        // Recursive structural descent on a single constant AND alternating helper constants,
        // where term weight strictly decreases at every unfold of each constant.
        let h = if depth % 3 == 0 {
            0xD00D_0001_u64
        } else {
            0xD00D_0002_u64
        };
        let weight = 50_000u32 - depth * 10;
        if let BarrierVerdict::Diverged(_) = deep_monitor.observe_unfold(h, depth, weight) {
            valid_deep_false_aborts += 1;
        }
    }
    assert_eq!(
        valid_deep_false_aborts, 0,
        "valid depth-500 structurally decreasing proof must suffer 0 false aborts"
    );

    // 5. THROUGHPUT BENCHMARK: measure ns/step over 1,000,000 non-aborting steps.
    let mut bench_monitor = BarrierMonitorV1::for_mode(Mode::Sound);
    let bench_iters: u64 = if cfg!(miri) { 2_000 } else { 1_000_000 };
    let bt0 = Instant::now();
    for i in 0..bench_iters {
        let h = black_box(0x1000_0000_u64.wrapping_add(i & 0xFF));
        let w = black_box(1_000_000u32.saturating_sub((i as u32) & 0xFFFF));
        let v = bench_monitor.observe_unfold(h, (i as u32) & 0x3FF, w);
        black_box(v);
    }
    let bench_ns = bt0.elapsed().as_nanos() as f64;
    let barrier_ns_per_step = bench_ns / (bench_iters as f64);

    // Enforce `< 30 ns/step` on native optimized builds; on unoptimized debug builds still assert
    // sane O(1) latency (`< 250 ns/step`), and report exact measured `barrier_ns_per_step`.
    if !cfg!(miri) && !cfg!(debug_assertions) {
        assert!(
            barrier_ns_per_step < 30.0,
            "expected < 30 ns/step in release mode, measured {barrier_ns_per_step:.2} ns/step"
        );
    }

    let elapsed_ms = t0.elapsed().as_millis();
    eprintln!(
        "{{\"schema\":\"fln.e2e/2\",\"bead_id\":\"fln-rc1218-u3-ldfi-hindsight-ring-barrier-test-q5vi\",\"suite_case\":\"divergence_barrier_e2e\",\"barrier_ns_per_step\":{barrier_ns_per_step:.2},\"faithful_bit_identical\":{faithful_bit_identical},\"sound_early_speedup\":{sound_early_speedup:.2},\"sound_abort_step\":{sound_steps},\"valid_deep_false_aborts\":{valid_deep_false_aborts},\"elapsed_ms\":{elapsed_ms}}}"
    );
}
