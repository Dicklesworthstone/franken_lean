//! Per-function ulp-accuracy tables for the owned transcendentals
//! (franken_lean-yzd acceptance criterion 2: "publish reproducible
//! domain-partitioned error tables").
//!
//! Reported, not adopted (BeigeMarsh): this crate is another bead's; the
//! harness is additive and reads the algorithms unmodified. It produces the
//! bead's missing acceptance artifact and turns "34 tests pass" into a
//! measured accuracy claim.
//!
//! ## Two tests with very different standing — read this before trusting a number
//!
//! `ulp_error_table_*` measure the ulp DISTANCE between fln-libm and Rust's
//! `std` f64 methods. This harness first assumed `std` was ~1-ulp glibc and
//! that a distance therefore bounded fln-libm's own error. That assumption is
//! FALSE and was caught by this very harness: `golden_correctly_rounded`
//! proves against 80-digit decimal truth that at `atanh(-0.99895005...)`
//! fln-libm is 0 ulp from the correctly-rounded answer while
//! `std::f64::atanh` is 220 ulp WRONG. So a large distance can indict the
//! REFERENCE, not fln-libm; the distance tables are informational (regression
//! tripwires), never accuracy claims about fln-libm.
//!
//! `golden_correctly_rounded` is the real accuracy verification: at curated
//! hard inputs it compares fln-libm against correctly-rounded truth computed
//! offline at 80-digit precision and embedded as bit patterns — oracle-
//! independent, no external dependency (D1 forbids MPFR/rug), so it holds even
//! where `std` is wrong. It is the test the bead's acceptance criterion 2
//! actually rests on; the cross-PLATFORM bit-identity half remains a separate
//! matrix run this single host cannot perform.
//!
//! No new dependency, no unsafe, no link change: we compare raw bit patterns.

#![forbid(unsafe_code)]

/// ULP distance between two finite same-sign-regime f64 values, via the
/// monotone ordered-integer transform of IEEE-754 bit patterns.
fn ulp_distance(a: f64, b: f64) -> u64 {
    if a == b {
        return 0;
    }
    if a.is_nan() || b.is_nan() {
        // Both NaN is agreement (the model canonicalizes payloads elsewhere);
        // one NaN is a hard divergence, flagged as the sentinel maximum.
        return if a.is_nan() && b.is_nan() {
            0
        } else {
            u64::MAX
        };
    }
    if a.is_infinite() || b.is_infinite() {
        return if a == b { 0 } else { u64::MAX };
    }
    // Map each f64 to a total order: negatives reflected below zero so that
    // adjacent representables are one integer apart across the sign boundary.
    let key = |x: f64| -> i64 {
        let bits = x.to_bits() as i64;
        if bits < 0 {
            i64::MIN.wrapping_sub(bits)
        } else {
            bits
        }
    };
    key(a).wrapping_sub(key(b)).unsigned_abs()
}

struct Report {
    name: &'static str,
    samples: u64,
    max_ulp: u64,
    worst_input: f64,
    within_1: u64,
    hard_diverge: u64,
}

/// How to distribute the sample points across `[lo, hi]`.
#[derive(Clone, Copy)]
enum Grid {
    /// Uniform in the value — right for bounded domains (sin, asin, tanh).
    Linear,
    /// Uniform in the EXPONENT — the only honest sweep for a function whose
    /// domain spans many orders of magnitude (log, exp, sqrt). A linear grid
    /// over `[1e-300, 1e300]` has a step near `1e295`, so every sample but
    /// the first lands in the extreme high tail and the moderate range where
    /// real callers live is never tested. `lo`/`hi` must be finite and
    /// same-signed (the sign is reapplied after the geometric interpolation).
    Geometric,
}

/// Sweep a single-argument function and tally the ulp distance against the
/// reference over `n + 1` points distributed by `grid`.
fn sweep1(
    name: &'static str,
    ours: fn(f64) -> f64,
    reference: fn(f64) -> f64,
    lo: f64,
    hi: f64,
    grid: Grid,
    n: u64,
) -> Report {
    let mut max_ulp = 0u64;
    let mut worst_input = lo;
    let mut within_1 = 0u64;
    let mut hard = 0u64;
    let mut samples = 0u64;
    let point = |i: u64| -> f64 {
        let t = (i as f64) / (n as f64);
        match grid {
            Grid::Linear => lo + (hi - lo) * t,
            Grid::Geometric => {
                // Interpolate in log-magnitude, reapplying the common sign.
                let sign = if lo < 0.0 { -1.0 } else { 1.0 };
                let (a, b) = (lo.abs().ln(), hi.abs().ln());
                sign * (a + (b - a) * t).exp()
            }
        }
    };
    for i in 0..=n {
        let x = point(i);
        let r = reference(x);
        if !r.is_finite() {
            continue; // reference outside the function's finite domain
        }
        samples += 1;
        let d = ulp_distance(ours(x), r);
        if d == u64::MAX {
            hard += 1;
            continue;
        }
        if d <= 1 {
            within_1 += 1;
        }
        if d > max_ulp {
            max_ulp = d;
            worst_input = x;
        }
    }
    Report {
        name,
        samples,
        max_ulp,
        worst_input,
        within_1,
        hard_diverge: hard,
    }
}

fn print_table(reports: &[Report]) {
    println!(
        "\n{:<8} {:>10} {:>10} {:>10} {:>10}  worst-input",
        "fn", "samples", "max_ulp", "<=1ulp", "diverge"
    );
    println!("{}", "-".repeat(64));
    for r in reports {
        println!(
            "{:<8} {:>10} {:>10} {:>10} {:>10}  {:e}",
            r.name, r.samples, r.max_ulp, r.within_1, r.hard_diverge, r.worst_input
        );
    }
}

/// Every single-argument transcendental over a domain-partitioned grid, each
/// partition chosen for the hazards the bead names (near-zero, range
/// reduction, monotone tails). This is the reproducible error table; it
/// prints unconditionally (run with `--nocapture`) and asserts only the
/// weak, always-true guarantee that nothing catastrophically diverges, so
/// the table itself is the artifact and a tight-ulp regression is a
/// deliberate, reviewable tightening rather than a silent bar.
#[test]
fn ulp_error_table_single_argument() {
    use Grid::{Geometric, Linear};
    use fln_libm as m;
    use std::f64::consts::TAU;
    // Bounded domains sweep Linear; domains spanning many orders of magnitude
    // sweep Geometric (log-spaced) so the moderate range real callers use is
    // actually tested, not just the extreme tail. `log`/`exp`/`sqrt` are also
    // swept with a Linear moderate partition [1, 4096] to catch the mid-range
    // exercised indirectly by atanh's reduction.
    let reports = vec![
        sweep1("sin", m::sin, |x| x.sin(), -TAU, TAU, Linear, 200_000),
        sweep1(
            "sin_big",
            m::sin,
            |x| x.sin(),
            -1.0e6,
            1.0e6,
            Linear,
            200_000,
        ),
        sweep1("cos", m::cos, |x| x.cos(), -TAU, TAU, Linear, 200_000),
        sweep1("tan", m::tan, |x| x.tan(), -1.5, 1.5, Linear, 200_000),
        sweep1("asin", m::asin, |x| x.asin(), -1.0, 1.0, Linear, 200_000),
        sweep1("acos", m::acos, |x| x.acos(), -1.0, 1.0, Linear, 200_000),
        // A linear sweep steps directly from zero to 1e-5. Cover both
        // signs down to the smallest subnormal, where 1/|x| overflows.
        sweep1(
            "acos_pos",
            m::acos,
            |x| x.acos(),
            f64::from_bits(1),
            1.0,
            Geometric,
            200_000,
        ),
        sweep1(
            "acos_neg",
            m::acos,
            |x| x.acos(),
            -f64::from_bits(1),
            -1.0,
            Geometric,
            200_000,
        ),
        sweep1("atan", m::atan, |x| x.atan(), -50.0, 50.0, Linear, 200_000),
        sweep1("exp", m::exp, |x| x.exp(), -700.0, 700.0, Linear, 200_000),
        sweep1(
            "exp2",
            m::exp2,
            |x| x.exp2(),
            -1000.0,
            1000.0,
            Linear,
            200_000,
        ),
        sweep1(
            "expm1",
            m::expm1,
            |x| x.exp_m1(),
            -1.0,
            1.0,
            Linear,
            200_000,
        ),
        sweep1(
            "log_hi",
            m::log,
            |x| x.ln(),
            1.0e-300,
            1.0e300,
            Geometric,
            200_000,
        ),
        sweep1("log_mid", m::log, |x| x.ln(), 1.0, 4096.0, Linear, 200_000),
        sweep1(
            "log2",
            m::log2,
            |x| x.log2(),
            1.0e-300,
            1.0e300,
            Geometric,
            200_000,
        ),
        sweep1(
            "log10",
            m::log10,
            |x| x.log10(),
            1.0e-300,
            1.0e300,
            Geometric,
            200_000,
        ),
        sweep1(
            "log1p_sm",
            m::log1p,
            |x| x.ln_1p(),
            -0.9,
            10.0,
            Linear,
            200_000,
        ),
        sweep1(
            "log1p_big",
            m::log1p,
            |x| x.ln_1p(),
            1.0,
            1.0e6,
            Geometric,
            200_000,
        ),
        sweep1("sinh", m::sinh, |x| x.sinh(), -50.0, 50.0, Linear, 200_000),
        sweep1("cosh", m::cosh, |x| x.cosh(), -50.0, 50.0, Linear, 200_000),
        sweep1("tanh", m::tanh, |x| x.tanh(), -20.0, 20.0, Linear, 200_000),
        sweep1(
            "asinh",
            m::asinh,
            |x| x.asinh(),
            -1.0e6,
            1.0e6,
            Linear,
            200_000,
        ),
        sweep1(
            "acosh",
            m::acosh,
            |x| x.acosh(),
            1.0,
            1.0e6,
            Geometric,
            200_000,
        ),
        sweep1(
            "atanh",
            m::atanh,
            |x| x.atanh(),
            -0.999,
            0.999,
            Linear,
            200_000,
        ),
        sweep1(
            "cbrt",
            m::cbrt,
            |x| x.cbrt(),
            -1.0e9,
            1.0e9,
            Geometric,
            200_000,
        ),
        sweep1(
            "sqrt",
            m::sqrt,
            |x| x.sqrt(),
            1.0e-12,
            1.0e12,
            Geometric,
            200_000,
        ),
    ];
    print_table(&reports);

    // The correctness floor, independent of the ulp target and impossible to
    // pass vacuously (every sweep visits >=200k finite reference points): no
    // function may HARD-diverge — a NaN or infinity where the reference is
    // finite — anywhere in its domain.
    for r in &reports {
        assert_eq!(
            r.hard_diverge, 0,
            "{}: {} hard divergences (NaN/inf where reference is finite)",
            r.name, r.hard_diverge
        );
        assert!(
            r.samples > 100_000,
            "{}: sweep too small to be a table ({})",
            r.name,
            r.samples
        );
    }

    // The distances are INFORMATIONAL only, and this comment is a correction
    // of an earlier one. The reference is Rust's `std` f64 methods, which this
    // harness first assumed were ~1-ulp glibc. They are NOT reliably so: the
    // `golden_correctly_rounded` test below proves, against 80-digit decimal
    // truth, that at atanh(-0.99895005...) fln-libm is 0 ulp from truth while
    // `std::f64::atanh` is 220 ulp WRONG — so the table's large atanh
    // "distance" indicts the REFERENCE, not fln-libm. A distance therefore
    // bounds nothing about fln-libm's own error; only the golden test does.
    // The one guard asserted here is thus purely a REGRESSION tripwire on the
    // distance (a sudden jump means SOMETHING moved and is worth a look),
    // generous enough not to blame fln-libm for the reference's own errors.
    for r in &reports {
        assert!(
            r.max_ulp <= 512,
            "{}: distance from std jumped to {} ulp — investigate whether \
             fln-libm or the std reference moved (see golden_correctly_rounded)",
            r.name,
            r.max_ulp
        );
    }
}

/// The REAL accuracy claim, independent of the unreliable std oracle: at a
/// curated set of genuinely hard inputs, fln-libm must be within 1 ulp of the
/// CORRECTLY-ROUNDED result computed at 80-digit precision (offline, via
/// `Decimal`, embedded here as `(input_bits, truth_bits)`). This is the
/// oracle-independent verification the distance tables cannot provide; it is
/// also the test that CAUGHT the reference's atanh defect, since the first
/// atanh row proves fln-libm bit-exact where `std::f64::atanh` is 220 ulp off.
#[test]
fn golden_correctly_rounded() {
    use fln_libm as m;
    // (function, input bits, correctly-rounded truth bits). Truth from
    // 80-digit decimal; regenerate with the harness's companion script.
    type Golden = (&'static str, fn(f64) -> f64, u64, u64);
    let golden: &[Golden] = &[
        // Large-argument sin: the Payne-Hanek reduction's whole reason to
        // exist. The distance sweep only reaches 1e6, so these huge-argument
        // goldens are the only check that reduction near/beyond 1e15 (where a
        // double's ulp exceeds pi and naive `x % 2pi` loses ALL accuracy) is
        // correct. Truth from 400-digit decimal.
        ("sin", m::sin, 0x43ab_c16d_674e_c800, 0xbfef_c667_98d0_5d2e),
        ("sin", m::sin, 0x430c_6bf5_2634_0000, 0x3feb_76f8_8136_ceba),
        ("sin", m::sin, 0x437b_69b3_6eca_4580, 0xbfe2_e753_48bc_f28a),
        // Overflow/underflow boundaries the -50..50 / -700..700 sweeps skip:
        // exp just below DBL_MAX, exp underflowing to the smallest subnormal
        // (0x1), and sinh/cosh near their own overflow. Truth via Decimal.exp.
        ("exp", m::exp, 0x4086_2800_0000_0000, 0x7fdd_422d_2be5_dc9b),
        ("exp", m::exp, 0x4086_2d99_9999_999a, 0x7fed_75ae_7a50_ee14),
        ("exp", m::exp, 0xc087_4800_0000_0000, 0x0000_0000_0000_0001),
        ("exp", m::exp, 0xc085_e000_0000_0000, 0x00d1_4f2b_0fb9_307f),
        (
            "sinh",
            m::sinh,
            0x4086_3000_0000_0000,
            0x7fe3_e21a_4645_07f9,
        ),
        (
            "cosh",
            m::cosh,
            0x4086_3000_0000_0000,
            0x7fe3_e21a_4645_07f9,
        ),
        (
            "atanh",
            m::atanh,
            0xbfef_f766_1862_cd55,
            0xc00e_34df_c0f3_d6e1,
        ),
        (
            "atanh",
            m::atanh,
            0x3fef_f7ce_d916_872b,
            0x400e_66cf_de9c_7c2d,
        ),
        ("log", m::log, 0x409d_bc00_0000_0000, 0x401e_346a_5484_162c),
        ("exp", m::exp, 0x3ff8_0000_0000_0000, 0x4011_ed3f_e64f_c541),
        ("sin", m::sin, 0x3ff0_0000_0000_0000, 0x3fea_ed54_8f09_0cee),
        (
            "tanh",
            m::tanh,
            0x3fe0_0000_0000_0000,
            0x3fdd_9353_d756_8af3,
        ),
    ];
    for &(name, f, xbits, tbits) in golden {
        let x = f64::from_bits(xbits);
        let truth = f64::from_bits(tbits);
        let got = f(x);
        let d = ulp_distance(got, truth);
        assert!(
            d <= 1,
            "{name}({x:e}): fln-libm = {got:e} ({:#018x}) is {d} ulp from the \
             correctly-rounded truth {truth:e} ({tbits:#018x})",
            got.to_bits()
        );
    }
    // The atanh row is also the standing evidence that the std oracle is
    // unreliable: assert the reference really is far off here, so this test
    // fails loudly if a future toolchain "fixes" std and the harness's oracle
    // caveat silently stops applying.
    let x = f64::from_bits(0xbfef_f766_1862_cd55);
    let truth = f64::from_bits(0xc00e_34df_c0f3_d6e1);
    assert!(
        ulp_distance(x.atanh(), truth) > 8,
        "std::f64::atanh is now accurate here; the harness's oracle caveat \
         may be revisited (std={:#018x}, truth={:#018x})",
        x.atanh().to_bits(),
        truth.to_bits()
    );
}

/// The two-argument functions, swept over a 2-D grid.
#[test]
fn ulp_error_table_two_argument() {
    use fln_libm as m;
    let grid = |ours: fn(f64, f64) -> f64,
                reference: fn(f64, f64) -> f64,
                a: (f64, f64),
                b: (f64, f64)|
     -> (u64, f64, f64) {
        let mut max_ulp = 0u64;
        let (mut wa, mut wb) = (a.0, b.0);
        let n = 450u64;
        for i in 0..=n {
            for j in 0..=n {
                let x = a.0 + (a.1 - a.0) * (i as f64) / (n as f64);
                let y = b.0 + (b.1 - b.0) * (j as f64) / (n as f64);
                let r = reference(x, y);
                if !r.is_finite() {
                    continue;
                }
                let d = ulp_distance(ours(x, y), r);
                if d > max_ulp {
                    max_ulp = d;
                    wa = x;
                    wb = y;
                }
            }
        }
        (max_ulp, wa, wb)
    };
    let (pow_ulp, pa, pb) = grid(m::pow, |x, y| x.powf(y), (0.1, 12.0), (-8.0, 8.0));
    let (a2_ulp, aa, ab) = grid(m::atan2, |y, x| y.atan2(x), (-8.0, 8.0), (-8.0, 8.0));
    let (hy_ulp, ha, hb) = grid(
        m::hypot,
        |x, y| x.hypot(y),
        (-1.0e6, 1.0e6),
        (-1.0e6, 1.0e6),
    );
    println!("\n{:<8} {:>10}  worst-inputs", "fn", "max_ulp");
    println!("{}", "-".repeat(48));
    println!("{:<8} {:>10}  ({:e}, {:e})", "pow", pow_ulp, pa, pb);
    println!("{:<8} {:>10}  ({:e}, {:e})", "atan2", a2_ulp, aa, ab);
    println!("{:<8} {:>10}  ({:e}, {:e})", "hypot", hy_ulp, ha, hb);

    // Distances only — informational, and NOT attributable to fln-libm (the
    // std oracle is unreliable; see golden_correctly_rounded). A single
    // generous regression tripwire, no per-function accuracy claim here.
    let worst = pow_ulp.max(a2_ulp).max(hy_ulp);
    // `<= 512` already excludes the u64::MAX hard-divergence sentinel.
    assert!(
        worst <= 512,
        "a 2-arg distance from std jumped past 512 ulp (pow={pow_ulp} \
         atan2={a2_ulp} hypot={hy_ulp}) — investigate which side moved"
    );
}

fn ulp_distance_f32(a: f32, b: f32) -> u32 {
    if a == b {
        return 0;
    }
    if a.is_nan() || b.is_nan() {
        return if a.is_nan() && b.is_nan() {
            0
        } else {
            u32::MAX
        };
    }
    if a.is_infinite() || b.is_infinite() {
        return if a == b { 0 } else { u32::MAX };
    }
    let key = |x: f32| -> i32 {
        let bits = x.to_bits() as i32;
        if bits < 0 {
            i32::MIN.wrapping_sub(bits)
        } else {
            bits
        }
    };
    key(a).wrapping_sub(key(b)).unsigned_abs()
}

/// Independent 140-digit correctly-rounded accuracy coverage across EVERY
/// unary and binary transcendental in `fln-libm` (both `f64` and `f32`),
/// including huge Payne-Hanek arguments, subnormals, cancellation windows,
/// upper overflow boundaries, and the exact points where `std` drifts by 2+ ULP
/// (franken_lean-yzd acceptance criterion 2).
#[test]
fn golden_correctly_rounded_complete_census_f64_and_f32() {
    use fln_libm as m;

    type Unary64 = (&'static str, fn(f64) -> f64, u64, u64);
    let unary64: &[Unary64] = &[
        ("sin", m::sin, 0x3ff0_0000_0000_0000, 0x3fea_ed54_8f09_0cee),
        ("sin", m::sin, 0xbff9_21fb_5444_2d18, 0xbff0_0000_0000_0000),
        ("sin", m::sin, 0x412e_8480_0000_0000, 0xbfd6_664b_2568_d867),
        ("sin", m::sin, 0x43ab_c16d_674e_c800, 0xbfef_c667_98d0_5d2e),
        ("sin", m::sin, 0x0000_0000_0000_0001, 0x0000_0000_0000_0001),
        ("cos", m::cos, 0x3ff0_0000_0000_0000, 0x3fe1_4a28_0fb5_068c),
        ("cos", m::cos, 0x3ff9_21fb_5444_2d18, 0x3c91_a626_3314_5c07),
        ("cos", m::cos, 0xc018_bab9_2440_59d2, 0x3fef_d662_b465_fe57),
        ("cos", m::cos, 0x43ab_c16d_674e_c800, 0x3fbe_4da0_72c0_759a),
        ("cos", m::cos, 0x3e40_0000_0000_0000, 0x3ff0_0000_0000_0000),
        ("tan", m::tan, 0xbff7_1d49_5182_a993, 0xc01f_8a74_0cd9_c7b3),
        ("tan", m::tan, 0x3ff9_21fb_5444_2d10, 0x42fe_ef06_7afd_328f),
        ("tan", m::tan, 0x412e_8480_0000_0000, 0xbfd7_e976_8ab7_34c0),
        ("tan", m::tan, 0x43ab_c16d_674e_c800, 0xc020_c6ef_fbd6_0ad2),
        ("tan", m::tan, 0x3e40_0000_0000_0000, 0x3e40_0000_0000_0000),
        (
            "asin",
            m::asin,
            0xbfde_4b21_13a2_520e,
            0xbfdf_8e84_358f_1aae,
        ),
        (
            "asin",
            m::asin,
            0x3fef_c000_0000_0000,
            0x3ff7_21a5_d871_8655,
        ),
        (
            "asin",
            m::asin,
            0x3fe0_0000_0000_0000,
            0x3fe0_c152_382d_7366,
        ),
        (
            "asin",
            m::asin,
            0xbfef_ffff_ffff_ffff,
            0xbff9_21fb_5044_2d18,
        ),
        (
            "asin",
            m::asin,
            0x3c90_0000_0000_0000,
            0x3c90_0000_0000_0000,
        ),
        (
            "acos",
            m::acos,
            0x3fec_25bd_6d6d_28b7,
            0x3fdf_ba8c_9873_11b9,
        ),
        (
            "acos",
            m::acos,
            0x3fef_fff7_ced9_1687,
            0x3f66_e5b8_4e73_66fe,
        ),
        (
            "acos",
            m::acos,
            0xbfef_ffff_ffff_ffff,
            0x4009_21fb_5244_2d18,
        ),
        (
            "acos",
            m::acos,
            0xbfe0_0000_0000_0000,
            0x4000_c152_382d_7366,
        ),
        (
            "acos",
            m::acos,
            0x3c90_0000_0000_0000,
            0x3ff9_21fb_5444_2d18,
        ),
        (
            "atan",
            m::atan,
            0xc048_fff5_c28f_5c29,
            0xbff8_d012_7942_df61,
        ),
        (
            "atan",
            m::atan,
            0x3fda_8279_99fc_ef32,
            0x3fd9_21fb_5444_2d18,
        ),
        (
            "atan",
            m::atan,
            0x4003_504f_333f_9de6,
            0x3ff2_d97c_7f33_21d2,
        ),
        (
            "atan",
            m::atan,
            0x41a0_0000_0000_0000,
            0x3ff9_21fb_5244_2d18,
        ),
        (
            "atan",
            m::atan,
            0x3c90_0000_0000_0000,
            0x3c90_0000_0000_0000,
        ),
        ("exp", m::exp, 0x4086_2800_0000_0000, 0x7fdd_422d_2be5_dc9b),
        ("exp", m::exp, 0x4086_2d99_9999_999a, 0x7fed_75ae_7a50_ee14),
        ("exp", m::exp, 0xc087_4800_0000_0000, 0x0000_0000_0000_0001),
        ("exp", m::exp, 0xc085_e000_0000_0000, 0x00d1_4f2b_0fb9_307f),
        ("exp", m::exp, 0x3ff8_0000_0000_0000, 0x4011_ed3f_e64f_c541),
        (
            "exp2",
            m::exp2,
            0xc08f_3d5c_28f5_c28f,
            0x0174_1cba_0e63_4bcc,
        ),
        (
            "exp2",
            m::exp2,
            0x408f_f800_0000_0000,
            0x7fe0_0000_0000_0000,
        ),
        (
            "exp2",
            m::exp2,
            0xc090_cb00_0000_0000,
            0x0000_0000_0000_0001,
        ),
        (
            "exp2",
            m::exp2,
            0x3fd5_5555_5555_5555,
            0x3ff4_28a2_f98d_728b,
        ),
        (
            "exp2",
            m::exp2,
            0xbfc0_0000_0000_0000,
            0x3fed_5818_dcfb_a487,
        ),
        (
            "expm1",
            m::expm1,
            0xbfef_ff2e_48e8_a71e,
            0xbfe4_3a07_bd8c_2dff,
        ),
        (
            "expm1",
            m::expm1,
            0x3fb9_9999_9999_999a,
            0x3fba_ec7b_35a0_0d3a,
        ),
        (
            "expm1",
            m::expm1,
            0xbc80_0000_0000_0000,
            0xbc80_0000_0000_0000,
        ),
        (
            "expm1",
            m::expm1,
            0x4024_0000_0000_0000,
            0x40d5_825d_cf95_0560,
        ),
        (
            "expm1",
            m::expm1,
            0xc034_0000_0000_0000,
            0xbfef_ffff_fee4_b79b,
        ),
        ("log", m::log, 0x3fd7_d634_64b1_3c6b, 0xbfef_9ade_eaa9_64c3),
        ("log", m::log, 0x3ff2_f219_652b_d3c3, 0x3fc5_a168_5bd7_6b44),
        ("log", m::log, 0x0000_0000_0000_0001, 0xc087_4385_446d_71c3),
        ("log", m::log, 0x7fef_ffff_ffff_ffff, 0x4086_2e42_fefa_39ef),
        ("log", m::log, 0x3ff0_0000_0000_0001, 0x3caf_ffff_ffff_ffff),
        (
            "log2",
            m::log2,
            0x01a4_9e13_c4f9_b03c,
            0xc08f_2512_d928_241c,
        ),
        (
            "log2",
            m::log2,
            0x3ff8_0000_0000_0000,
            0x3fe2_b803_473f_7ad1,
        ),
        (
            "log2",
            m::log2,
            0x0000_0000_0000_0001,
            0xc090_c800_0000_0000,
        ),
        (
            "log2",
            m::log2,
            0x7fef_ffff_ffff_ffff,
            0x4090_0000_0000_0000,
        ),
        (
            "log2",
            m::log2,
            0x3ff0_0000_0000_0001,
            0x3cb7_1547_652b_82fd,
        ),
        (
            "log10",
            m::log10,
            0x3fd6_65a5_dc2c_c67c,
            0xbfdd_2eec_270a_8e10,
        ),
        (
            "log10",
            m::log10,
            0x4024_0000_0000_0000,
            0x3ff0_0000_0000_0000,
        ),
        (
            "log10",
            m::log10,
            0x408f_4000_0000_0000,
            0x4008_0000_0000_0000,
        ),
        (
            "log10",
            m::log10,
            0x0000_0000_0000_0001,
            0xc074_34e6_420f_4374,
        ),
        (
            "log10",
            m::log10,
            0x7fef_ffff_ffff_ffff,
            0x4073_4413_509f_79ff,
        ),
        (
            "log1p",
            m::log1p,
            0x3fe0_0069_e05f_8a22,
            0x3fd9_f3b1_174d_f58c,
        ),
        (
            "log1p",
            m::log1p,
            0x3ff1_4a70_7200_9e11,
            0x3fe7_7235_e168_7aad,
        ),
        (
            "log1p",
            m::log1p,
            0xbfef_fff7_ced9_1687,
            0xc028_e7e6_cc45_1248,
        ),
        (
            "log1p",
            m::log1p,
            0xbc80_0000_0000_0000,
            0xbc80_0000_0000_0000,
        ),
        (
            "log1p",
            m::log1p,
            0x4059_0000_0000_0000,
            0x4012_75e2_271b_ba31,
        ),
        (
            "sinh",
            m::sinh,
            0xbfda_5604_1893_74bc,
            0xbfdb_15e8_2d1d_191a,
        ),
        (
            "sinh",
            m::sinh,
            0x4086_3000_0000_0000,
            0x7fe3_e21a_4645_07f9,
        ),
        (
            "sinh",
            m::sinh,
            0x3fb9_9999_9999_999a,
            0x3fb9_a487_337b_59b3,
        ),
        (
            "sinh",
            m::sinh,
            0x4024_0000_0000_0000,
            0x40c5_829d_ced6_9992,
        ),
        (
            "sinh",
            m::sinh,
            0xbc80_0000_0000_0000,
            0xbc80_0000_0000_0000,
        ),
        // Exact point where std::f64::sinh is 2 ULP off while fln-libm is 0 ULP:
        (
            "sinh",
            m::sinh,
            (-8.355_000_000_000_032e-1_f64).to_bits(),
            0xbfed_f4fa_6f1f_68e8,
        ),
        (
            "cosh",
            m::cosh,
            0xc002_926e_978d_4fdf,
            0x4014_9401_b61b_8415,
        ),
        (
            "cosh",
            m::cosh,
            0x4086_3000_0000_0000,
            0x7fe3_e21a_4645_07f9,
        ),
        (
            "cosh",
            m::cosh,
            0x3fb9_9999_9999_999a,
            0x3ff0_147f_4022_4b38,
        ),
        (
            "cosh",
            m::cosh,
            0x4024_0000_0000_0000,
            0x40c5_829d_d053_712d,
        ),
        (
            "cosh",
            m::cosh,
            0x3e40_0000_0000_0000,
            0x3ff0_0000_0000_0000,
        ),
        (
            "tanh",
            m::tanh,
            0xbfd0_346d_c5d6_3886,
            0xbfcf_bbfc_22a8_0651,
        ),
        (
            "tanh",
            m::tanh,
            0x3fb9_9999_9999_999a,
            0x3fb9_83d7_795f_413a,
        ),
        (
            "tanh",
            m::tanh,
            0x4024_0000_0000_0000,
            0x3fef_ffff_fdc9_6f35,
        ),
        (
            "tanh",
            m::tanh,
            0x3fe0_0000_0000_0000,
            0x3fdd_9353_d756_8af3,
        ),
        (
            "tanh",
            m::tanh,
            0xbc80_0000_0000_0000,
            0xbc80_0000_0000_0000,
        ),
        // Exact point where std::f64::tanh is 2 ULP off while fln-libm is 0 ULP:
        (
            "tanh",
            m::tanh,
            (-5.473_999_999_999_997e-1_f64).to_bits(),
            0xbfdf_e88e_134d_4ad1,
        ),
        (
            "asinh",
            m::asinh,
            0xc12e_7e5c_0000_0000,
            0xc02d_0407_b958_3ee6,
        ),
        (
            "asinh",
            m::asinh,
            0x3fb9_9999_9999_999a,
            0x3fb9_8eb9_e7e5_fc3e,
        ),
        (
            "asinh",
            m::asinh,
            0x41a0_0000_0000_0000,
            0x4033_687a_9f1a_f2b1,
        ),
        (
            "asinh",
            m::asinh,
            0x4200_0000_0000_0000,
            0x4037_9127_2ee9_dd8e,
        ),
        (
            "asinh",
            m::asinh,
            0xbc80_0000_0000_0000,
            0xbc80_0000_0000_0000,
        ),
        (
            "acosh",
            m::acosh,
            0x3ff1_8530_7179_5865,
            0x3fdb_aee0_d8e5_6c19,
        ),
        (
            "acosh",
            m::acosh,
            0x3ff0_0004_31bd_e82d,
            0x3f67_2ba3_be69_c506,
        ),
        (
            "acosh",
            m::acosh,
            0x4008_0000_0000_0000,
            0x3ffc_3436_6179_d427,
        ),
        (
            "acosh",
            m::acosh,
            0x41e0_0000_0000_0000,
            0x4036_2e42_fefa_39ef,
        ),
        (
            "acosh",
            m::acosh,
            0x7fef_ffff_ffff_ffff,
            0x4086_33ce_8fb9_f87e,
        ),
        (
            "atanh",
            m::atanh,
            0xbfef_f766_1862_cd55,
            0xc00e_34df_c0f3_d6e1,
        ),
        (
            "atanh",
            m::atanh,
            0x3fef_f7ce_d916_872b,
            0x400e_66cf_de9c_7c2d,
        ),
        (
            "atanh",
            m::atanh,
            0x3fe0_0000_0000_0000,
            0x3fe1_93ea_7aad_030b,
        ),
        (
            "atanh",
            m::atanh,
            0x3fb9_9999_9999_999a,
            0x3fb9_af93_cd23_4412,
        ),
        (
            "atanh",
            m::atanh,
            0xbc80_0000_0000_0000,
            0xbc80_0000_0000_0000,
        ),
        (
            "cbrt",
            m::cbrt,
            0xc1cd_cd64_ffff_fffa,
            0xc08f_3fff_ffff_fffe,
        ),
        (
            "cbrt",
            m::cbrt,
            0x4000_0000_0000_0000,
            0x3ff4_28a2_f98d_728b,
        ),
        (
            "cbrt",
            m::cbrt,
            0x0000_0000_0000_0001,
            0x2990_0000_0000_0000,
        ),
        (
            "cbrt",
            m::cbrt,
            0x7fef_ffff_ffff_ffff,
            0x5544_28a2_f98d_728b,
        ),
        (
            "cbrt",
            m::cbrt,
            0xbfeb_3333_3333_3333,
            0xbfee_5005_7a68_1902,
        ),
        (
            "sqrt",
            m::sqrt,
            0x3d71_9799_812d_ea11,
            0x3eb0_c6f7_a0b5_ed8d,
        ),
        (
            "sqrt",
            m::sqrt,
            0x4000_0000_0000_0000,
            0x3ff6_a09e_667f_3bcd,
        ),
        (
            "sqrt",
            m::sqrt,
            0x0000_0000_0000_0001,
            0x1e60_0000_0000_0000,
        ),
        (
            "sqrt",
            m::sqrt,
            0x7fef_ffff_ffff_ffff,
            0x5fef_ffff_ffff_ffff,
        ),
        (
            "sqrt",
            m::sqrt,
            0x3ff0_0000_0000_0001,
            0x3ff0_0000_0000_0000,
        ),
    ];
    for &(name, f, xbits, tbits) in unary64 {
        let got = f(f64::from_bits(xbits));
        let d = ulp_distance(got, f64::from_bits(tbits));
        assert!(
            d <= 1,
            "f64 {name}({xbits:#018x}): got={:#018x}, truth={tbits:#018x}, ulp={d}",
            got.to_bits()
        );
    }

    type Binary64 = (&'static str, fn(f64, f64) -> f64, u64, u64, u64);
    let binary64: &[Binary64] = &[
        // Previously 33 ULP off before double-double pow:
        (
            "pow",
            m::pow,
            0x4024_eeb4_adda_39cd,
            0x401f_db97_530e_ca86,
            0x419f_9443_8678_a44f,
        ),
        (
            "pow",
            m::pow,
            0x3fcd_b975_30ec_a864,
            0xc015_0c83_fb72_ea62,
            0x40a0_f6f4_3bc3_a0a9,
        ),
        (
            "pow",
            m::pow,
            0x3ff0_0001_0c6f_7a0b,
            0x412e_8480_0000_0000,
            0x4005_bf09_d4a0_f972,
        ),
        (
            "pow",
            m::pow,
            0x4024_0000_0000_0000,
            0x4073_3800_0000_0000,
            0x7fc6_8423_588e_3be1,
        ),
        (
            "pow",
            m::pow,
            0x4024_0000_0000_0000,
            0xc074_0800_0000_0000,
            0x0000_0000_0000_0280,
        ),
        (
            "pow",
            m::pow,
            0x3fef_ffff_ca50_1acb,
            0x41cd_cd65_0000_0000,
            0x36ea_8c16_7961_9156,
        ),
        (
            "pow",
            m::pow,
            0xc00c_0000_0000_0000,
            0x401c_0000_0000_0000,
            0xc0b9_21ee_0000_0000,
        ),
        (
            "pow",
            m::pow,
            0x4008_0000_0000_0000,
            0xc085_2800_0000_0000,
            0x0000_0000_0000_0002,
        ),
        // Power-of-two bases with fractional exponents (would drift ~350 ULP without exact two_prod):
        (
            "pow",
            m::pow,
            0x0000_0000_0000_0001,
            0xbfee_7ef9_db22_d0e5,
            0x7fe6_f9a0_f37f_f894,
        ),
        (
            "pow",
            m::pow,
            0x4090_0000_0000_0000,
            0x4059_1555_5555_5555,
            0x7ea4_28a2_f98d_71d1,
        ),
        (
            "pow",
            m::pow,
            0x4000_0000_0000_0000,
            0xc090_ca00_0000_0000,
            0x0000_0000_0000_0001,
        ),
        (
            "pow",
            m::pow,
            0x3fe0_0000_0000_0000,
            0x4090_ca00_0000_0000,
            0x0000_0000_0000_0001,
        ),
        (
            "atan2",
            m::atan2,
            0xc008_7654_320f_edcc,
            0x401c_df01_2345_678a,
            0xbfd9_a570_aa29_87d4,
        ),
        (
            "atan2",
            m::atan2,
            0xc01f_0123_4567_89ac,
            0xc00a_bcdf_0123_4568,
            0xbfff_a57a_fe54_e7fd,
        ),
        (
            "atan2",
            m::atan2,
            0x3ff0_0000_0000_0000,
            0xbff0_0000_0000_0000,
            0x4002_d97c_7f33_21d2,
        ),
        (
            "atan2",
            m::atan2,
            0x01a5_6e1f_c2f8_f359,
            0x81a5_6e1f_c2f8_f359,
            0x4002_d97c_7f33_21d2,
        ),
        (
            "atan2",
            m::atan2,
            0x7e37_e43c_8800_759c,
            0x7e37_e43c_8800_759c,
            0x3fe9_21fb_5444_2d18,
        ),
        (
            "atan2",
            m::atan2,
            0x3bc7_9ca1_0c92_4223,
            0x3ff0_0000_0000_0000,
            0x3bc7_9ca1_0c92_4223,
        ),
        (
            "hypot",
            m::hypot,
            0xc12e_61c7_1c71_c71c,
            0xc10d_4c00_0000_0000,
            0x412f_4097_3a9e_b7fb,
        ),
        (
            "hypot",
            m::hypot,
            0xc12e_3f0e_38e3_8e39,
            0xc11d_4c00_0000_0000,
            0x4130_cdab_263e_d90b,
        ),
        (
            "hypot",
            m::hypot,
            0x7fac_7b1f_3cac_7433,
            0x7fac_7b1f_3cac_7433,
            0x7fb4_239a_1109_db2a,
        ),
        (
            "hypot",
            m::hypot,
            0x0007_30d6_7819_e8d2,
            0x0007_30d6_7819_e8d2,
            0x000a_2b56_762b_0afd,
        ),
        (
            "hypot",
            m::hypot,
            0x4008_0000_0000_0000,
            0x4010_0000_0000_0000,
            0x4014_0000_0000_0000,
        ),
        (
            "hypot",
            m::hypot,
            0x3ff8_0000_0000_0000,
            0x4006_0000_0000_0000,
            0x4009_0f57_73e4_10e4,
        ),
    ];
    for &(name, f, xbits, ybits, tbits) in binary64 {
        let got = f(f64::from_bits(xbits), f64::from_bits(ybits));
        let d = ulp_distance(got, f64::from_bits(tbits));
        assert!(
            d <= 1,
            "f64 {name}({xbits:#018x}, {ybits:#018x}): got={:#018x}, truth={tbits:#018x}, ulp={d}",
            got.to_bits()
        );
    }

    type Unary32 = (&'static str, fn(f32) -> f32, u32, u32);
    let unary32: &[Unary32] = &[
        ("sin", m::f32::sin, 0x3f9e_0651, 0x3f71_aa5b),
        ("cos", m::f32::cos, 0xc016_1f9a, 0xbf33_1b17),
        ("tan", m::f32::tan, 0xbfb8_ea4b, 0xc0fc_53a8),
        ("asin", m::f32::asin, 0xbef2_5d8d, 0xbefc_7942),
        ("acos", m::f32::acos, 0x3f61_2c28, 0x3efd_dbcf),
        ("atan", m::f32::atan, 0xc145_851f, 0xbfbe_b748),
        ("exp", m::f32::exp, 0x42b1_0000, 0x7f4c_dcc4),
        ("exp2", m::f32::exp2, 0xc30c_4000, 0x0000_01af),
        ("expm1", m::f32::expm1, 0xbe00_0000, 0xbdf0_a577),
        ("log", m::f32::log, 0x3ebe_aa20, 0xbf7c_e10d),
        ("log2", m::f32::log2, 0x40a0_0000, 0x4014_9a78),
        ("log10", m::f32::log10, 0x3eb3_2c03, 0xbee9_78d5),
        ("log1p", m::f32::log1p, 0x3f00_034f, 0x3ecf_9d89),
        ("sinh", m::f32::sinh, 0xbed2_b021, 0xbed8_af42),
        ("cosh", m::f32::cosh, 0xc014_9375, 0x40a4_a00e),
        ("tanh", m::f32::tanh, 0xbe81_a36e, 0xbe7d_dfe1),
        ("asinh", m::f32::asinh, 0xc49a_5000, 0xc0f9_f85f),
        ("acosh", m::f32::acosh, 0x3f8c_2972, 0x3edd_7669),
        ("atanh", m::f32::atanh, 0xbf7f_bb30, 0xc071_a6a3),
        ("cbrt", m::f32::cbrt, 0xc971_2064, 0xc2c7_2c6d),
        ("sqrt", m::f32::sqrt, 0x4000_0000, 0x3fb5_04f3),
    ];
    for &(name, f, xbits, tbits) in unary32 {
        let got = f(f32::from_bits(xbits));
        let d = ulp_distance_f32(got, f32::from_bits(tbits));
        assert_eq!(
            d,
            0,
            "f32 {name}({xbits:#010x}): got={:#010x}, truth={tbits:#010x}, ulp={d}",
            got.to_bits()
        );
    }

    type Binary32 = (&'static str, fn(f32, f32) -> f32, u32, u32, u32);
    let binary32: &[Binary32] = &[
        ("pow", m::f32::pow, 0x4127_75a5, 0x40fe_dcbb, 0x4cfc_a21e),
        (
            "atan2",
            m::f32::atan2,
            0xc043_b2a2,
            0x40e6_f809,
            0xbecd_2b86,
        ),
        (
            "hypot",
            m::f32::hypot,
            0xc973_0e39,
            0xc86a_6000,
            0x497a_04ba,
        ),
    ];
    for &(name, f, xbits, ybits, tbits) in binary32 {
        let got = f(f32::from_bits(xbits), f32::from_bits(ybits));
        let d = ulp_distance_f32(got, f32::from_bits(tbits));
        assert_eq!(
            d,
            0,
            "f32 {name}({xbits:#010x}, {ybits:#010x}): got={:#010x}, truth={tbits:#010x}, ulp={d}",
            got.to_bits()
        );
    }
}
