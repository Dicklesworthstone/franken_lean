//! Pure algebraic property, positive-characteristic (`ZMod 2`/`BitVec 8`),
//! non-ring head (`Nat.sub`/`Div`/`Inv`), and forged-certificate tests inside
//! `fln-anvil` (zero kernel/checker/hash dependency — `WORKSPACE_GRAPH.txt` clean,
//! bead `U4-T`).

#![forbid(unsafe_code)]

use std::ops::{Add, Mul, Neg, Sub};

use fln_anvil::poly_fingerprint::{
    FingerprintDecision, MERSENNE_61, PolyBypassReason, PolyExpr, PolyFingerprintConfig,
    PolyLimits, RingCharacteristic, extract_ring_poly_from_expr, prefilter_poly_equality,
};
use fln_anvil::ring_cert::{
    CanonicalPoly, RING_CERT_VERSION, RingCertError, RingProveOutcome, prove_poly_equality,
    verify_ring_cert_v1,
};
use fln_bignum::int::BigInt;
use fln_core::expr::{Expr, FVarId, Literal, NatLit};
use fln_core::name::Name;

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn range(&mut self, lo: i64, hi_incl: i64) -> i64 {
        let span = (hi_incl - lo + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }
}

fn rand_poly(rng: &mut SplitMix64, depth: u32, max_vars: u32) -> PolyExpr {
    if depth == 0 {
        if rng.next_u64() % 3 == 0 {
            PolyExpr::constant(rng.range(-5, 5))
        } else {
            PolyExpr::var((rng.next_u64() % u64::from(max_vars)) as u32)
        }
    } else {
        match rng.next_u64() % 5 {
            0 => PolyExpr::add(
                rand_poly(rng, depth - 1, max_vars),
                rand_poly(rng, depth - 1, max_vars),
            ),
            1 => PolyExpr::sub(
                rand_poly(rng, depth - 1, max_vars),
                rand_poly(rng, depth - 1, max_vars),
            ),
            2 => PolyExpr::mul(
                rand_poly(rng, depth - 1, max_vars),
                rand_poly(rng, depth - 1, max_vars),
            ),
            3 => PolyExpr::neg(rand_poly(rng, depth - 1, max_vars)),
            _ => PolyExpr::pow(rand_poly(rng, depth - 1, max_vars), 2),
        }
    }
}

#[test]
fn schwartz_zippel_prunes_over_99_9_percent_unequal_and_certifies_2000_identities() {
    let mut rng = SplitMix64(0x5A17_2026_1218_0004);
    let cfg = PolyFingerprintConfig::default();
    let seed = 0x1234_5678_9ABC_DEF0;

    // 1. 2,000 random multivariate polynomial identities (up to 12 vars, degree <= 16).
    let mut equal_certified = 0usize;
    for _ in 0..2_000 {
        let a = rand_poly(&mut rng, 2, 12);
        let b = rand_poly(&mut rng, 2, 12);
        let c = rand_poly(&mut rng, 1, 12);
        // Universal identity: (a + b) * c  ==  c * b + a * c
        let lhs = PolyExpr::mul(PolyExpr::add(a.clone(), b.clone()), c.clone());
        let rhs = PolyExpr::add(PolyExpr::mul(c.clone(), b), PolyExpr::mul(a, c));
        match prove_poly_equality(
            &lhs,
            &rhs,
            RingCharacteristic::CharZeroOrUniversal,
            seed,
            cfg,
            None,
        ) {
            RingProveOutcome::Certified(cert) => {
                verify_ring_cert_v1(&cert, cfg.limits).expect("valid cert must verify");
                equal_certified += 1;
            }
            other => panic!("universal polynomial identity MUST certify, got {other:?}"),
        }
    }
    assert_eq!(equal_certified, 2_000);

    // 2. 2,000 random non-identities -> >99.9% pruned in O(1) without expanding!
    let mut pruned_o1 = 0usize;
    for _ in 0..2_000 {
        let p = rand_poly(&mut rng, 2, 12);
        let delta = PolyExpr::constant(rng.range(1, 7));
        let lhs = p.clone();
        let rhs = PolyExpr::add(p, delta);
        match prove_poly_equality(
            &lhs,
            &rhs,
            RingCharacteristic::CharZeroOrUniversal,
            seed,
            cfg,
            None,
        ) {
            RingProveOutcome::PrunedUnequal { .. } => pruned_o1 += 1,
            RingProveOutcome::ExactUnequal { .. } => {}
            other => panic!("unequal pair MUST NEVER certify: {other:?}"),
        }
    }
    let pruned_pct = (pruned_o1 as f64) * 100.0 / 2_000.0;
    assert!(
        pruned_pct >= 99.9,
        "expected >=99.9% O(1) disproof pruning, got {pruned_pct:.3}%"
    );

    // 3. Exact modular-kernel collision (2^61 - 1) * x == 0 collides in F_{2^61-1}
    //    AND MUST be rejected by exact normal-form comparison (0 unsound accepts)!
    let m61_big = BigInt::from_i64(MERSENNE_61 as i64);
    let kernel_lhs = PolyExpr::mul(PolyExpr::constant_bigint(m61_big), PolyExpr::var(0));
    let kernel_rhs = PolyExpr::constant(0);
    match prove_poly_equality(
        &kernel_lhs,
        &kernel_rhs,
        RingCharacteristic::CharZeroOrUniversal,
        seed,
        cfg,
        None,
    ) {
        RingProveOutcome::ExactUnequal {
            had_fingerprint_collision: true,
        } => {}
        other => {
            panic!("(2^61 - 1)*x == 0 MUST collide in F_p and be rejected exactly, got {other:?}")
        }
    }

    // 4. Forged certificate mutant: corrupt 1 coefficient inside a valid cert -> refused!
    let lhs = PolyExpr::add(PolyExpr::var(0), PolyExpr::var(1));
    let rhs = PolyExpr::add(PolyExpr::var(1), PolyExpr::var(0));
    let RingProveOutcome::Certified(mut forged) = prove_poly_equality(
        &lhs,
        &rhs,
        RingCharacteristic::CharZeroOrUniversal,
        seed,
        cfg,
        None,
    ) else {
        panic!("x + y = y + x must certify");
    };
    forged.canonical_normal_form = CanonicalPoly::from_const(BigInt::from_i64(999));
    assert_eq!(
        verify_ring_cert_v1(&forged, cfg.limits),
        Err(RingCertError::LhsNormalFormMismatch)
    );
    forged.version = RING_CERT_VERSION + 99;
    assert_eq!(
        verify_ring_cert_v1(&forged, cfg.limits),
        Err(RingCertError::UnsupportedVersion(RING_CERT_VERSION + 99))
    );
}

#[test]
fn positive_characteristic_zmod2_bitvec8_and_non_ring_heads_zero_false_prunes() {
    let cfg = PolyFingerprintConfig::default();
    let seed = 42;

    // ZMod 2 identity: x + x = 0 (FALSE over Z / F_{2^61-1}, TRUE in CharP 2!).
    let x = PolyExpr::var(0);
    let x_plus_x = PolyExpr::add(x.clone(), x);
    let zero = PolyExpr::constant(0);

    // Under PositivePrime(2), evaluates in F_2 -> CandidateEqual (NEVER falsely pruned!).
    let d_zmod2 = prefilter_poly_equality(
        &x_plus_x,
        &zero,
        RingCharacteristic::PositivePrime(2),
        seed,
        cfg,
    );
    assert!(
        matches!(d_zmod2, FingerprintDecision::CandidateEqual { .. }),
        "x + x = 0 in ZMod 2 MUST NOT be falsely pruned: {d_zmod2:?}"
    );

    // Under BitVec 8 (composite characteristic 2^8 = 256): bypasses cleanly!
    let d_bv8 = prefilter_poly_equality(
        &x_plus_x,
        &zero,
        RingCharacteristic::PositiveCompositeOrUnknown,
        seed,
        cfg,
    );
    assert_eq!(
        d_bv8,
        FingerprintDecision::Bypassed(PolyBypassReason::PositiveCharacteristic)
    );

    // Non-ring head guard: Lean truncated `Nat.sub` and total-by-zero `HDiv.hDiv`/`Inv.inv`!
    let a = Expr::fvar(FVarId(Name::from_components(["a"])));
    let b = Expr::fvar(FVarId(Name::from_components(["b"])));
    let nat_sub = Expr::app(
        Expr::app(
            Expr::const_(Name::from_components(["Nat", "sub"]), Vec::new()),
            a.clone(),
        ),
        b.clone(),
    );
    assert!(matches!(
        extract_ring_poly_from_expr(&nat_sub, PolyLimits::default()),
        Err(PolyBypassReason::NonRingHead(ref h)) if h == "Nat.sub"
    ));

    let div_expr = Expr::app(
        Expr::app(
            Expr::const_(Name::from_components(["Div", "div"]), Vec::new()),
            a.clone(),
        ),
        Expr::lit(Literal::Nat(NatLit::from_u64(0))),
    );
    assert!(matches!(
        extract_ring_poly_from_expr(&div_expr, PolyLimits::default()),
        Err(PolyBypassReason::NonRingHead(ref h)) if h == "Div.div"
    ));

    // Opaque uninterpreted function head `f a` -> graceful fallback with zero panics!
    let opaque = Expr::app(
        Expr::const_(Name::from_components(["myOpaqueFn"]), Vec::new()),
        a,
    );
    assert!(matches!(
        extract_ring_poly_from_expr(&opaque, PolyLimits::default()),
        Err(PolyBypassReason::NonRingHead(ref h)) if h == "myOpaqueFn"
    ));

    // Rollback flag `--no-poly-fingerprint` (`enabled = false`) disables pre-filter cleanly.
    let disabled_cfg = PolyFingerprintConfig {
        enabled: false,
        ..PolyFingerprintConfig::default()
    };
    assert_eq!(
        prefilter_poly_equality(
            &x_plus_x,
            &zero,
            RingCharacteristic::CharZeroOrUniversal,
            seed,
            disabled_cfg,
        ),
        FingerprintDecision::Disabled
    );
}
