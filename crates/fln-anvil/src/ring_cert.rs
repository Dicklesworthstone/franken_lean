//! Canonical Horner/monomial ring normalization & constructive kernel-checked
//! `RingNormalizationCertV1` proof synthesis (`AG-05`, Family 07, bead `U4`).
//!
//! # FL-INV-06 Boundary
//! `fln-anvil` has ZERO dependency on `fln-kernel`, `fln-checker`, `fln-admission`,
//! or `fln-hash`. This module produces:
//! 1. An exact canonical multivariate polynomial normal form (`CanonicalPoly`),
//! 2. An independently checkable [`RingNormalizationCertV1`] data witness, and
//! 3. A constructive Lean kernel [`Expr`] proof term built strictly from
//!    `Eq.refl`, `Eq.trans`, `Eq.symm`, `congrArg`, and target ring/semiring
//!    axiom lemmas ([`RingAxiomEnv`]), so **symbolic multi-variable identities**
//!    (not merely ground `@Eq.refl` evaluations!) type-check directly in Crucible K1
//!    and `fln-checker` via `crates/fln::Engine::admit_declaration`.
//!
//! A Schwartz–Zippel fingerprint collision (even the exact modular-kernel collision
//! $(2^{61} - 1) x = 0$) can NEVER cause an unsound acceptance because exact
//! canonical comparison + kernel proof checking reject every unequal pair.

use std::collections::BTreeMap;

use fln_bignum::int::BigInt;
use fln_core::expr::{Expr, FVarId};
use fln_core::level::Level;
use fln_core::name::Name;

use crate::poly_fingerprint::{
    FingerprintDecision, Mersenne61PolyFingerprint, PolyBypassReason, PolyExpr,
    PolyFingerprintConfig, PolyLimits, RingCharacteristic, prefilter_poly_equality,
};

/// Wire/schema version of [`RingNormalizationCertV1`].
pub const RING_CERT_VERSION: u16 = 1;

/// Sorted monomial represented as `(var_idx, exponent)` pairs with `exponent > 0`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Monomial(pub Vec<(u32, u32)>);

impl Monomial {
    pub const fn one() -> Self {
        Self(Vec::new())
    }

    pub fn var(v: u32) -> Self {
        Self(vec![(v, 1)])
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.0.len() + other.0.len());
        let (mut i, mut j) = (0, 0);
        while i < self.0.len() && j < other.0.len() {
            let (vi, ei) = self.0[i];
            let (vj, ej) = other.0[j];
            if vi < vj {
                out.push((vi, ei));
                i += 1;
            } else if vj < vi {
                out.push((vj, ej));
                j += 1;
            } else {
                out.push((vi, ei.saturating_add(ej)));
                i += 1;
                j += 1;
            }
        }
        out.extend_from_slice(&self.0[i..]);
        out.extend_from_slice(&other.0[j..]);
        Self(out)
    }

    pub fn degree(&self) -> u32 {
        self.0
            .iter()
            .fold(0u32, |acc, &(_, e)| acc.saturating_add(e))
    }
}

/// Exact canonical multivariate polynomial over $\mathbb{Z}[x_0, x_1, \dots]$
/// with zero coefficients stripped (`BTreeMap` guarantees `FL-INV-01` canonical order).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CanonicalPoly {
    pub terms: BTreeMap<Monomial, BigInt>,
}

impl CanonicalPoly {
    pub fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    pub fn from_const(c: BigInt) -> Self {
        let mut terms = BTreeMap::new();
        if !c.is_zero() {
            terms.insert(Monomial::one(), c);
        }
        Self { terms }
    }

    pub fn from_var(v: u32) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(Monomial::var(v), BigInt::from_i64(1));
        Self { terms }
    }

    pub fn add(&self, other: &Self, max_terms: usize) -> Result<Self, PolyBypassReason> {
        let mut out = self.terms.clone();
        for (m, c) in &other.terms {
            let next = match out.get(m) {
                Some(prev) => prev.add(c),
                None => c.clone(),
            };
            if next.is_zero() {
                out.remove(m);
            } else {
                out.insert(m.clone(), next);
                if out.len() > max_terms {
                    return Err(PolyBypassReason::NodeLimitExceeded { limit: max_terms });
                }
            }
        }
        Ok(Self { terms: out })
    }

    pub fn neg(&self) -> Self {
        let mut terms = BTreeMap::new();
        for (m, c) in &self.terms {
            terms.insert(m.clone(), c.neg());
        }
        Self { terms }
    }

    pub fn sub(&self, other: &Self, max_terms: usize) -> Result<Self, PolyBypassReason> {
        self.add(&other.neg(), max_terms)
    }

    pub fn mul(&self, other: &Self, limits: PolyLimits) -> Result<Self, PolyBypassReason> {
        let mut out: BTreeMap<Monomial, BigInt> = BTreeMap::new();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &other.terms {
                let m = m1.mul(m2);
                if m.degree() > limits.max_degree {
                    return Err(PolyBypassReason::DegreeLimitExceeded {
                        degree: m.degree(),
                        limit: limits.max_degree,
                    });
                }
                let prod = c1.mul(c2);
                let next = match out.get(&m) {
                    Some(prev) => prev.add(&prod),
                    None => prod,
                };
                if next.is_zero() {
                    out.remove(&m);
                } else {
                    out.insert(m, next);
                    if out.len() > limits.max_terms {
                        return Err(PolyBypassReason::NodeLimitExceeded {
                            limit: limits.max_terms,
                        });
                    }
                }
            }
        }
        Ok(Self { terms: out })
    }

    /// Normalize a [`PolyExpr`] into its exact canonical polynomial under `limits`.
    pub fn normalize(expr: &PolyExpr, limits: PolyLimits) -> Result<Self, PolyBypassReason> {
        expr.check_bounds(limits)?;
        fn go(expr: &PolyExpr, limits: PolyLimits) -> Result<CanonicalPoly, PolyBypassReason> {
            match expr {
                PolyExpr::Const(c) => Ok(CanonicalPoly::from_const(c.clone())),
                PolyExpr::Var(v) => Ok(CanonicalPoly::from_var(*v)),
                PolyExpr::Neg(a) => Ok(go(a, limits)?.neg()),
                PolyExpr::Add(a, b) => go(a, limits)?.add(&go(b, limits)?, limits.max_terms),
                PolyExpr::Sub(a, b) => go(a, limits)?.sub(&go(b, limits)?, limits.max_terms),
                PolyExpr::Mul(a, b) => go(a, limits)?.mul(&go(b, limits)?, limits),
                PolyExpr::Pow(a, exp) => {
                    let mut base = go(a, limits)?;
                    let mut acc = CanonicalPoly::from_const(BigInt::from_i64(1));
                    let mut e = *exp;
                    while e > 0 {
                        if e & 1 == 1 {
                            acc = acc.mul(&base, limits)?;
                        }
                        e >>= 1;
                        if e > 0 {
                            base = base.mul(&base, limits)?;
                        }
                    }
                    Ok(acc)
                }
            }
        }
        go(expr, limits)
    }

    /// Canonical Horner-factored expression representation (nested by lowest variable index).
    pub fn to_horner_poly_expr(&self) -> PolyExpr {
        fn horner_rec(terms: &[(Monomial, BigInt)], min_var: u32) -> PolyExpr {
            if terms.is_empty() {
                return PolyExpr::constant(0);
            }
            // Find smallest variable >= min_var occurring in any term.
            let next_var = terms
                .iter()
                .flat_map(|(m, _)| m.0.iter().map(|&(v, _)| v))
                .filter(|&v| v >= min_var)
                .min();
            let Some(v) = next_var else {
                // Only constant term remains.
                let mut sum = BigInt::from_i64(0);
                for (_, c) in terms {
                    sum = sum.add(c);
                }
                return PolyExpr::Const(sum);
            };
            // Partition terms by exponent of `v`.
            let mut by_exp: BTreeMap<u32, Vec<(Monomial, BigInt)>> = BTreeMap::new();
            let mut max_e = 0u32;
            for (m, c) in terms {
                let mut e_v = 0u32;
                let mut rest = Vec::with_capacity(m.0.len());
                for &(var, exp) in &m.0 {
                    if var == v {
                        e_v = exp;
                    } else {
                        rest.push((var, exp));
                    }
                }
                if e_v > max_e {
                    max_e = e_v;
                }
                by_exp
                    .entry(e_v)
                    .or_default()
                    .push((Monomial(rest), c.clone()));
            }
            // Build Horner form: (((a_d * v + a_{d-1}) * v + ...) * v + a_0)
            let mut acc = horner_rec(by_exp.get(&max_e).map(Vec::as_slice).unwrap_or(&[]), v + 1);
            for e in (0..max_e).rev() {
                acc = acc * PolyExpr::var(v);
                if let Some(bucket) = by_exp.get(&e) {
                    let coeff = horner_rec(bucket, v + 1);
                    acc = acc + coeff;
                }
            }
            acc
        }
        let pairs: Vec<(Monomial, BigInt)> = self
            .terms
            .iter()
            .map(|(m, c)| (m.clone(), c.clone()))
            .collect();
        horner_rec(&pairs, 0)
    }
}

/// Untrusted ring-normalization certificate emitted by `fln-anvil` (`FL-INV-06`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RingNormalizationCertV1 {
    pub version: u16,
    pub lhs: PolyExpr,
    pub rhs: PolyExpr,
    pub canonical_normal_form: CanonicalPoly,
    pub horner_witness: PolyExpr,
    pub fingerprint: Option<Mersenne61PolyFingerprint>,
    /// Optional constructive kernel `Expr` proof term for `lhs = rhs` over a
    /// target [`RingAxiomEnv`] (independently checked by Crucible K1 + `fln-checker`!).
    pub candidate_proof_expr: Option<Expr>,
}

/// Typed certificate validation refusal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RingCertError {
    UnsupportedVersion(u16),
    LhsNormalFormMismatch,
    RhsNormalFormMismatch,
    HornerWitnessMismatch,
    Limits(PolyBypassReason),
}

/// Outcome of the combined Schwartz–Zippel + Horner normalization pipeline.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RingProveOutcome {
    /// Pruned in $O(1)$ by Schwartz–Zippel fingerprint over $\mathbb{F}_p$ without expanding!
    PrunedUnequal {
        lhs_fp: Mersenne61PolyFingerprint,
        rhs_fp: Mersenne61PolyFingerprint,
    },
    /// Fingerprints matched (or pre-filter disabled/bypassed), exact normal forms differed.
    /// Catches every crafted hash collision including $(2^{61} - 1) x = 0$!
    ExactUnequal { had_fingerprint_collision: bool },
    /// Exact normal forms matched; emits certificate + optional kernel `Expr` proof candidate.
    Certified(RingNormalizationCertV1),
    /// Exceeded limits (`FL-INV-07`).
    Bypassed(PolyBypassReason),
}

/// Independently verify a [`RingNormalizationCertV1`] purely in `fln-anvil` (before/in
/// addition to Crucible K1 + `fln-checker` admission!). Rejects any tampered coefficient.
// FLN-FL-INV-06-CERTIFICATE-BOUNDARY: ring-normalization-certificate-check
pub fn verify_ring_cert_v1(
    cert: &RingNormalizationCertV1,
    limits: PolyLimits,
) -> Result<(), RingCertError> {
    if cert.version != RING_CERT_VERSION {
        return Err(RingCertError::UnsupportedVersion(cert.version));
    }
    let lhs_nf = CanonicalPoly::normalize(&cert.lhs, limits).map_err(RingCertError::Limits)?;
    if lhs_nf != cert.canonical_normal_form {
        return Err(RingCertError::LhsNormalFormMismatch);
    }
    let rhs_nf = CanonicalPoly::normalize(&cert.rhs, limits).map_err(RingCertError::Limits)?;
    if rhs_nf != cert.canonical_normal_form {
        return Err(RingCertError::RhsNormalFormMismatch);
    }
    let horner_nf =
        CanonicalPoly::normalize(&cert.horner_witness, limits).map_err(RingCertError::Limits)?;
    if horner_nf != cert.canonical_normal_form {
        return Err(RingCertError::HornerWitnessMismatch);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Constructive Kernel Proof Synthesis Over Target Ring Axiom Dictionary
// ---------------------------------------------------------------------------

/// Names of the carrier type, operations, and commutative-ring axioms present in
/// the target Lean environment (e.g., polymorphic `CommRing` axiom dictionary or
/// `Init.Data.Int.Basic` lemmas).
#[derive(Debug, Clone)]
pub struct RingAxiomEnv {
    pub carrier: Expr,
    pub carrier_level: Level,
    pub zero: Expr,
    pub one: Expr,
    pub add: Expr,
    pub neg: Expr,
    pub sub: Expr,
    pub mul: Expr,
    // Equality combinators (`@Eq.{u} α a b`, `@Eq.refl.{u} α a`, `@Eq.symm.{u} α a b h`, `@Eq.trans.{u} α a b c h1 h2`, `@congrArg.{u, u} α α a b f h`)
    pub eq_refl: Expr,
    pub eq_symm: Expr,
    pub eq_trans: Expr,
    pub congr_arg: Expr,
    // Ring axioms (each quantified over `a, b, c : carrier`):
    pub add_comm: Expr,       // a + b = b + a
    pub add_assoc: Expr,      // (a + b) + c = a + (b + c)
    pub zero_add: Expr,       // 0 + a = a
    pub add_zero: Expr,       // a + 0 = a
    pub mul_comm: Expr,       // a * b = b * a
    pub mul_assoc: Expr,      // (a * b) * c = a * (b * c)
    pub one_mul: Expr,        // 1 * a = a
    pub mul_one: Expr,        // a * 1 = a
    pub zero_mul: Expr,       // 0 * a = 0
    pub mul_zero: Expr,       // a * 0 = 0
    pub left_distrib: Expr,   // a * (b + c) = a * b + a * c
    pub right_distrib: Expr,  // (a + b) * c = a * c + b * c
    pub sub_eq_add_neg: Expr, // a - b = a + (-b)
    pub neg_add_cancel: Expr, // (-a) + a = 0
    pub neg_zero: Expr,       // -0 = 0
    pub neg_neg: Expr,        // -(-a) = a
    pub neg_add: Expr,        // -(a + b) = (-a) + (-b)
    pub neg_mul: Expr,        // (-a) * b = -(a * b)
    pub mul_neg: Expr,        // a * (-b) = -(a * b)
}

impl RingAxiomEnv {
    /// Standard polymorphic `Ring` axiom namespace (`Ring.R : Type`, `Ring.zero`, ...),
    /// usable in any environment declaring those constants (including zero-mock K1+checker tests).
    pub fn standard_ring_namespace() -> Self {
        let u1 = Level::succ(Level::zero()).expect("level 1");
        let nm = |parts: &[&str]| Name::from_components(parts.iter().copied());
        let c0 = |parts: &[&str]| Expr::const_(nm(parts), Vec::new());
        Self {
            carrier: c0(&["Ring", "R"]),
            carrier_level: u1.clone(),
            zero: c0(&["Ring", "zero"]),
            one: c0(&["Ring", "one"]),
            add: c0(&["Ring", "add"]),
            neg: c0(&["Ring", "neg"]),
            sub: c0(&["Ring", "sub"]),
            mul: c0(&["Ring", "mul"]),
            eq_refl: Expr::const_(nm(&["Eq", "refl"]), vec![u1.clone()]),
            eq_symm: Expr::const_(nm(&["Eq", "symm"]), vec![u1.clone()]),
            eq_trans: Expr::const_(nm(&["Eq", "trans"]), vec![u1.clone()]),
            congr_arg: Expr::const_(nm(&["congrArg"]), vec![u1.clone(), u1]),
            add_comm: c0(&["Ring", "add_comm"]),
            add_assoc: c0(&["Ring", "add_assoc"]),
            zero_add: c0(&["Ring", "zero_add"]),
            add_zero: c0(&["Ring", "add_zero"]),
            mul_comm: c0(&["Ring", "mul_comm"]),
            mul_assoc: c0(&["Ring", "mul_assoc"]),
            one_mul: c0(&["Ring", "one_mul"]),
            mul_one: c0(&["Ring", "mul_one"]),
            zero_mul: c0(&["Ring", "zero_mul"]),
            mul_zero: c0(&["Ring", "mul_zero"]),
            left_distrib: c0(&["Ring", "left_distrib"]),
            right_distrib: c0(&["Ring", "right_distrib"]),
            sub_eq_add_neg: c0(&["Ring", "sub_eq_add_neg"]),
            neg_add_cancel: c0(&["Ring", "neg_add_cancel"]),
            neg_zero: c0(&["Ring", "neg_zero"]),
            neg_neg: c0(&["Ring", "neg_neg"]),
            neg_add: c0(&["Ring", "neg_add"]),
            neg_mul: c0(&["Ring", "neg_mul"]),
            mul_neg: c0(&["Ring", "mul_neg"]),
        }
    }

    fn app2(f: &Expr, a: &Expr, b: &Expr) -> Expr {
        Expr::app(Expr::app(f.clone(), a.clone()), b.clone())
    }

    fn app3(f: &Expr, a: &Expr, b: &Expr, c: &Expr) -> Expr {
        Expr::app(Self::app2(f, a, b), c.clone())
    }

    pub fn mk_add(&self, a: &Expr, b: &Expr) -> Expr {
        Self::app2(&self.add, a, b)
    }

    pub fn mk_sub(&self, a: &Expr, b: &Expr) -> Expr {
        Self::app2(&self.sub, a, b)
    }

    pub fn mk_neg(&self, a: &Expr) -> Expr {
        Expr::app(self.neg.clone(), a.clone())
    }

    pub fn mk_mul(&self, a: &Expr, b: &Expr) -> Expr {
        Self::app2(&self.mul, a, b)
    }

    /// Encode a [`PolyExpr`] directly into its un-normalized Lean [`Expr`] over `var_exprs`.
    pub fn poly_to_expr(&self, poly: &PolyExpr, var_exprs: &[Expr]) -> Option<Expr> {
        match poly {
            PolyExpr::Const(c) => {
                let n = bigint_to_i64_small(c)?;
                Some(self.const_expr(n))
            }
            PolyExpr::Var(v) => var_exprs.get(*v as usize).cloned(),
            PolyExpr::Neg(a) => Some(self.mk_neg(&self.poly_to_expr(a, var_exprs)?)),
            PolyExpr::Add(a, b) => Some(self.mk_add(
                &self.poly_to_expr(a, var_exprs)?,
                &self.poly_to_expr(b, var_exprs)?,
            )),
            PolyExpr::Sub(a, b) => Some(self.mk_sub(
                &self.poly_to_expr(a, var_exprs)?,
                &self.poly_to_expr(b, var_exprs)?,
            )),
            PolyExpr::Mul(a, b) => Some(self.mk_mul(
                &self.poly_to_expr(a, var_exprs)?,
                &self.poly_to_expr(b, var_exprs)?,
            )),
            PolyExpr::Pow(a, exp) => {
                if *exp == 0 {
                    Some(self.one.clone())
                } else {
                    let base = self.poly_to_expr(a, var_exprs)?;
                    let mut acc = base.clone();
                    for _ in 1..*exp {
                        acc = self.mk_mul(&acc, &base);
                    }
                    Some(acc)
                }
            }
        }
    }

    /// Canonical unary-tally encoding of a small integer constant:
    /// `0 -> zero`, `1 -> one`, `k > 1 -> one + (k-1)`, `-k -> -(k)`.
    fn const_expr(&self, n: i64) -> Expr {
        if n == 0 {
            self.zero.clone()
        } else if n > 0 {
            self.pos_const_expr(n as u64)
        } else {
            self.mk_neg(&self.pos_const_expr(n.unsigned_abs()))
        }
    }

    fn pos_const_expr(&self, n: u64) -> Expr {
        if n <= 1 {
            self.one.clone()
        } else {
            self.mk_add(&self.one, &self.pos_const_expr(n - 1))
        }
    }

    fn refl(&self, a: &Expr) -> Expr {
        Self::app2(&self.eq_refl, &self.carrier, a)
    }

    fn symm(&self, a: &Expr, b: &Expr, h: Expr) -> Expr {
        Expr::app(Self::app3(&self.eq_symm, &self.carrier, a, b), h)
    }

    fn trans(&self, a: &Expr, b: &Expr, c: &Expr, h1: Expr, h2: Expr) -> Expr {
        let step = Expr::app(Self::app3(&self.eq_trans, &self.carrier, a, b), c.clone());
        Expr::app(Expr::app(step, h1), h2)
    }

    /// Apply `congrArg (f : R -> R) (h : a = b) : f a = f b`.
    fn congr_unary(&self, f: Expr, a: &Expr, b: &Expr, h: Expr) -> Expr {
        let step = Self::app3(&self.congr_arg, &self.carrier, &self.carrier, a);
        Expr::app(Expr::app(Expr::app(step, b.clone()), f), h)
    }

    fn congr_add_left(&self, a1: &Expr, a2: &Expr, b: &Expr, h: Expr) -> Expr {
        // f := fun x : R => add x b (lift loose BVars in b across the new binder!)
        let b_lifted = b.lift_loose(0, 1).expect("lift loose bvars");
        let body = self.mk_add(&Expr::bvar(0).expect("bvar 0"), &b_lifted);
        let lam = Expr::lam(
            Name::from_components(["_x"]),
            self.carrier.clone(),
            body,
            fln_core::expr::BinderInfo::Default,
        );
        self.congr_unary(lam, a1, a2, h)
    }

    fn congr_add_right(&self, a: &Expr, b1: &Expr, b2: &Expr, h: Expr) -> Expr {
        let f = Expr::app(self.add.clone(), a.clone());
        self.congr_unary(f, b1, b2, h)
    }

    fn congr_add(&self, a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr, ha: Expr, hb: Expr) -> Expr {
        let mid = self.mk_add(a2, b1);
        let h1 = self.congr_add_left(a1, a2, b1, ha);
        let h2 = self.congr_add_right(a2, b1, b2, hb);
        self.trans(&self.mk_add(a1, b1), &mid, &self.mk_add(a2, b2), h1, h2)
    }

    fn congr_mul_left(&self, a1: &Expr, a2: &Expr, b: &Expr, h: Expr) -> Expr {
        let b_lifted = b.lift_loose(0, 1).expect("lift loose bvars");
        let body = self.mk_mul(&Expr::bvar(0).expect("bvar 0"), &b_lifted);
        let lam = Expr::lam(
            Name::from_components(["_x"]),
            self.carrier.clone(),
            body,
            fln_core::expr::BinderInfo::Default,
        );
        self.congr_unary(lam, a1, a2, h)
    }

    fn congr_mul_right(&self, a: &Expr, b1: &Expr, b2: &Expr, h: Expr) -> Expr {
        let f = Expr::app(self.mul.clone(), a.clone());
        self.congr_unary(f, b1, b2, h)
    }

    fn congr_mul(&self, a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr, ha: Expr, hb: Expr) -> Expr {
        let mid = self.mk_mul(a2, b1);
        let h1 = self.congr_mul_left(a1, a2, b1, ha);
        let h2 = self.congr_mul_right(a2, b1, b2, hb);
        self.trans(&self.mk_mul(a1, b1), &mid, &self.mk_mul(a2, b2), h1, h2)
    }

    fn congr_neg(&self, a1: &Expr, a2: &Expr, h: Expr) -> Expr {
        self.congr_unary(self.neg.clone(), a1, a2, h)
    }
}

fn bigint_to_i64_small(v: &BigInt) -> Option<i64> {
    let limbs = v.magnitude().limbs_le();
    if limbs.len() > 1 {
        return None;
    }
    let mag = limbs.first().copied().unwrap_or(0);
    if mag > 512 {
        return None;
    }
    let signed = if v.is_negative() {
        -(mag as i64)
    } else {
        mag as i64
    };
    Some(signed)
}

/// Constructive canonical monomial: sorted variable indices `v_0 <= v_1 <= ...`.
/// Represented in Lean as right-nested `x_{v_0} * (x_{v_1} * ... * 1)` (empty = `1`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FlatMonomial(Vec<u32>);

impl FlatMonomial {
    fn to_expr(&self, env: &RingAxiomEnv, vars: &[Expr]) -> Expr {
        let mut acc = env.one.clone();
        for &v in self.0.iter().rev() {
            acc = env.mk_mul(&vars[v as usize], &acc);
        }
        acc
    }
}

/// Constructive canonical polynomial: strictly ascending list of `(FlatMonomial, coeff != 0)`
/// encoded in Lean as right-nested `(c_0 * m_0) + ((c_1 * m_1) + ... + 0)` (empty = `0`).
#[derive(Debug, Clone, PartialEq, Eq)]
struct NormForm(Vec<(FlatMonomial, i64)>);

impl NormForm {
    fn to_expr(&self, env: &RingAxiomEnv, vars: &[Expr]) -> Expr {
        let mut acc = env.zero.clone();
        for (m, c) in self.0.iter().rev() {
            let term = env.mk_mul(&env.const_expr(*c), &m.to_expr(env, vars));
            acc = env.mk_add(&term, &acc);
        }
        acc
    }
}

/// Constructive ring-proof compiler producing exact kernel-checkable equality proofs
/// `e = nf(e)` over `RingAxiomEnv`.
struct ProofCompiler<'a> {
    env: &'a RingAxiomEnv,
    vars: &'a [Expr],
    steps: usize,
    max_steps: usize,
}

impl<'a> ProofCompiler<'a> {
    fn tick(&mut self) -> Option<()> {
        self.steps += 1;
        if self.steps > self.max_steps {
            None
        } else {
            Some(())
        }
    }

    /// Proof of `pos(a) + pos(b) = pos(a + b)` for `a, b >= 1`.
    fn proof_add_pos(&mut self, a: u64, b: u64) -> Option<Expr> {
        self.tick()?;
        let ea = self.env.pos_const_expr(a);
        let eb = self.env.pos_const_expr(b);
        if a == 1 {
            return Some(self.env.refl(&self.env.mk_add(&ea, &eb)));
        }
        // pos(a) + pos(b) = (1 + pos(a-1)) + pos(b)
        //   =[add_assoc]=> 1 + (pos(a-1) + pos(b))
        //   =[congr_add_right IH]=> 1 + pos(a-1+b) = pos(a+b)
        let ea1 = self.env.pos_const_expr(a - 1);
        let rhs_sub = self.env.pos_const_expr(a - 1 + b);
        let h1 = RingAxiomEnv::app3(&self.env.add_assoc, &self.env.one, &ea1, &eb);
        let ih = self.proof_add_pos(a - 1, b)?;
        let h2 = self
            .env
            .congr_add_right(&self.env.one, &self.env.mk_add(&ea1, &eb), &rhs_sub, ih);
        let lhs = self.env.mk_add(&ea, &eb);
        let mid = self.env.mk_add(&self.env.one, &self.env.mk_add(&ea1, &eb));
        let rhs = self.env.pos_const_expr(a + b);
        Some(self.env.trans(&lhs, &mid, &rhs, h1, h2))
    }

    /// Proof of `(-pos(a)) + pos(b) = const(b - a)` for `a, b >= 1`.
    fn proof_neg_pos_add_pos(&mut self, a: u64, b: u64) -> Option<Expr> {
        self.tick()?;
        let ea = self.env.pos_const_expr(a);
        let eb = self.env.pos_const_expr(b);
        let neg_ea = self.env.mk_neg(&ea);
        if a == b {
            // (-ea) + ea = 0
            return Some(Expr::app(self.env.neg_add_cancel.clone(), ea));
        }
        if b > a {
            // b = a + d, d = b - a >= 1
            let d = b - a;
            let ed = self.env.pos_const_expr(d);
            // eb = pos(a) + pos(d) (symm of proof_add_pos(a, d))
            let h_split = self
                .env
                .symm(&self.env.mk_add(&ea, &ed), &eb, self.proof_add_pos(a, d)?);
            // (-ea) + eb = (-ea) + (ea + ed)
            let h1 = self
                .env
                .congr_add_right(&neg_ea, &eb, &self.env.mk_add(&ea, &ed), h_split);
            // (-ea) + (ea + ed) = ((-ea) + ea) + ed  (symm add_assoc)
            let h2 = self.env.symm(
                &self.env.mk_add(&self.env.mk_add(&neg_ea, &ea), &ed),
                &self.env.mk_add(&neg_ea, &self.env.mk_add(&ea, &ed)),
                RingAxiomEnv::app3(&self.env.add_assoc, &neg_ea, &ea, &ed),
            );
            // ((-ea) + ea) + ed = 0 + ed
            let h3 = self.env.congr_add_left(
                &self.env.mk_add(&neg_ea, &ea),
                &self.env.zero,
                &ed,
                Expr::app(self.env.neg_add_cancel.clone(), ea.clone()),
            );
            // 0 + ed = ed
            let h4 = Expr::app(self.env.zero_add.clone(), ed.clone());
            let t0 = self.env.mk_add(&neg_ea, &eb);
            let t1 = self.env.mk_add(&neg_ea, &self.env.mk_add(&ea, &ed));
            let t2 = self.env.mk_add(&self.env.mk_add(&neg_ea, &ea), &ed);
            let t3 = self.env.mk_add(&self.env.zero, &ed);
            let h12 = self.env.trans(&t0, &t1, &t2, h1, h2);
            let h123 = self.env.trans(&t0, &t2, &t3, h12, h3);
            Some(self.env.trans(&t0, &t3, &ed, h123, h4))
        } else {
            // a > b: a = d + b, d = a - b >= 1 -> (-pos(a)) + pos(b) = -(pos(d))
            let d = a - b;
            let ed = self.env.pos_const_expr(d);
            let neg_ed = self.env.mk_neg(&ed);
            let neg_eb = self.env.mk_neg(&eb);
            // ea = ed + eb
            let h_split = self
                .env
                .symm(&self.env.mk_add(&ed, &eb), &ea, self.proof_add_pos(d, b)?);
            // -ea = -(ed + eb) = (-ed) + (-eb)
            let h_neg1 = self.env.congr_neg(&ea, &self.env.mk_add(&ed, &eb), h_split);
            let h_neg2 = RingAxiomEnv::app2(&self.env.neg_add, &ed, &eb);
            let h_neg = self.env.trans(
                &neg_ea,
                &self.env.mk_neg(&self.env.mk_add(&ed, &eb)),
                &self.env.mk_add(&neg_ed, &neg_eb),
                h_neg1,
                h_neg2,
            );
            // (-ea) + eb = ((-ed) + (-eb)) + eb = (-ed) + ((-eb) + eb) = (-ed) + 0 = -ed
            let t0 = self.env.mk_add(&neg_ea, &eb);
            let t1 = self.env.mk_add(&self.env.mk_add(&neg_ed, &neg_eb), &eb);
            let t2 = self.env.mk_add(&neg_ed, &self.env.mk_add(&neg_eb, &eb));
            let t3 = self.env.mk_add(&neg_ed, &self.env.zero);
            let h1 =
                self.env
                    .congr_add_left(&neg_ea, &self.env.mk_add(&neg_ed, &neg_eb), &eb, h_neg);
            let h2 = RingAxiomEnv::app3(&self.env.add_assoc, &neg_ed, &neg_eb, &eb);
            let h3 = self.env.congr_add_right(
                &neg_ed,
                &self.env.mk_add(&neg_eb, &eb),
                &self.env.zero,
                Expr::app(self.env.neg_add_cancel.clone(), eb.clone()),
            );
            let h4 = Expr::app(self.env.add_zero.clone(), neg_ed.clone());
            let h12 = self.env.trans(&t0, &t1, &t2, h1, h2);
            let h123 = self.env.trans(&t0, &t2, &t3, h12, h3);
            Some(self.env.trans(&t0, &t3, &neg_ed, h123, h4))
        }
    }

    /// Proof of `const(a) + const(b) = const(a + b)`.
    fn proof_add_const(&mut self, a: i64, b: i64) -> Option<Expr> {
        self.tick()?;
        let ea = self.env.const_expr(a);
        let eb = self.env.const_expr(b);
        if a == 0 {
            return Some(Expr::app(self.env.zero_add.clone(), eb));
        }
        if b == 0 {
            return Some(Expr::app(self.env.add_zero.clone(), ea));
        }
        match (a > 0, b > 0) {
            (true, true) => self.proof_add_pos(a as u64, b as u64),
            (false, true) => self.proof_neg_pos_add_pos(a.unsigned_abs(), b as u64),
            (true, false) => {
                // ea + eb = eb + ea = const(b + a)
                let h1 = RingAxiomEnv::app2(&self.env.add_comm, &ea, &eb);
                let h2 = self.proof_neg_pos_add_pos(b.unsigned_abs(), a as u64)?;
                Some(self.env.trans(
                    &self.env.mk_add(&ea, &eb),
                    &self.env.mk_add(&eb, &ea),
                    &self.env.const_expr(a + b),
                    h1,
                    h2,
                ))
            }
            (false, false) => {
                // (-pa) + (-pb) = -(pa + pb) = -pos(|a|+|b|)
                let pa = self.env.pos_const_expr(a.unsigned_abs());
                let pb = self.env.pos_const_expr(b.unsigned_abs());
                let h1 = self.env.symm(
                    &self.env.mk_neg(&self.env.mk_add(&pa, &pb)),
                    &self.env.mk_add(&ea, &eb),
                    RingAxiomEnv::app2(&self.env.neg_add, &pa, &pb),
                );
                let h_sum = self.proof_add_pos(a.unsigned_abs(), b.unsigned_abs())?;
                let h2 = self.env.congr_neg(
                    &self.env.mk_add(&pa, &pb),
                    &self.env.pos_const_expr(a.unsigned_abs() + b.unsigned_abs()),
                    h_sum,
                );
                Some(self.env.trans(
                    &self.env.mk_add(&ea, &eb),
                    &self.env.mk_neg(&self.env.mk_add(&pa, &pb)),
                    &self.env.const_expr(a + b),
                    h1,
                    h2,
                ))
            }
        }
    }

    /// Proof of `-const(a) = const(-a)`.
    fn proof_neg_const(&mut self, a: i64) -> Option<Expr> {
        self.tick()?;
        if a == 0 {
            Some(self.env.neg_zero.clone())
        } else if a > 0 {
            Some(self.env.refl(&self.env.const_expr(-a)))
        } else {
            Some(Expr::app(
                self.env.neg_neg.clone(),
                self.env.pos_const_expr(a.unsigned_abs()),
            ))
        }
    }

    /// Proof of `pos(a) * pos(b) = pos(a * b)`.
    fn proof_mul_pos(&mut self, a: u64, b: u64) -> Option<Expr> {
        self.tick()?;
        let ea = self.env.pos_const_expr(a);
        let eb = self.env.pos_const_expr(b);
        if a == 1 {
            return Some(Expr::app(self.env.one_mul.clone(), eb));
        }
        // (1 + pos(a-1)) * eb = (1 * eb) + (pos(a-1) * eb) = eb + pos((a-1)*b) = pos(a*b)
        let ea1 = self.env.pos_const_expr(a - 1);
        let t0 = self.env.mk_mul(&ea, &eb);
        let t1 = self.env.mk_add(
            &self.env.mk_mul(&self.env.one, &eb),
            &self.env.mk_mul(&ea1, &eb),
        );
        let sub_prod = self.env.pos_const_expr((a - 1) * b);
        let t2 = self.env.mk_add(&eb, &sub_prod);
        let t3 = self.env.pos_const_expr(a * b);

        let h1 = RingAxiomEnv::app3(&self.env.right_distrib, &self.env.one, &ea1, &eb);
        let h_left = Expr::app(self.env.one_mul.clone(), eb.clone());
        let h_right = self.proof_mul_pos(a - 1, b)?;
        let h2 = self.env.congr_add(
            &self.env.mk_mul(&self.env.one, &eb),
            &eb,
            &self.env.mk_mul(&ea1, &eb),
            &sub_prod,
            h_left,
            h_right,
        );
        let h3 = self.proof_add_pos(b, (a - 1) * b)?;
        let h12 = self.env.trans(&t0, &t1, &t2, h1, h2);
        Some(self.env.trans(&t0, &t2, &t3, h12, h3))
    }

    /// Proof of `const(a) * const(b) = const(a * b)`.
    fn proof_mul_const(&mut self, a: i64, b: i64) -> Option<Expr> {
        self.tick()?;
        let ea = self.env.const_expr(a);
        let eb = self.env.const_expr(b);
        if a == 0 {
            return Some(Expr::app(self.env.zero_mul.clone(), eb));
        }
        if b == 0 {
            return Some(Expr::app(self.env.mul_zero.clone(), ea));
        }
        match (a > 0, b > 0) {
            (true, true) => self.proof_mul_pos(a as u64, b as u64),
            (false, true) => {
                // (-pa) * pb = -(pa * pb) = -pos(|a|*b)
                let pa = self.env.pos_const_expr(a.unsigned_abs());
                let h1 = RingAxiomEnv::app2(&self.env.neg_mul, &pa, &eb);
                let h_mul = self.proof_mul_pos(a.unsigned_abs(), b as u64)?;
                let h2 = self.env.congr_neg(
                    &self.env.mk_mul(&pa, &eb),
                    &self.env.pos_const_expr(a.unsigned_abs() * (b as u64)),
                    h_mul,
                );
                Some(self.env.trans(
                    &self.env.mk_mul(&ea, &eb),
                    &self.env.mk_neg(&self.env.mk_mul(&pa, &eb)),
                    &self.env.const_expr(a * b),
                    h1,
                    h2,
                ))
            }
            (true, false) => {
                let pb = self.env.pos_const_expr(b.unsigned_abs());
                let h1 = RingAxiomEnv::app2(&self.env.mul_neg, &ea, &pb);
                let h_mul = self.proof_mul_pos(a as u64, b.unsigned_abs())?;
                let h2 = self.env.congr_neg(
                    &self.env.mk_mul(&ea, &pb),
                    &self.env.pos_const_expr((a as u64) * b.unsigned_abs()),
                    h_mul,
                );
                Some(self.env.trans(
                    &self.env.mk_mul(&ea, &eb),
                    &self.env.mk_neg(&self.env.mk_mul(&ea, &pb)),
                    &self.env.const_expr(a * b),
                    h1,
                    h2,
                ))
            }
            (false, false) => {
                // (-pa) * (-pb) = -(pa * (-pb)) = -(-(pa * pb)) = pa * pb = pos(|a|*|b|)
                let pa = self.env.pos_const_expr(a.unsigned_abs());
                let pb = self.env.pos_const_expr(b.unsigned_abs());
                let t0 = self.env.mk_mul(&ea, &eb);
                let t1 = self.env.mk_neg(&self.env.mk_mul(&pa, &eb));
                let t2 = self
                    .env
                    .mk_neg(&self.env.mk_neg(&self.env.mk_mul(&pa, &pb)));
                let t3 = self.env.mk_mul(&pa, &pb);
                let t4 = self.env.const_expr(a * b);
                let h1 = RingAxiomEnv::app2(&self.env.neg_mul, &pa, &eb);
                let h2 = self.env.congr_neg(
                    &self.env.mk_mul(&pa, &eb),
                    &self.env.mk_neg(&self.env.mk_mul(&pa, &pb)),
                    RingAxiomEnv::app2(&self.env.mul_neg, &pa, &pb),
                );
                let h3 = Expr::app(self.env.neg_neg.clone(), t3.clone());
                let h4 = self.proof_mul_pos(a.unsigned_abs(), b.unsigned_abs())?;
                let h12 = self.env.trans(&t0, &t1, &t2, h1, h2);
                let h123 = self.env.trans(&t0, &t2, &t3, h12, h3);
                Some(self.env.trans(&t0, &t3, &t4, h123, h4))
            }
        }
    }

    /// Merge two sorted monomials: returns `(merged, proof: m1 * m2 = merged)`.
    fn proof_mul_monomial(
        &mut self,
        m1: &FlatMonomial,
        m2: &FlatMonomial,
    ) -> Option<(FlatMonomial, Expr)> {
        self.tick()?;
        let e1 = m1.to_expr(self.env, self.vars);
        let e2 = m2.to_expr(self.env, self.vars);
        if m1.0.is_empty() {
            return Some((m2.clone(), Expr::app(self.env.one_mul.clone(), e2)));
        }
        if m2.0.is_empty() {
            return Some((m1.clone(), Expr::app(self.env.mul_one.clone(), e1)));
        }
        let v1 = m1.0[0];
        let v2 = m2.0[0];
        if v1 <= v2 {
            // (x1 * r1) * e2 = x1 * (r1 * e2) = x1 * merged
            let x1 = &self.vars[v1 as usize];
            let r1 = FlatMonomial(m1.0[1..].to_vec());
            let er1 = r1.to_expr(self.env, self.vars);
            let (mut merged, ih) = self.proof_mul_monomial(&r1, m2)?;
            let em = merged.to_expr(self.env, self.vars);
            let h1 = RingAxiomEnv::app3(&self.env.mul_assoc, x1, &er1, &e2);
            let h2 = self
                .env
                .congr_mul_right(x1, &self.env.mk_mul(&er1, &e2), &em, ih);
            let mut out_vars = Vec::with_capacity(1 + merged.0.len());
            out_vars.push(v1);
            out_vars.append(&mut merged.0);
            let out = FlatMonomial(out_vars);
            let proof = self.env.trans(
                &self.env.mk_mul(&e1, &e2),
                &self.env.mk_mul(x1, &self.env.mk_mul(&er1, &e2)),
                &out.to_expr(self.env, self.vars),
                h1,
                h2,
            );
            Some((out, proof))
        } else {
            // e1 * e2 = e2 * e1 = ...
            let (out, h_rev) = self.proof_mul_monomial(m2, m1)?;
            let h_comm = RingAxiomEnv::app2(&self.env.mul_comm, &e1, &e2);
            let proof = self.env.trans(
                &self.env.mk_mul(&e1, &e2),
                &self.env.mk_mul(&e2, &e1),
                &out.to_expr(self.env, self.vars),
                h_comm,
                h_rev,
            );
            Some((out, proof))
        }
    }

    /// Add two canonical `NormForm`s: returns `(sum, proof: nf1 + nf2 = sum)`.
    fn proof_add_nf(&mut self, a: &NormForm, b: &NormForm) -> Option<(NormForm, Expr)> {
        self.tick()?;
        let ea = a.to_expr(self.env, self.vars);
        let eb = b.to_expr(self.env, self.vars);
        if a.0.is_empty() {
            return Some((b.clone(), Expr::app(self.env.zero_add.clone(), eb)));
        }
        if b.0.is_empty() {
            return Some((a.clone(), Expr::app(self.env.add_zero.clone(), ea)));
        }
        let (m1, c1) = &a.0[0];
        let (m2, c2) = &b.0[0];
        let r1 = NormForm(a.0[1..].to_vec());
        let r2 = NormForm(b.0[1..].to_vec());
        let er1 = r1.to_expr(self.env, self.vars);
        let er2 = r2.to_expr(self.env, self.vars);
        let term1 = self
            .env
            .mk_mul(&self.env.const_expr(*c1), &m1.to_expr(self.env, self.vars));
        let term2 = self
            .env
            .mk_mul(&self.env.const_expr(*c2), &m2.to_expr(self.env, self.vars));

        match m1.cmp(m2) {
            std::cmp::Ordering::Less => {
                // (term1 + er1) + eb = term1 + (er1 + eb) = term1 + rest
                let (mut rest, ih) = self.proof_add_nf(&r1, b)?;
                let erest = rest.to_expr(self.env, self.vars);
                let h1 = RingAxiomEnv::app3(&self.env.add_assoc, &term1, &er1, &eb);
                let h2 = self
                    .env
                    .congr_add_right(&term1, &self.env.mk_add(&er1, &eb), &erest, ih);
                let mut out_vec = Vec::with_capacity(1 + rest.0.len());
                out_vec.push((m1.clone(), *c1));
                out_vec.append(&mut rest.0);
                let out = NormForm(out_vec);
                let proof = self.env.trans(
                    &self.env.mk_add(&ea, &eb),
                    &self.env.mk_add(&term1, &self.env.mk_add(&er1, &eb)),
                    &out.to_expr(self.env, self.vars),
                    h1,
                    h2,
                );
                Some((out, proof))
            }
            std::cmp::Ordering::Greater => {
                let (out, h_rev) = self.proof_add_nf(b, a)?;
                let h_comm = RingAxiomEnv::app2(&self.env.add_comm, &ea, &eb);
                let proof = self.env.trans(
                    &self.env.mk_add(&ea, &eb),
                    &self.env.mk_add(&eb, &ea),
                    &out.to_expr(self.env, self.vars),
                    h_comm,
                    h_rev,
                );
                Some((out, proof))
            }
            std::cmp::Ordering::Equal => {
                // (term1 + er1) + (term2 + er2)
                //  = term1 + (er1 + (term2 + er2))            [add_assoc]
                //  = term1 + ((term2 + er2) + er1)            [congr_add_right add_comm]
                //  = term1 + (term2 + (er2 + er1))            [congr_add_right add_assoc]
                //  = (term1 + term2) + (er2 + er1)            [symm add_assoc]
                //  = ((c1 + c2) * m1) + rest                  [symm right_distrib, add_const, IH]
                let em = m1.to_expr(self.env, self.vars);
                let ec1 = self.env.const_expr(*c1);
                let ec2 = self.env.const_expr(*c2);
                let s0 = self.env.mk_add(&ea, &eb);
                let s1 = self.env.mk_add(&term1, &self.env.mk_add(&er1, &eb));
                let s2 = self.env.mk_add(&term1, &self.env.mk_add(&eb, &er1));
                let s3 = self.env.mk_add(
                    &term1,
                    &self.env.mk_add(&term2, &self.env.mk_add(&er2, &er1)),
                );
                let s4 = self.env.mk_add(
                    &self.env.mk_add(&term1, &term2),
                    &self.env.mk_add(&er2, &er1),
                );

                let h01 = RingAxiomEnv::app3(&self.env.add_assoc, &term1, &er1, &eb);
                let h12 = self.env.congr_add_right(
                    &term1,
                    &self.env.mk_add(&er1, &eb),
                    &self.env.mk_add(&eb, &er1),
                    RingAxiomEnv::app2(&self.env.add_comm, &er1, &eb),
                );
                let h23 = self.env.congr_add_right(
                    &term1,
                    &self.env.mk_add(&eb, &er1),
                    &self.env.mk_add(&term2, &self.env.mk_add(&er2, &er1)),
                    RingAxiomEnv::app3(&self.env.add_assoc, &term2, &er2, &er1),
                );
                let h34 = self.env.symm(
                    &s4,
                    &s3,
                    RingAxiomEnv::app3(
                        &self.env.add_assoc,
                        &term1,
                        &term2,
                        &self.env.mk_add(&er2, &er1),
                    ),
                );
                let h02 = self.env.trans(&s0, &s1, &s2, h01, h12);
                let h03 = self.env.trans(&s0, &s2, &s3, h02, h23);
                let h04 = self.env.trans(&s0, &s3, &s4, h03, h34);

                // Factor term1 + term2 = (c1 + c2) * m1 = const(c1+c2) * m1
                let h_fact = self.env.symm(
                    &self.env.mk_mul(&self.env.mk_add(&ec1, &ec2), &em),
                    &self.env.mk_add(&term1, &term2),
                    RingAxiomEnv::app3(&self.env.right_distrib, &ec1, &ec2, &em),
                );
                let c_sum = c1.checked_add(*c2)?;
                let ec_sum = self.env.const_expr(c_sum);
                let h_c = self.proof_add_const(*c1, *c2)?;
                let h_coeff =
                    self.env
                        .congr_mul_left(&self.env.mk_add(&ec1, &ec2), &ec_sum, &em, h_c);
                let h_term = self.env.trans(
                    &self.env.mk_add(&term1, &term2),
                    &self.env.mk_mul(&self.env.mk_add(&ec1, &ec2), &em),
                    &self.env.mk_mul(&ec_sum, &em),
                    h_fact,
                    h_coeff,
                );

                let (mut rest, h_rest) = self.proof_add_nf(&r2, &r1)?;
                let erest = rest.to_expr(self.env, self.vars);
                let s5 = self.env.mk_add(&self.env.mk_mul(&ec_sum, &em), &erest);
                let h45 = self.env.congr_add(
                    &self.env.mk_add(&term1, &term2),
                    &self.env.mk_mul(&ec_sum, &em),
                    &self.env.mk_add(&er2, &er1),
                    &erest,
                    h_term,
                    h_rest,
                );
                let h05 = self.env.trans(&s0, &s4, &s5, h04, h45);

                if c_sum == 0 {
                    // (0 * m1) + erest = 0 + erest = erest
                    let h_zm = self.env.congr_add_left(
                        &self.env.mk_mul(&self.env.zero, &em),
                        &self.env.zero,
                        &erest,
                        Expr::app(self.env.zero_mul.clone(), em),
                    );
                    let h_za = Expr::app(self.env.zero_add.clone(), erest.clone());
                    let s6 = self.env.mk_add(&self.env.zero, &erest);
                    let h56 = self.env.trans(&s5, &s6, &erest, h_zm, h_za);
                    Some((rest, self.env.trans(&s0, &s5, &erest, h05, h56)))
                } else {
                    let mut out_vec = Vec::with_capacity(1 + rest.0.len());
                    out_vec.push((m1.clone(), c_sum));
                    out_vec.append(&mut rest.0);
                    Some((NormForm(out_vec), h05))
                }
            }
        }
    }

    /// Negate a canonical `NormForm`: returns `(neg_nf, proof: -nf = neg_nf)`.
    fn proof_neg_nf(&mut self, a: &NormForm) -> Option<(NormForm, Expr)> {
        self.tick()?;
        if a.0.is_empty() {
            return Some((NormForm(Vec::new()), self.env.neg_zero.clone()));
        }
        let (m, c) = &a.0[0];
        let rest = NormForm(a.0[1..].to_vec());
        let em = m.to_expr(self.env, self.vars);
        let ec = self.env.const_expr(*c);
        let term = self.env.mk_mul(&ec, &em);
        let erest = rest.to_expr(self.env, self.vars);
        let ea = a.to_expr(self.env, self.vars);

        // -(term + erest) = (-term) + (-erest)
        let h1 = RingAxiomEnv::app2(&self.env.neg_add, &term, &erest);
        // -term = -(ec * em) = (-ec) * em = const(-c) * em
        let neg_c = c.checked_neg()?;
        let enc = self.env.const_expr(neg_c);
        let h_nm = self.env.symm(
            &self.env.mk_mul(&self.env.mk_neg(&ec), &em),
            &self.env.mk_neg(&term),
            RingAxiomEnv::app2(&self.env.neg_mul, &ec, &em),
        );
        let h_nc =
            self.env
                .congr_mul_left(&self.env.mk_neg(&ec), &enc, &em, self.proof_neg_const(*c)?);
        let h_term = self.env.trans(
            &self.env.mk_neg(&term),
            &self.env.mk_mul(&self.env.mk_neg(&ec), &em),
            &self.env.mk_mul(&enc, &em),
            h_nm,
            h_nc,
        );

        let (mut neg_rest, h_rest) = self.proof_neg_nf(&rest)?;
        let enrest = neg_rest.to_expr(self.env, self.vars);
        let h2 = self.env.congr_add(
            &self.env.mk_neg(&term),
            &self.env.mk_mul(&enc, &em),
            &self.env.mk_neg(&erest),
            &enrest,
            h_term,
            h_rest,
        );
        let mut out_vec = Vec::with_capacity(1 + neg_rest.0.len());
        out_vec.push((m.clone(), neg_c));
        out_vec.append(&mut neg_rest.0);
        let out = NormForm(out_vec);
        let proof = self.env.trans(
            &self.env.mk_neg(&ea),
            &self
                .env
                .mk_add(&self.env.mk_neg(&term), &self.env.mk_neg(&erest)),
            &out.to_expr(self.env, self.vars),
            h1,
            h2,
        );
        Some((out, proof))
    }

    /// Multiply one scaled monomial `(c1 * m1)` by a canonical `NormForm` `b`.
    fn proof_mul_term_nf(
        &mut self,
        c1: i64,
        m1: &FlatMonomial,
        b: &NormForm,
    ) -> Option<(NormForm, Expr)> {
        self.tick()?;
        let ec1 = self.env.const_expr(c1);
        let em1 = m1.to_expr(self.env, self.vars);
        let t1 = self.env.mk_mul(&ec1, &em1);
        let eb = b.to_expr(self.env, self.vars);
        if b.0.is_empty() {
            return Some((
                NormForm(Vec::new()),
                Expr::app(self.env.mul_zero.clone(), t1),
            ));
        }
        let (m2, c2) = &b.0[0];
        let r2 = NormForm(b.0[1..].to_vec());
        let ec2 = self.env.const_expr(*c2);
        let em2 = m2.to_expr(self.env, self.vars);
        let t2 = self.env.mk_mul(&ec2, &em2);
        let er2 = r2.to_expr(self.env, self.vars);

        // t1 * (t2 + er2) = (t1 * t2) + (t1 * er2)
        let h_dist = RingAxiomEnv::app3(&self.env.left_distrib, &t1, &t2, &er2);

        // Multiply single terms: (ec1 * em1) * (ec2 * em2) = (const(c1*c2) * m12) + 0
        // Step A: (ec1 * em1) * (ec2 * em2)
        //   = ec1 * (em1 * (ec2 * em2))                      [mul_assoc]
        //   = ec1 * ((em1 * ec2) * em2)                      [congr_mul_right (symm mul_assoc)]
        //   = ec1 * ((ec2 * em1) * em2)                      [congr_mul_right (congr_mul_left mul_comm)]
        //   = ec1 * (ec2 * (em1 * em2))                      [congr_mul_right mul_assoc]
        //   = (ec1 * ec2) * (em1 * em2)                      [symm mul_assoc]
        //   = const(c1*c2) * m12                             [congr_mul proof_mul_const proof_mul_monomial]
        let p0 = self.env.mk_mul(&t1, &t2);
        let p1 = self.env.mk_mul(&ec1, &self.env.mk_mul(&em1, &t2));
        let p2 = self
            .env
            .mk_mul(&ec1, &self.env.mk_mul(&self.env.mk_mul(&em1, &ec2), &em2));
        let p3 = self
            .env
            .mk_mul(&ec1, &self.env.mk_mul(&self.env.mk_mul(&ec2, &em1), &em2));
        let p4 = self
            .env
            .mk_mul(&ec1, &self.env.mk_mul(&ec2, &self.env.mk_mul(&em1, &em2)));
        let p5 = self
            .env
            .mk_mul(&self.env.mk_mul(&ec1, &ec2), &self.env.mk_mul(&em1, &em2));

        let c12 = c1.checked_mul(*c2)?;
        let ec12 = self.env.const_expr(c12);
        let (m12, h_m12) = self.proof_mul_monomial(m1, m2)?;
        let em12 = m12.to_expr(self.env, self.vars);
        let p6 = self.env.mk_mul(&ec12, &em12);

        let ha = RingAxiomEnv::app3(&self.env.mul_assoc, &ec1, &em1, &t2);
        let hb = self.env.congr_mul_right(
            &ec1,
            &self.env.mk_mul(&em1, &t2),
            &self.env.mk_mul(&self.env.mk_mul(&em1, &ec2), &em2),
            self.env.symm(
                &self.env.mk_mul(&self.env.mk_mul(&em1, &ec2), &em2),
                &self.env.mk_mul(&em1, &t2),
                RingAxiomEnv::app3(&self.env.mul_assoc, &em1, &ec2, &em2),
            ),
        );
        let hc = self.env.congr_mul_right(
            &ec1,
            &self.env.mk_mul(&self.env.mk_mul(&em1, &ec2), &em2),
            &self.env.mk_mul(&self.env.mk_mul(&ec2, &em1), &em2),
            self.env.congr_mul_left(
                &self.env.mk_mul(&em1, &ec2),
                &self.env.mk_mul(&ec2, &em1),
                &em2,
                RingAxiomEnv::app2(&self.env.mul_comm, &em1, &ec2),
            ),
        );
        let hd = self.env.congr_mul_right(
            &ec1,
            &self.env.mk_mul(&self.env.mk_mul(&ec2, &em1), &em2),
            &self.env.mk_mul(&ec2, &self.env.mk_mul(&em1, &em2)),
            RingAxiomEnv::app3(&self.env.mul_assoc, &ec2, &em1, &em2),
        );
        let he = self.env.symm(
            &p5,
            &p4,
            RingAxiomEnv::app3(
                &self.env.mul_assoc,
                &ec1,
                &ec2,
                &self.env.mk_mul(&em1, &em2),
            ),
        );
        let hf = self.env.congr_mul(
            &self.env.mk_mul(&ec1, &ec2),
            &ec12,
            &self.env.mk_mul(&em1, &em2),
            &em12,
            self.proof_mul_const(c1, *c2)?,
            h_m12,
        );
        let h_p06 = self.env.trans(&p0, &p1, &p2, ha, hb);
        let h_p06 = self.env.trans(&p0, &p2, &p3, h_p06, hc);
        let h_p06 = self.env.trans(&p0, &p3, &p4, h_p06, hd);
        let h_p06 = self.env.trans(&p0, &p4, &p5, h_p06, he);
        let h_p06 = self.env.trans(&p0, &p5, &p6, h_p06, hf);
        // Lift single term p6 to singleton NormForm `p6 + 0` via `symm add_zero`.
        let head_nf = NormForm(vec![(m12, c12)]);
        let e_head = head_nf.to_expr(self.env, self.vars);
        let h_head = self.env.trans(
            &p0,
            &p6,
            &e_head,
            h_p06,
            self.env.symm(
                &e_head,
                &p6,
                Expr::app(self.env.add_zero.clone(), p6.clone()),
            ),
        );

        let (tail_nf, h_tail) = self.proof_mul_term_nf(c1, m1, &r2)?;
        let e_tail = tail_nf.to_expr(self.env, self.vars);
        let h_comb = self.env.congr_add(
            &p0,
            &e_head,
            &self.env.mk_mul(&t1, &er2),
            &e_tail,
            h_head,
            h_tail,
        );
        let (sum_nf, h_sum) = self.proof_add_nf(&head_nf, &tail_nf)?;
        let mid1 = self.env.mk_add(&p0, &self.env.mk_mul(&t1, &er2));
        let mid2 = self.env.mk_add(&e_head, &e_tail);
        let h12 = self
            .env
            .trans(&self.env.mk_mul(&t1, &eb), &mid1, &mid2, h_dist, h_comb);
        Some((
            sum_nf.clone(),
            self.env.trans(
                &self.env.mk_mul(&t1, &eb),
                &mid2,
                &sum_nf.to_expr(self.env, self.vars),
                h12,
                h_sum,
            ),
        ))
    }

    /// Multiply two canonical `NormForm`s.
    fn proof_mul_nf(&mut self, a: &NormForm, b: &NormForm) -> Option<(NormForm, Expr)> {
        self.tick()?;
        let ea = a.to_expr(self.env, self.vars);
        let eb = b.to_expr(self.env, self.vars);
        if a.0.is_empty() {
            return Some((
                NormForm(Vec::new()),
                Expr::app(self.env.zero_mul.clone(), eb),
            ));
        }
        let (m1, c1) = &a.0[0];
        let r1 = NormForm(a.0[1..].to_vec());
        let t1 = self
            .env
            .mk_mul(&self.env.const_expr(*c1), &m1.to_expr(self.env, self.vars));
        let er1 = r1.to_expr(self.env, self.vars);

        let h_dist = RingAxiomEnv::app3(&self.env.right_distrib, &t1, &er1, &eb);
        let (head_nf, h_head) = self.proof_mul_term_nf(*c1, m1, b)?;
        let (tail_nf, h_tail) = self.proof_mul_nf(&r1, b)?;
        let e_head = head_nf.to_expr(self.env, self.vars);
        let e_tail = tail_nf.to_expr(self.env, self.vars);
        let h_comb = self.env.congr_add(
            &self.env.mk_mul(&t1, &eb),
            &e_head,
            &self.env.mk_mul(&er1, &eb),
            &e_tail,
            h_head,
            h_tail,
        );
        let (sum_nf, h_sum) = self.proof_add_nf(&head_nf, &tail_nf)?;
        let mid1 = self
            .env
            .mk_add(&self.env.mk_mul(&t1, &eb), &self.env.mk_mul(&er1, &eb));
        let mid2 = self.env.mk_add(&e_head, &e_tail);
        let h12 = self
            .env
            .trans(&self.env.mk_mul(&ea, &eb), &mid1, &mid2, h_dist, h_comb);
        Some((
            sum_nf.clone(),
            self.env.trans(
                &self.env.mk_mul(&ea, &eb),
                &mid2,
                &sum_nf.to_expr(self.env, self.vars),
                h12,
                h_sum,
            ),
        ))
    }

    /// Compile an arbitrary [`PolyExpr`] into `(nf, proof: env.poly_to_expr(e) = nf.to_expr())`.
    fn compile(&mut self, poly: &PolyExpr) -> Option<(NormForm, Expr)> {
        self.tick()?;
        match poly {
            PolyExpr::Const(c) => {
                let n = bigint_to_i64_small(c)?;
                let ec = self.env.const_expr(n);
                if n == 0 {
                    Some((NormForm(Vec::new()), self.env.refl(&ec)))
                } else {
                    // ec = (ec * 1) + 0
                    let term = self.env.mk_mul(&ec, &self.env.one);
                    let nf = NormForm(vec![(FlatMonomial(Vec::new()), n)]);
                    let enf = nf.to_expr(self.env, self.vars);
                    let h1 =
                        self.env
                            .symm(&term, &ec, Expr::app(self.env.mul_one.clone(), ec.clone()));
                    let h2 = self.env.symm(
                        &enf,
                        &term,
                        Expr::app(self.env.add_zero.clone(), term.clone()),
                    );
                    Some((nf, self.env.trans(&ec, &term, &enf, h1, h2)))
                }
            }
            PolyExpr::Var(v) => {
                let xv = self.vars.get(*v as usize)?;
                // xv = (1 * (xv * 1)) + 0
                let m = FlatMonomial(vec![*v]);
                let em = m.to_expr(self.env, self.vars);
                let term = self.env.mk_mul(&self.env.one, &em);
                let nf = NormForm(vec![(m, 1)]);
                let enf = nf.to_expr(self.env, self.vars);
                let h1 = self
                    .env
                    .symm(&em, xv, Expr::app(self.env.mul_one.clone(), xv.clone()));
                let h2 = self
                    .env
                    .symm(&term, &em, Expr::app(self.env.one_mul.clone(), em.clone()));
                let h3 = self.env.symm(
                    &enf,
                    &term,
                    Expr::app(self.env.add_zero.clone(), term.clone()),
                );
                let h12 = self.env.trans(xv, &em, &term, h1, h2);
                Some((nf, self.env.trans(xv, &term, &enf, h12, h3)))
            }
            PolyExpr::Neg(a) => {
                let ea_orig = self.env.poly_to_expr(a, self.vars)?;
                let (nfa, ha) = self.compile(a)?;
                let enfa = nfa.to_expr(self.env, self.vars);
                let h1 = self.env.congr_neg(&ea_orig, &enfa, ha);
                let (nf_neg, h2) = self.proof_neg_nf(&nfa)?;
                Some((
                    nf_neg.clone(),
                    self.env.trans(
                        &self.env.mk_neg(&ea_orig),
                        &self.env.mk_neg(&enfa),
                        &nf_neg.to_expr(self.env, self.vars),
                        h1,
                        h2,
                    ),
                ))
            }
            PolyExpr::Add(a, b) => {
                let ea_orig = self.env.poly_to_expr(a, self.vars)?;
                let eb_orig = self.env.poly_to_expr(b, self.vars)?;
                let (nfa, ha) = self.compile(a)?;
                let (nfb, hb) = self.compile(b)?;
                let enfa = nfa.to_expr(self.env, self.vars);
                let enfb = nfb.to_expr(self.env, self.vars);
                let h1 = self.env.congr_add(&ea_orig, &enfa, &eb_orig, &enfb, ha, hb);
                let (nf_sum, h2) = self.proof_add_nf(&nfa, &nfb)?;
                Some((
                    nf_sum.clone(),
                    self.env.trans(
                        &self.env.mk_add(&ea_orig, &eb_orig),
                        &self.env.mk_add(&enfa, &enfb),
                        &nf_sum.to_expr(self.env, self.vars),
                        h1,
                        h2,
                    ),
                ))
            }
            PolyExpr::Sub(a, b) => {
                let ea_orig = self.env.poly_to_expr(a, self.vars)?;
                let eb_orig = self.env.poly_to_expr(b, self.vars)?;
                // a - b = a + (-b)
                let h_sub = RingAxiomEnv::app2(&self.env.sub_eq_add_neg, &ea_orig, &eb_orig);
                let (nfa, ha) = self.compile(a)?;
                let (nfb, hb) = self.compile(b)?;
                let enfa = nfa.to_expr(self.env, self.vars);
                let enfb = nfb.to_expr(self.env, self.vars);
                let h_neg_b1 = self.env.congr_neg(&eb_orig, &enfb, hb);
                let (nf_neg_b, h_neg_b2) = self.proof_neg_nf(&nfb)?;
                let enf_neg_b = nf_neg_b.to_expr(self.env, self.vars);
                let h_neg_b = self.env.trans(
                    &self.env.mk_neg(&eb_orig),
                    &self.env.mk_neg(&enfb),
                    &enf_neg_b,
                    h_neg_b1,
                    h_neg_b2,
                );
                let h_add1 = self.env.congr_add(
                    &ea_orig,
                    &enfa,
                    &self.env.mk_neg(&eb_orig),
                    &enf_neg_b,
                    ha,
                    h_neg_b,
                );
                let (nf_sum, h_add2) = self.proof_add_nf(&nfa, &nf_neg_b)?;
                let mid1 = self.env.mk_add(&ea_orig, &self.env.mk_neg(&eb_orig));
                let mid2 = self.env.mk_add(&enfa, &enf_neg_b);
                let h02 = self.env.trans(
                    &self.env.mk_sub(&ea_orig, &eb_orig),
                    &mid1,
                    &mid2,
                    h_sub,
                    h_add1,
                );
                Some((
                    nf_sum.clone(),
                    self.env.trans(
                        &self.env.mk_sub(&ea_orig, &eb_orig),
                        &mid2,
                        &nf_sum.to_expr(self.env, self.vars),
                        h02,
                        h_add2,
                    ),
                ))
            }
            PolyExpr::Mul(a, b) => {
                let ea_orig = self.env.poly_to_expr(a, self.vars)?;
                let eb_orig = self.env.poly_to_expr(b, self.vars)?;
                let (nfa, ha) = self.compile(a)?;
                let (nfb, hb) = self.compile(b)?;
                let enfa = nfa.to_expr(self.env, self.vars);
                let enfb = nfb.to_expr(self.env, self.vars);
                let h1 = self.env.congr_mul(&ea_orig, &enfa, &eb_orig, &enfb, ha, hb);
                let (nf_prod, h2) = self.proof_mul_nf(&nfa, &nfb)?;
                Some((
                    nf_prod.clone(),
                    self.env.trans(
                        &self.env.mk_mul(&ea_orig, &eb_orig),
                        &self.env.mk_mul(&enfa, &enfb),
                        &nf_prod.to_expr(self.env, self.vars),
                        h1,
                        h2,
                    ),
                ))
            }
            PolyExpr::Pow(a, exp) => {
                if *exp == 0 {
                    self.compile(&PolyExpr::constant(1))
                } else {
                    let mut expanded = (**a).clone();
                    for _ in 1..*exp {
                        expanded = expanded * (**a).clone();
                    }
                    self.compile(&expanded)
                }
            }
        }
    }
}

/// Synthesize a constructive Lean kernel proof term for `lhs = rhs` over `axiom_env`
/// and variable expressions `var_exprs` (e.g., `Expr::fvar(FVarId(x))` or `Expr::const_(x)`).
pub fn synthesize_ring_equality_proof(
    lhs: &PolyExpr,
    rhs: &PolyExpr,
    axiom_env: &RingAxiomEnv,
    var_exprs: &[Expr],
) -> Option<Expr> {
    let mut compiler = ProofCompiler {
        env: axiom_env,
        vars: var_exprs,
        steps: 0,
        max_steps: 50_000,
    };
    let elhs = axiom_env.poly_to_expr(lhs, var_exprs)?;
    let erhs = axiom_env.poly_to_expr(rhs, var_exprs)?;
    let (nf_l, h_l) = compiler.compile(lhs)?;
    let (nf_r, h_r) = compiler.compile(rhs)?;
    if nf_l != nf_r {
        return None;
    }
    let enf = nf_l.to_expr(axiom_env, var_exprs);
    let h_r_symm = axiom_env.symm(&erhs, &enf, h_r);
    Some(axiom_env.trans(&elhs, &enf, &erhs, h_l, h_r_symm))
}

/// Full Schwartz–Zippel + exact Horner normalization + constructive kernel proof pipeline.
pub fn prove_poly_equality(
    lhs: &PolyExpr,
    rhs: &PolyExpr,
    char_spec: RingCharacteristic,
    module_seed: u64,
    config: PolyFingerprintConfig,
    proof_target: Option<(&RingAxiomEnv, &[Expr])>,
) -> RingProveOutcome {
    let mut fp_matched: Option<Mersenne61PolyFingerprint> = None;
    match prefilter_poly_equality(lhs, rhs, char_spec, module_seed, config) {
        FingerprintDecision::ProvablyUnequal { lhs_fp, rhs_fp } => {
            return RingProveOutcome::PrunedUnequal { lhs_fp, rhs_fp };
        }
        FingerprintDecision::CandidateEqual { fp } => {
            fp_matched = Some(fp);
        }
        FingerprintDecision::Disabled => {}
        FingerprintDecision::Bypassed(reason) => {
            // Positive characteristic bypasses F_{2^61-1} pruning cleanly; other structural
            // limit failures stop here under FL-INV-07.
            if !matches!(reason, PolyBypassReason::PositiveCharacteristic) {
                return RingProveOutcome::Bypassed(reason);
            }
        }
    }

    let lhs_nf = match CanonicalPoly::normalize(lhs, config.limits) {
        Ok(nf) => nf,
        Err(reason) => return RingProveOutcome::Bypassed(reason),
    };
    let rhs_nf = match CanonicalPoly::normalize(rhs, config.limits) {
        Ok(nf) => nf,
        Err(reason) => return RingProveOutcome::Bypassed(reason),
    };

    if lhs_nf != rhs_nf {
        return RingProveOutcome::ExactUnequal {
            had_fingerprint_collision: fp_matched.is_some(),
        };
    }

    let horner_witness = lhs_nf.to_horner_poly_expr();
    let candidate_proof_expr =
        proof_target.and_then(|(env, vars)| synthesize_ring_equality_proof(lhs, rhs, env, vars));

    RingProveOutcome::Certified(RingNormalizationCertV1 {
        version: RING_CERT_VERSION,
        lhs: lhs.clone(),
        rhs: rhs.clone(),
        canonical_normal_form: lhs_nf,
        horner_witness,
        fingerprint: fp_matched,
        candidate_proof_expr,
    })
}

/// Helper building an `Expr::fvar(FVarId(name))` list for `n` symbolic variables `x0..x{n-1}`.
pub fn symbolic_fvars(count: usize) -> Vec<Expr> {
    (0..count)
        .map(|i| Expr::fvar(FVarId(Name::from_components([format!("x{i}").as_str()]))))
        .collect()
}
