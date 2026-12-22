//! Deterministic Schwartz–Zippel polynomial identity pre-filtering over
//! Mersenne prime field $\mathbb{F}_{2^{61}-1}$ (`AG-05`, Family 07, bead `U4`).
//!
//! # Soundness Laws
//! 1. **Universal / Characteristic-0 Ring Scope:** Because the canonical ring
//!    homomorphism $\varphi: \mathbb{Z}[x_1,\dots,x_n] \to \mathbb{F}_{2^{61}-1}$
//!    preserves all universal `CommRing`/`CommSemiring` identities (and holds over
//!    every `[CharZero α]` ring such as `Nat`/`Int`/`Rat`/`Real`/`Complex`),
//!    distinct fingerprints prove `lhs != rhs` under universal ring axioms in $O(1)$.
//! 2. **Positive-Characteristic Guard (`ZMod n`, `BitVec w`, `CharP α q`):**
//!    Characteristic-specific identities (e.g., `x + x = 0` in `ZMod 2`) evaluate
//!    nonzero in $\mathbb{F}_{2^{61}-1}$! When [`RingCharacteristic::PositivePrime`]
//!    is active ($q$ prime), evaluation runs directly in $\mathbb{F}_q$; when
//!    [`RingCharacteristic::PositiveCompositeOrUnknown`] is active, the pre-filter
//!    bypasses cleanly (`FingerprintDecision::Bypassed`) so positive-characteristic
//!    theorems are NEVER falsely pruned.
//! 3. **Non-Ring Head Exclusion:** Truncated `Nat.sub`, `Int.ediv`/`Int.emod`,
//!    and total-by-zero `Div`/`Inv` (`x / 0 = 0`) are strictly classified as
//!    non-ring heads and bypass polynomial evaluation cleanly.
//! 4. **Zero Admission Authority (`FL-INV-06`):** Matching fingerprints NEVER admit
//!    a theorem — even when $P - Q$ is a nonzero multiple of $2^{61}-1$ (where
//!    collision probability over $\mathbb{F}_{2^{61}-1}$ is `1.0`), execution falls
//!    through to exact canonical normalization and Crucible K1 + `fln-checker` replay.

use std::collections::BTreeMap;
use std::ops::{Add, Mul, Neg, Sub};

use fln_bignum::int::BigInt;
use fln_core::expr::{Expr, ExprNode, Literal};
use fln_core::lean_hash::mix_hash;
use fln_core::name::Name;

/// Mersenne prime $p = 2^{61} - 1 = 2305843009213693951$.
pub const MERSENNE_61: u64 = (1u64 << 61) - 1;

/// Number of independent deterministic CGSE evaluation points ($k = 3$).
pub const FINGERPRINT_POINTS: usize = 3;

/// Resource limits enforcing `FL-INV-07` bounded fallback on huge expressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PolyLimits {
    pub max_nodes: usize,
    pub max_degree: u32,
    pub max_vars: usize,
    pub max_terms: usize,
}

impl Default for PolyLimits {
    fn default() -> Self {
        Self {
            max_nodes: 8_192,
            max_degree: 64,
            max_vars: 256,
            max_terms: 4_096,
        }
    }
}

/// Configuration for the Schwartz–Zippel pre-filter (including `--no-poly-fingerprint` rollback).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PolyFingerprintConfig {
    /// Set `false` for `--no-poly-fingerprint` instant rollback.
    pub enabled: bool,
    pub limits: PolyLimits,
}

impl Default for PolyFingerprintConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            limits: PolyLimits::default(),
        }
    }
}

/// Characteristic discipline of the target algebraic structure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RingCharacteristic {
    /// Universal `CommRing`/`CommSemiring` identity or `[CharZero α]` (`Nat`/`Int`/`Rat`/`Real`/`Complex`).
    CharZeroOrUniversal,
    /// Prime positive characteristic `CharP α q` (e.g., `ZMod 2`, `ZMod 3`, `GF(p)`).
    PositivePrime(u64),
    /// Composite or unknown positive characteristic (e.g., `ZMod 4`, `BitVec 8`): bypasses $\mathbb{F}_{2^{61}-1}$.
    PositiveCompositeOrUnknown,
}

/// Typed reason why polynomial fingerprinting bypassed an expression (`FL-INV-07`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolyBypassReason {
    PositiveCharacteristic,
    InvalidPrimeModulus(u64),
    NonRingHead(String),
    OpaqueExpression,
    NodeLimitExceeded { limit: usize },
    DegreeLimitExceeded { degree: u32, limit: u32 },
    VarLimitExceeded { limit: usize },
}

/// Pure ring/semiring polynomial AST extracted from a Lean `Expr` or constructed directly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolyExpr {
    Const(BigInt),
    Var(u32),
    Add(Box<PolyExpr>, Box<PolyExpr>),
    Sub(Box<PolyExpr>, Box<PolyExpr>),
    Neg(Box<PolyExpr>),
    Mul(Box<PolyExpr>, Box<PolyExpr>),
    Pow(Box<PolyExpr>, u32),
}

impl Add for PolyExpr {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        Self::Add(Box::new(self), Box::new(rhs))
    }
}

impl Sub for PolyExpr {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        Self::Sub(Box::new(self), Box::new(rhs))
    }
}

impl Neg for PolyExpr {
    type Output = Self;

    fn neg(self) -> Self {
        Self::Neg(Box::new(self))
    }
}

impl Mul for PolyExpr {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        Self::Mul(Box::new(self), Box::new(rhs))
    }
}

impl PolyExpr {
    pub fn constant(v: i64) -> Self {
        Self::Const(BigInt::from_i64(v))
    }

    pub fn constant_bigint(v: BigInt) -> Self {
        Self::Const(v)
    }

    pub fn var(idx: u32) -> Self {
        Self::Var(idx)
    }

    pub fn pow(a: Self, exp: u32) -> Self {
        Self::Pow(Box::new(a), exp)
    }

    /// Count AST nodes and total algebraic degree under `limits`.
    pub fn check_bounds(&self, limits: PolyLimits) -> Result<(usize, u32, u32), PolyBypassReason> {
        let mut nodes = 0usize;
        let mut max_var_plus_one = 0u32;
        fn walk(
            e: &PolyExpr,
            limits: PolyLimits,
            nodes: &mut usize,
            max_var_plus_one: &mut u32,
        ) -> Result<u32, PolyBypassReason> {
            *nodes = nodes.saturating_add(1);
            if *nodes > limits.max_nodes {
                return Err(PolyBypassReason::NodeLimitExceeded {
                    limit: limits.max_nodes,
                });
            }
            let deg = match e {
                PolyExpr::Const(_) => 0,
                PolyExpr::Var(v) => {
                    let next = v.saturating_add(1);
                    if next as usize > limits.max_vars {
                        return Err(PolyBypassReason::VarLimitExceeded {
                            limit: limits.max_vars,
                        });
                    }
                    if next > *max_var_plus_one {
                        *max_var_plus_one = next;
                    }
                    1
                }
                PolyExpr::Neg(a) => walk(a, limits, nodes, max_var_plus_one)?,
                PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) => {
                    let da = walk(a, limits, nodes, max_var_plus_one)?;
                    let db = walk(b, limits, nodes, max_var_plus_one)?;
                    da.max(db)
                }
                PolyExpr::Mul(a, b) => {
                    let da = walk(a, limits, nodes, max_var_plus_one)?;
                    let db = walk(b, limits, nodes, max_var_plus_one)?;
                    da.saturating_add(db)
                }
                PolyExpr::Pow(a, exp) => {
                    let da = walk(a, limits, nodes, max_var_plus_one)?;
                    da.saturating_mul(*exp)
                }
            };
            if deg > limits.max_degree {
                return Err(PolyBypassReason::DegreeLimitExceeded {
                    degree: deg,
                    limit: limits.max_degree,
                });
            }
            Ok(deg)
        }
        let deg = walk(self, limits, &mut nodes, &mut max_var_plus_one)?;
        Ok((nodes, deg, max_var_plus_one))
    }
}

/// 3-point deterministic fingerprint over $\mathbb{F}_p$.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Mersenne61PolyFingerprint {
    pub modulus: u64,
    pub evals: [u64; FINGERPRINT_POINTS],
}

/// Outcome of $O(1)$ Schwartz–Zippel speculative disproof pre-filtering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FingerprintDecision {
    /// Pre-filter disabled via `--no-poly-fingerprint`.
    Disabled,
    /// Expression or characteristic requires bypassing $\mathbb{F}_{2^{61}-1}$ pre-filtering.
    Bypassed(PolyBypassReason),
    /// Distinct evaluations in $\mathbb{F}_p$: provably unequal under universal ring axioms
    /// (or prime characteristic $p$). Safe $O(1)$ pruning!
    ProvablyUnequal {
        lhs_fp: Mersenne61PolyFingerprint,
        rhs_fp: Mersenne61PolyFingerprint,
    },
    /// All $k=3$ evaluations agree: proceed to exact Horner normalization & K1 certification.
    CandidateEqual { fp: Mersenne61PolyFingerprint },
}

// ---------------------------------------------------------------------------
// Fast division-free arithmetic over F_{2^61 - 1} and general prime F_q
// ---------------------------------------------------------------------------

#[inline]
pub fn add_mod_m61(a: u64, b: u64) -> u64 {
    let s = a + b;
    let r = (s & MERSENNE_61) + (s >> 61);
    if r >= MERSENNE_61 { r - MERSENNE_61 } else { r }
}

#[inline]
pub fn sub_mod_m61(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { MERSENNE_61 - (b - a) }
}

#[inline]
pub fn mul_mod_m61(a: u64, b: u64) -> u64 {
    let prod = u128::from(a) * u128::from(b);
    let lo = (prod as u64) & MERSENNE_61;
    let hi = (prod >> 61) as u64;
    add_mod_m61(lo, hi)
}

#[inline]
fn add_mod(a: u64, b: u64, p: u64) -> u64 {
    if p == MERSENNE_61 {
        add_mod_m61(a, b)
    } else {
        ((u128::from(a) + u128::from(b)) % u128::from(p)) as u64
    }
}

#[inline]
fn sub_mod(a: u64, b: u64, p: u64) -> u64 {
    if p == MERSENNE_61 {
        sub_mod_m61(a, b)
    } else if a >= b {
        a - b
    } else {
        p - (b - a)
    }
}

#[inline]
fn mul_mod(a: u64, b: u64, p: u64) -> u64 {
    if p == MERSENNE_61 {
        mul_mod_m61(a, b)
    } else {
        ((u128::from(a) * u128::from(b)) % u128::from(p)) as u64
    }
}

fn pow_mod(mut base: u64, mut exp: u32, p: u64) -> u64 {
    let mut acc = 1u64 % p;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_mod(acc, base, p);
        }
        base = mul_mod(base, base, p);
        exp >>= 1;
    }
    acc
}

/// Reduce an arbitrary-precision signed [`BigInt`] modulo prime `p` in `[0, p)`.
pub fn bigint_mod_u64(v: &BigInt, p: u64) -> u64 {
    // Evaluate little-endian base-2^64 limbs via Horner's method mod p.
    let mag_limbs = v.magnitude().limbs_le();
    let p128 = u128::from(p);
    let base_mod = ((1u128 << 64) % p128) as u64;
    let mut rem = 0u64;
    for &limb in mag_limbs.iter().rev() {
        let limb_mod = (u128::from(limb) % p128) as u64;
        rem = add_mod(mul_mod(rem, base_mod, p), limb_mod, p);
    }
    if v.is_negative() && rem != 0 {
        p - rem
    } else {
        rem
    }
}

fn is_small_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut d = 5u64;
    while d.saturating_mul(d) <= n {
        if n.is_multiple_of(d) || n.is_multiple_of(d + 2) {
            return false;
        }
        d += 6;
    }
    true
}

/// Pure deterministic CGSE point generator using `fln_core::lean_hash::mix_hash` + SplitMix64
/// (zero `fln-hash` dependency needed in `fln-anvil`, `FL-INV-01` 100% deterministic!).
fn cgse_eval_point(module_seed: u64, point_idx: usize, var_idx: u32, modulus: u64) -> u64 {
    let mut z = mix_hash(
        mix_hash(0x5A17_6161_2026_0004, module_seed),
        mix_hash(point_idx as u64, u64::from(var_idx)),
    );
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^= z >> 31;
    if modulus == MERSENNE_61 {
        let v = z & MERSENNE_61;
        if v == MERSENNE_61 { 0 } else { v }
    } else {
        z % modulus
    }
}

fn eval_poly_at_point(poly: &PolyExpr, module_seed: u64, point_idx: usize, p: u64) -> u64 {
    match poly {
        PolyExpr::Const(c) => bigint_mod_u64(c, p),
        PolyExpr::Var(v) => cgse_eval_point(module_seed, point_idx, *v, p),
        PolyExpr::Neg(a) => {
            let va = eval_poly_at_point(a, module_seed, point_idx, p);
            if va == 0 { 0 } else { p - va }
        }
        PolyExpr::Add(a, b) => add_mod(
            eval_poly_at_point(a, module_seed, point_idx, p),
            eval_poly_at_point(b, module_seed, point_idx, p),
            p,
        ),
        PolyExpr::Sub(a, b) => sub_mod(
            eval_poly_at_point(a, module_seed, point_idx, p),
            eval_poly_at_point(b, module_seed, point_idx, p),
            p,
        ),
        PolyExpr::Mul(a, b) => mul_mod(
            eval_poly_at_point(a, module_seed, point_idx, p),
            eval_poly_at_point(b, module_seed, point_idx, p),
            p,
        ),
        PolyExpr::Pow(a, exp) => {
            let va = eval_poly_at_point(a, module_seed, point_idx, p);
            pow_mod(va, *exp, p)
        }
    }
}

/// Evaluate a deterministic 3-point Schwartz–Zippel fingerprint for `poly`.
pub fn compute_fingerprint(
    poly: &PolyExpr,
    char_spec: RingCharacteristic,
    module_seed: u64,
    limits: PolyLimits,
) -> Result<Mersenne61PolyFingerprint, PolyBypassReason> {
    poly.check_bounds(limits)?;
    let modulus = match char_spec {
        RingCharacteristic::CharZeroOrUniversal => MERSENNE_61,
        RingCharacteristic::PositivePrime(q) => {
            if !is_small_prime(q) {
                return Err(PolyBypassReason::InvalidPrimeModulus(q));
            }
            q
        }
        RingCharacteristic::PositiveCompositeOrUnknown => {
            return Err(PolyBypassReason::PositiveCharacteristic);
        }
    };
    let mut evals = [0u64; FINGERPRINT_POINTS];
    for (pt, slot) in evals.iter_mut().enumerate() {
        *slot = eval_poly_at_point(poly, module_seed, pt, modulus);
    }
    Ok(Mersenne61PolyFingerprint { modulus, evals })
}

/// Compare two polynomials in $O(1)$ via deterministic Schwartz–Zippel fingerprinting.
pub fn prefilter_poly_equality(
    lhs: &PolyExpr,
    rhs: &PolyExpr,
    char_spec: RingCharacteristic,
    module_seed: u64,
    config: PolyFingerprintConfig,
) -> FingerprintDecision {
    if !config.enabled {
        return FingerprintDecision::Disabled;
    }
    let lhs_fp = match compute_fingerprint(lhs, char_spec, module_seed, config.limits) {
        Ok(fp) => fp,
        Err(reason) => return FingerprintDecision::Bypassed(reason),
    };
    let rhs_fp = match compute_fingerprint(rhs, char_spec, module_seed, config.limits) {
        Ok(fp) => fp,
        Err(reason) => return FingerprintDecision::Bypassed(reason),
    };
    if lhs_fp != rhs_fp {
        FingerprintDecision::ProvablyUnequal { lhs_fp, rhs_fp }
    } else {
        FingerprintDecision::CandidateEqual { fp: lhs_fp }
    }
}

// ---------------------------------------------------------------------------
// Lean `Expr` -> `PolyExpr` extractor with strict non-ring head rejection
// ---------------------------------------------------------------------------

/// Names explicitly forbidden from ring polynomial evaluation (Lean truncation &
/// total-by-zero division/inversion semantics).
const FORBIDDEN_NON_RING_HEADS: &[&str] = &[
    "Nat.sub",
    "Nat.div",
    "Nat.mod",
    "Int.ediv",
    "Int.emod",
    "Int.tdiv",
    "Int.tmod",
    "Int.fdiv",
    "Int.fmod",
    "HDiv.hDiv",
    "Div.div",
    "HMod.hMod",
    "Mod.mod",
    "Inv.inv",
];

/// Extracted polynomial plus deterministic variable table mapping `Expr` atoms to variable IDs.
#[derive(Debug, Clone)]
pub struct ExtractedRingPoly {
    pub poly: PolyExpr,
    pub var_names: Vec<Name>,
}

/// Extract a pure ring/semiring [`PolyExpr`] from a Lean kernel [`Expr`], strictly
/// rejecting truncated `Nat.sub`, `Div`/`Inv`, and any unrecognized opaque head!
pub fn extract_ring_poly_from_expr(
    expr: &Expr,
    limits: PolyLimits,
) -> Result<ExtractedRingPoly, PolyBypassReason> {
    let mut vars: BTreeMap<String, (Name, u32)> = BTreeMap::new();
    let mut var_names: Vec<Name> = Vec::new();
    let mut nodes = 0usize;

    fn extract(
        expr: &Expr,
        limits: PolyLimits,
        nodes: &mut usize,
        vars: &mut BTreeMap<String, (Name, u32)>,
        var_names: &mut Vec<Name>,
    ) -> Result<PolyExpr, PolyBypassReason> {
        *nodes = nodes.saturating_add(1);
        if *nodes > limits.max_nodes {
            return Err(PolyBypassReason::NodeLimitExceeded {
                limit: limits.max_nodes,
            });
        }
        match expr.node() {
            ExprNode::Lit {
                literal: Literal::Nat(nat),
            } => {
                let n = fln_bignum::nat::BigNat::from_limbs_le(nat.limbs_le().to_vec());
                Ok(PolyExpr::Const(BigInt::from_sign_magnitude(false, n)))
            }
            ExprNode::FVar { id } => {
                let key = id.0.to_display_string();
                if let Some(&(_, idx)) = vars.get(&key) {
                    Ok(PolyExpr::Var(idx))
                } else {
                    if var_names.len() >= limits.max_vars {
                        return Err(PolyBypassReason::VarLimitExceeded {
                            limit: limits.max_vars,
                        });
                    }
                    let idx = var_names.len() as u32;
                    vars.insert(key, (id.0.clone(), idx));
                    var_names.push(id.0.clone());
                    Ok(PolyExpr::Var(idx))
                }
            }
            ExprNode::Const { name, .. } => {
                let s = name.to_display_string();
                match s.as_str() {
                    "Nat.zero" | "Int.zero" | "Ring.zero" => Ok(PolyExpr::constant(0)),
                    "Ring.one" => Ok(PolyExpr::constant(1)),
                    _ if FORBIDDEN_NON_RING_HEADS.contains(&s.as_str()) => {
                        Err(PolyBypassReason::NonRingHead(s))
                    }
                    _ => Err(PolyBypassReason::NonRingHead(s)),
                }
            }
            ExprNode::App { .. } => {
                let (head, args) = collect_app_spine(expr);
                let ExprNode::Const { name, .. } = head.node() else {
                    return Err(PolyBypassReason::OpaqueExpression);
                };
                let head_str = name.to_display_string();
                if FORBIDDEN_NON_RING_HEADS.contains(&head_str.as_str()) {
                    return Err(PolyBypassReason::NonRingHead(head_str));
                }
                match (head_str.as_str(), args.len()) {
                    ("Nat.add" | "Int.add" | "Ring.add", 2) => Ok(PolyExpr::add(
                        extract(args[0], limits, nodes, vars, var_names)?,
                        extract(args[1], limits, nodes, vars, var_names)?,
                    )),
                    ("HAdd.hAdd", 6) => Ok(PolyExpr::add(
                        extract(args[4], limits, nodes, vars, var_names)?,
                        extract(args[5], limits, nodes, vars, var_names)?,
                    )),
                    ("Int.sub" | "Ring.sub", 2) => Ok(PolyExpr::sub(
                        extract(args[0], limits, nodes, vars, var_names)?,
                        extract(args[1], limits, nodes, vars, var_names)?,
                    )),
                    ("Int.neg" | "Ring.neg", 1) => Ok(PolyExpr::neg(extract(
                        args[0], limits, nodes, vars, var_names,
                    )?)),
                    ("Neg.neg", 3) => Ok(PolyExpr::neg(extract(
                        args[2], limits, nodes, vars, var_names,
                    )?)),
                    ("Nat.mul" | "Int.mul" | "Ring.mul", 2) => Ok(PolyExpr::mul(
                        extract(args[0], limits, nodes, vars, var_names)?,
                        extract(args[1], limits, nodes, vars, var_names)?,
                    )),
                    ("HMul.hMul", 6) => Ok(PolyExpr::mul(
                        extract(args[4], limits, nodes, vars, var_names)?,
                        extract(args[5], limits, nodes, vars, var_names)?,
                    )),
                    ("Int.ofNat", 1) => extract(args[0], limits, nodes, vars, var_names),
                    ("Nat.succ", 1) => Ok(PolyExpr::add(
                        extract(args[0], limits, nodes, vars, var_names)?,
                        PolyExpr::constant(1),
                    )),
                    _ => Err(PolyBypassReason::NonRingHead(head_str)),
                }
            }
            _ => Err(PolyBypassReason::OpaqueExpression),
        }
    }

    let poly = extract(expr, limits, &mut nodes, &mut vars, &mut var_names)?;
    poly.check_bounds(limits)?;
    Ok(ExtractedRingPoly { poly, var_names })
}

fn collect_app_spine(mut expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut rev_args = Vec::new();
    while let ExprNode::App { f, a } = expr.node() {
        rev_args.push(a);
        expr = f;
    }
    rev_args.reverse();
    (expr, rev_args)
}
