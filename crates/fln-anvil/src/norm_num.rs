//! Native arbitrary-precision numeric normalization (`norm_num`) with
//! versioned, independently replayable certificates (plan §12.4, bead `fln-7kv`).
//!
//! Supported domains: exact arbitrary-precision `Nat`, `Int`, canonical reduced
//! `Rat` (`den >= 1`, `gcd(|num|, den) = 1`), `Bool`, and decidable numeric
//! propositions (`Eq`, `Ne`, `LE`, `LT`, `GE`, `GT`, `Dvd`, `Not`).
//!
//! Every operation uses `fln-bignum` under an explicit deterministic [`Meter`]
//! (steps, operand/result limb width, AST/DAG nodes, depth, certificate bytes,
//! and cooperative cancellation) so adversarial inputs such as `2 ^ (2 ^ 30)`
//! return typed [`NormNumInconclusive`] (FL-INV-07) before allocation rather
//! than hanging, overflowing, or panicking.
//!
//! **FL-INV-06 boundary:** `fln-anvil` is an untrusted accelerator with zero
//! dependency on `fln-kernel`, `fln-checker`, or `fln-admission`. Certificates
//! and synthesized `Expr` proof candidates carry zero admission authority;
//! every theorem still enters an environment only through Crucible K1 and the
//! independent checker.

use std::cmp::Ordering;
use std::fmt;

use fln_bignum::{int::BigInt, nat::BigNat};
use fln_core::expr::{Expr, ExprNode, Literal, NatLit};
use fln_core::level::Level;
use fln_core::name::Name;

use crate::NormNumOutcome;

mod certificate;
pub use certificate::{
    NORM_NUM_CERTIFICATE_VERSION, NormNumCertificate, NormNumCertificateError, NormNumStep,
    check_certificate, check_certificate_with_cancel, decode_certificate, encode_certificate,
};

#[cfg(test)]
mod tests;

/// Numeric domains supported by the native `norm_num` core.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum NormNumDomain {
    Nat,
    Int,
    Rat,
    Bool,
    Prop,
}

/// Exact manifest of supported numeric operations (bead `fln-7kv` review amendment).
pub const SUPPORTED_MANIFEST: &[&str] = &[
    "Nat.zero",
    "Nat.succ",
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.div",
    "Nat.mod",
    "Nat.pow",
    "Nat.gcd",
    "Nat.min",
    "Nat.max",
    "Nat.beq",
    "Nat.ble",
    "Nat.le",
    "Nat.lt",
    "Int.ofNat",
    "Int.negSucc",
    "Int.neg",
    "Int.natAbs",
    "Int.add",
    "Int.sub",
    "Int.mul",
    "Int.tdiv",
    "Int.tmod",
    "Int.ediv",
    "Int.emod",
    "Int.fdiv",
    "Int.fmod",
    "Int.pow",
    "Int.gcd",
    "Int.beq",
    "Int.ble",
    "Int.le",
    "Int.lt",
    "Rat.ofInt",
    "Rat.divInt",
    "Rat.neg",
    "Rat.inv",
    "Rat.add",
    "Rat.sub",
    "Rat.mul",
    "Rat.div",
    "Rat.pow",
    "Rat.zpow",
    "Rat.le",
    "Rat.lt",
    "OfNat.ofNat(Nat|Int|Rat)",
    "HAdd.hAdd(Nat|Int|Rat)",
    "HSub.hSub(Nat|Int|Rat)",
    "HMul.hMul(Nat|Int|Rat)",
    "HDiv.hDiv(Nat|Int|Rat)",
    "HMod.hMod(Nat|Int)",
    "HPow.hPow(Nat^Nat|Int^Nat|Rat^Nat|Rat^Int)",
    "Neg.neg(Int|Rat)",
    "Inv.inv(Rat)",
    "LE.le|LT.lt|GE.ge|GT.gt(Nat|Int|Rat)",
    "Eq|Ne(Nat|Int|Rat|Bool)",
    "Dvd.dvd(Nat|Int)",
    "BEq.beq(Nat|Int|Bool)",
    "Bool.true|Bool.false|Bool.not|Bool.and|Bool.or",
    "Not(decidable numeric Prop)",
];

/// Exact manifest of explicitly refused input families (bead `fln-7kv`).
pub const REFUSED_MANIFEST: &[&str] = &[
    "free_or_bound_variables",
    "metavariables",
    "binders_sorts_projections",
    "string_literals",
    "floating_point_and_transcendentals",
    "unknown_constants",
    "mixed_domain_operators",
    "non_canonical_typeclass_instances",
    "negative_exponent_on_integral_domain",
    "malformed_application_arity",
];

/// Typed reason why `norm_num` declined an expression as out of scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormNumRefusal {
    /// Expression contains a free variable, bound variable, or metavariable.
    NonGroundTerm,
    /// Expression is a sort, binder, let-expression, projection, or string literal.
    NonNumericSyntax,
    /// Operator head is not in [`SUPPORTED_MANIFEST`].
    UnsupportedConstant(Name),
    /// Recognized operator received an unexpected argument count.
    UnsupportedArity { head: Name, arity: usize },
    /// Typeclass operator carried an unsupported or mixed domain type.
    UnsupportedDomain(Name),
    /// Typeclass operator carried a non-canonical or unrecognized instance.
    UnsupportedInstance(Name),
    /// Integer or natural exponentiation received a non-natural exponent.
    UnsupportedExponentDomain,
}

/// Resource axis charged by [`NormNumLimits`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NormNumResource {
    Steps,
    Limbs,
    Nodes,
    Depth,
    CertificateBytes,
    Allocation,
}

/// Typed non-answer for `norm_num` (FL-INV-07: never promoted to acceptance or refusal).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormNumInconclusive {
    Cancelled,
    ResourceLimit {
        resource: NormNumResource,
        limit: u64,
        observed: u64,
    },
}

/// Deterministic resource budget governing normalization, certificate replay, and codecs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NormNumLimits {
    pub max_steps: u64,
    pub max_limbs: usize,
    pub max_nodes: usize,
    pub max_depth: usize,
    pub max_certificate_bytes: usize,
}

impl Default for NormNumLimits {
    fn default() -> Self {
        Self {
            max_steps: 1_000_000,
            max_limbs: 512,
            max_nodes: 65_536,
            max_depth: 1_024,
            max_certificate_bytes: 4 * 1024 * 1024,
        }
    }
}

/// Canonical arbitrary-precision rational `num / den` with `den >= 1`,
/// `gcd(|num|, den) == 1`, and `num == 0 => den == 1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BigRat {
    num: BigInt,
    den: BigNat,
}

impl BigRat {
    /// Construct a rational only if `(num, den)` is already strictly canonical.
    pub fn from_canonical(num: BigInt, den: BigNat) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        if num.is_zero() {
            return (den == BigNat::from_u64(1)).then_some(Self { num, den });
        }
        if num.magnitude().gcd(&den) != BigNat::from_u64(1) {
            return None;
        }
        Some(Self { num, den })
    }

    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigNat::from_u64(1),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::from_i64(1),
            den: BigNat::from_u64(1),
        }
    }

    pub fn from_int(num: BigInt) -> Self {
        Self {
            num,
            den: BigNat::from_u64(1),
        }
    }

    pub fn num(&self) -> &BigInt {
        &self.num
    }

    pub fn den(&self) -> &BigNat {
        &self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    #[cfg(test)]
    pub(crate) fn from_unchecked_for_test(num: BigInt, den: BigNat) -> Self {
        Self { num, den }
    }

    /// Normalize `(num, den)` using Lean's total `Rat.divInt` semantics (`x / 0 = 0`).
    pub(crate) fn from_int_pair(num: BigInt, den: BigInt, meter: &mut Meter<'_>) -> Attempt<Self> {
        meter.int_width(&num)?;
        meter.int_width(&den)?;
        if den.is_zero() || num.is_zero() {
            return Ok(Self::zero());
        }
        let negative = num.is_negative() ^ den.is_negative();
        let abs_num = meter.copy_nat(num.magnitude())?;
        let abs_den = meter.copy_nat(den.magnitude())?;
        Self::reduce(negative, abs_num, abs_den, meter)
    }

    pub(crate) fn reduce(
        negative: bool,
        abs_num: BigNat,
        abs_den: BigNat,
        meter: &mut Meter<'_>,
    ) -> Attempt<Self> {
        meter.nat_width(&abs_num)?;
        meter.nat_width(&abs_den)?;
        if abs_den.is_zero() || abs_num.is_zero() {
            return Ok(Self::zero());
        }
        let g = meter.nat_gcd(&abs_num, &abs_den)?;
        let (rnum, rden) = if g == BigNat::from_u64(1) {
            (abs_num, abs_den)
        } else {
            (meter.nat_div(&abs_num, &g)?, meter.nat_div(&abs_den, &g)?)
        };
        Ok(Self {
            num: BigInt::from_sign_magnitude(negative, rnum),
            den: rden,
        })
    }

    pub(crate) fn neg(&self, meter: &mut Meter<'_>) -> Attempt<Self> {
        meter.int_width(&self.num)?;
        meter.nat_width(&self.den)?;
        if self.num.is_zero() {
            return Ok(Self::zero());
        }
        Ok(Self {
            num: self.num.neg(),
            den: meter.copy_nat(&self.den)?,
        })
    }

    pub(crate) fn inv(&self, meter: &mut Meter<'_>) -> Attempt<Self> {
        meter.int_width(&self.num)?;
        meter.nat_width(&self.den)?;
        if self.num.is_zero() {
            return Ok(Self::zero());
        }
        let negative = self.num.is_negative();
        let new_num = meter.copy_nat(&self.den)?;
        let new_den = meter.copy_nat(self.num.magnitude())?;
        // Already coprime because self was canonical.
        Ok(Self {
            num: BigInt::from_sign_magnitude(negative, new_num),
            den: new_den,
        })
    }

    pub(crate) fn add_sub(
        &self,
        other: &Self,
        subtract: bool,
        meter: &mut Meter<'_>,
    ) -> Attempt<Self> {
        let g = meter.nat_gcd(&self.den, &other.den)?;
        let left_scale = BigInt::from_sign_magnitude(false, meter.nat_div(&other.den, &g)?);
        let right_scale = BigInt::from_sign_magnitude(false, meter.nat_div(&self.den, &g)?);
        let left = meter.int_mul(&self.num, &left_scale)?;
        let right = meter.int_mul(&other.num, &right_scale)?;
        let num = if subtract {
            meter.int_sub(&left, &right)?
        } else {
            meter.int_add(&left, &right)?
        };
        let den = meter.nat_mul(&self.den, left_scale.magnitude())?;
        Self::reduce(
            num.is_negative(),
            meter.copy_nat(num.magnitude())?,
            den,
            meter,
        )
    }

    pub(crate) fn mul(&self, other: &Self, meter: &mut Meter<'_>) -> Attempt<Self> {
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero());
        }
        // Cross-cancel before multiplying to keep intermediate limbs small.
        let g1 = meter.nat_gcd(self.num.magnitude(), &other.den)?;
        let g2 = meter.nat_gcd(other.num.magnitude(), &self.den)?;
        let a_num = meter.nat_div(self.num.magnitude(), &g1)?;
        let b_den = meter.nat_div(&other.den, &g1)?;
        let b_num = meter.nat_div(other.num.magnitude(), &g2)?;
        let a_den = meter.nat_div(&self.den, &g2)?;
        let num_mag = meter.nat_mul(&a_num, &b_num)?;
        let den = meter.nat_mul(&a_den, &b_den)?;
        let negative = self.num.is_negative() ^ other.num.is_negative();
        Ok(Self {
            num: BigInt::from_sign_magnitude(negative, num_mag),
            den,
        })
    }

    pub(crate) fn div(&self, other: &Self, meter: &mut Meter<'_>) -> Attempt<Self> {
        if other.is_zero() {
            return Ok(Self::zero());
        }
        let inv = other.inv(meter)?;
        self.mul(&inv, meter)
    }

    pub(crate) fn pow_nat(&self, exp: &BigNat, meter: &mut Meter<'_>) -> Attempt<Self> {
        meter.nat_width(exp)?;
        if exp.is_zero() {
            return Ok(Self::one());
        }
        if self.is_zero() {
            return Ok(Self::zero());
        }
        let num_pow = meter.nat_pow(self.num.magnitude(), exp)?;
        let den_pow = meter.nat_pow(&self.den, exp)?;
        let odd_exp = (exp.limbs_le().first().copied().unwrap_or(0) & 1) == 1;
        let negative = self.num.is_negative() && odd_exp;
        // If gcd(|num|, den) = 1 then gcd(|num|^k, den^k) = 1.
        Ok(Self {
            num: BigInt::from_sign_magnitude(negative, num_pow),
            den: den_pow,
        })
    }

    pub(crate) fn pow_int(&self, exp: &BigInt, meter: &mut Meter<'_>) -> Attempt<Self> {
        meter.int_width(exp)?;
        if exp.is_zero() {
            return Ok(Self::one());
        }
        if !exp.is_negative() {
            return self.pow_nat(exp.magnitude(), meter);
        }
        if self.is_zero() {
            return Ok(Self::zero());
        }
        let inv = self.inv(meter)?;
        inv.pow_nat(exp.magnitude(), meter)
    }

    pub(crate) fn cmp_metered(&self, other: &Self, meter: &mut Meter<'_>) -> Attempt<Ordering> {
        if self.den == other.den {
            meter.int_width(&self.num)?;
            meter.int_width(&other.num)?;
            meter.tick(
                self.num
                    .magnitude()
                    .limbs_le()
                    .len()
                    .max(other.num.magnitude().limbs_le().len()) as u64
                    + 1,
            )?;
            return Ok(self.num.as_view().cmp(other.num.as_view()));
        }
        let other_den = BigInt::from_sign_magnitude(false, meter.copy_nat(&other.den)?);
        let lhs = meter.int_mul(&self.num, &other_den)?;
        let self_den = BigInt::from_sign_magnitude(false, meter.copy_nat(&self.den)?);
        let rhs = meter.int_mul(&other.num, &self_den)?;
        Ok(lhs.as_view().cmp(rhs.as_view()))
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == BigNat::from_u64(1) {
            write!(f, "{}", self.num.to_decimal())
        } else {
            write!(f, "{}/{}", self.num.to_decimal(), self.den.to_decimal())
        }
    }
}

/// Canonical value produced by `norm_num`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormNumValue {
    Nat(BigNat),
    Int(BigInt),
    Rat(BigRat),
    Bool(bool),
    Prop(bool),
}

impl NormNumValue {
    pub const fn domain(&self) -> NormNumDomain {
        match self {
            Self::Nat(_) => NormNumDomain::Nat,
            Self::Int(_) => NormNumDomain::Int,
            Self::Rat(_) => NormNumDomain::Rat,
            Self::Bool(_) => NormNumDomain::Bool,
            Self::Prop(_) => NormNumDomain::Prop,
        }
    }

    /// Canonical Lean `Expr` representing this normalized value.
    pub fn to_expr(&self) -> Expr {
        match self {
            Self::Nat(n) => nat_expr(n),
            Self::Int(i) => int_expr(i),
            Self::Rat(r) => rat_expr(r),
            Self::Bool(true) => Expr::const_(name(&["Bool", "true"]), Vec::new()),
            Self::Bool(false) => Expr::const_(name(&["Bool", "false"]), Vec::new()),
            Self::Prop(true) => Expr::const_(name(&["True"]), Vec::new()),
            Self::Prop(false) => Expr::const_(name(&["False"]), Vec::new()),
        }
    }
}

/// Unary operations supported in `norm_num` ASTs and certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NormNumUnaryOp {
    NatSucc,
    IntOfNat,
    IntNegSucc,
    IntNeg,
    IntNatAbs,
    RatOfInt,
    RatNeg,
    RatInv,
    BoolNot,
    PropNot,
}

/// Binary value-producing operations supported in `norm_num` ASTs and certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NormNumBinaryOp {
    NatAdd,
    NatSub,
    NatMul,
    NatDiv,
    NatMod,
    NatPow,
    NatGcd,
    NatMin,
    NatMax,
    NatBeq,
    NatBle,
    IntAdd,
    IntSub,
    IntMul,
    IntTdiv,
    IntTmod,
    IntEdiv,
    IntEmod,
    IntFdiv,
    IntFmod,
    IntPow,
    IntGcd,
    IntBeq,
    IntBle,
    RatDivInt,
    RatAdd,
    RatSub,
    RatMul,
    RatDiv,
    RatPowNat,
    RatPowInt,
    BoolAnd,
    BoolOr,
    BoolBeq,
}

/// Binary proposition-producing relations supported in `norm_num` ASTs and certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NormNumRelOp {
    NatEq,
    NatNe,
    NatLe,
    NatLt,
    NatDvd,
    IntEq,
    IntNe,
    IntLe,
    IntLt,
    IntDvd,
    RatEq,
    RatNe,
    RatLe,
    RatLt,
    BoolEq,
    BoolNe,
}

/// Normalized ground arithmetic term extracted from a Lean `Expr`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormNumTerm {
    NatLit(BigNat),
    IntLit(BigInt),
    RatLit(BigRat),
    BoolLit(bool),
    Unary {
        op: NormNumUnaryOp,
        arg: Box<NormNumTerm>,
    },
    Binary {
        op: NormNumBinaryOp,
        lhs: Box<NormNumTerm>,
        rhs: Box<NormNumTerm>,
    },
    Rel {
        op: NormNumRelOp,
        lhs: Box<NormNumTerm>,
        rhs: Box<NormNumTerm>,
    },
}

/// Full structured output of a successful native `norm_num` evaluation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormNumReport {
    pub input: NormNumTerm,
    pub value: NormNumValue,
    pub result_expr: Expr,
    pub proof: Option<Expr>,
    pub certificate: NormNumCertificate,
    pub steps_used: u64,
}

/// Detailed outcome of [`evaluate`] / [`evaluate_with_cancel`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormNumEvalOutcome {
    Normalized(Box<NormNumReport>),
    Unsupported(NormNumRefusal),
    Inconclusive(NormNumInconclusive),
}

pub(crate) type Attempt<T> = Result<T, NormNumInconclusive>;

pub(crate) struct Meter<'a> {
    pub(crate) limits: NormNumLimits,
    pub(crate) used: u64,
    pub(crate) bytes: usize,
    pub(crate) cancelled: &'a mut dyn FnMut() -> bool,
}

impl Meter<'_> {
    pub(crate) fn limit(
        resource: NormNumResource,
        limit: usize,
        observed: usize,
    ) -> NormNumInconclusive {
        NormNumInconclusive::ResourceLimit {
            resource,
            limit: u64::try_from(limit).unwrap_or(u64::MAX),
            observed: u64::try_from(observed).unwrap_or(u64::MAX),
        }
    }

    pub(crate) fn tick(&mut self, amount: u64) -> Attempt<()> {
        if (self.cancelled)() {
            return Err(NormNumInconclusive::Cancelled);
        }
        let next = self.used.saturating_add(amount);
        if next > self.limits.max_steps || amount > u64::MAX - self.used {
            return Err(NormNumInconclusive::ResourceLimit {
                resource: NormNumResource::Steps,
                limit: self.limits.max_steps,
                observed: next,
            });
        }
        self.used = next;
        Ok(())
    }

    pub(crate) fn check_limbs(&mut self, limbs: usize) -> Attempt<()> {
        self.tick(1)?;
        if limbs > self.limits.max_limbs {
            return Err(Self::limit(
                NormNumResource::Limbs,
                self.limits.max_limbs,
                limbs,
            ));
        }
        Ok(())
    }

    pub(crate) fn check_nodes(&mut self, count: usize) -> Attempt<()> {
        self.tick(1)?;
        if count > self.limits.max_nodes {
            return Err(Self::limit(
                NormNumResource::Nodes,
                self.limits.max_nodes,
                count,
            ));
        }
        Ok(())
    }

    pub(crate) fn check_depth(&mut self, depth: usize) -> Attempt<()> {
        self.tick(1)?;
        if depth > self.limits.max_depth {
            return Err(Self::limit(
                NormNumResource::Depth,
                self.limits.max_depth,
                depth,
            ));
        }
        Ok(())
    }

    pub(crate) fn storage(&mut self, bytes: usize) -> Attempt<()> {
        self.tick(1)?;
        let next = self.bytes.saturating_add(bytes);
        if next > self.limits.max_certificate_bytes || bytes > usize::MAX - self.bytes {
            return Err(Self::limit(
                NormNumResource::CertificateBytes,
                self.limits.max_certificate_bytes,
                next,
            ));
        }
        self.bytes = next;
        Ok(())
    }

    pub(crate) fn reserve<T>(&mut self, values: &mut Vec<T>, additional: usize) -> Attempt<()> {
        self.storage(additional.saturating_mul(std::mem::size_of::<T>()))?;
        values.try_reserve(additional).map_err(|_| {
            Self::limit(
                NormNumResource::Allocation,
                values.capacity(),
                values.len().saturating_add(additional),
            )
        })
    }

    pub(crate) fn nat_width(&mut self, n: &BigNat) -> Attempt<()> {
        self.check_limbs(n.limbs_le().len())
    }

    pub(crate) fn int_width(&mut self, n: &BigInt) -> Attempt<()> {
        self.check_limbs(n.magnitude().limbs_le().len())
    }

    pub(crate) fn copy_nat(&mut self, n: &BigNat) -> Attempt<BigNat> {
        let limbs = n.limbs_le().len();
        self.check_limbs(limbs)?;
        self.tick(limbs as u64)?;
        self.storage(limbs.saturating_mul(8))?;
        Ok(n.clone())
    }

    pub(crate) fn copy_int(&mut self, n: &BigInt) -> Attempt<BigInt> {
        let limbs = n.magnitude().limbs_le().len();
        self.check_limbs(limbs)?;
        self.tick(limbs as u64)?;
        self.storage(limbs.saturating_mul(8))?;
        Ok(n.clone())
    }

    pub(crate) fn copy_rat(&mut self, r: &BigRat) -> Attempt<BigRat> {
        Ok(BigRat {
            num: self.copy_int(&r.num)?,
            den: self.copy_nat(&r.den)?,
        })
    }

    pub(crate) fn copy_value(&mut self, value: &NormNumValue) -> Attempt<NormNumValue> {
        match value {
            NormNumValue::Nat(n) => Ok(NormNumValue::Nat(self.copy_nat(n)?)),
            NormNumValue::Int(i) => Ok(NormNumValue::Int(self.copy_int(i)?)),
            NormNumValue::Rat(r) => Ok(NormNumValue::Rat(self.copy_rat(r)?)),
            NormNumValue::Bool(b) => {
                self.tick(1)?;
                Ok(NormNumValue::Bool(*b))
            }
            NormNumValue::Prop(p) => {
                self.tick(1)?;
                Ok(NormNumValue::Prop(*p))
            }
        }
    }

    pub(crate) fn nat_add(&mut self, a: &BigNat, b: &BigNat) -> Attempt<BigNat> {
        let al = a.limbs_le().len();
        let bl = b.limbs_le().len();
        self.check_limbs(al.max(bl))?;
        self.tick(al.max(bl) as u64 + 1)?;
        let out = a.add(b);
        self.nat_width(&out)?;
        Ok(out)
    }

    pub(crate) fn nat_sub(&mut self, a: &BigNat, b: &BigNat) -> Attempt<BigNat> {
        let al = a.limbs_le().len();
        let bl = b.limbs_le().len();
        self.check_limbs(al.max(bl))?;
        self.tick(al.max(bl) as u64 + 1)?;
        let out = a.sub(b);
        self.nat_width(&out)?;
        Ok(out)
    }

    pub(crate) fn nat_mul(&mut self, a: &BigNat, b: &BigNat) -> Attempt<BigNat> {
        let al = a.limbs_le().len();
        let bl = b.limbs_le().len();
        self.check_limbs(al.max(bl))?;
        // Pre-flight exact lower bound on output limbs before allocating:
        // for nonzero a, b: bit_length(a * b) >= bit_length(a) + bit_length(b) - 1.
        if !a.is_zero() && !b.is_zero() {
            let min_bits = a
                .bit_length()
                .saturating_add(b.bit_length())
                .saturating_sub(1);
            let min_limbs = usize::try_from(min_bits.div_ceil(64)).unwrap_or(usize::MAX);
            if min_limbs > self.limits.max_limbs {
                return Err(Self::limit(
                    NormNumResource::Limbs,
                    self.limits.max_limbs,
                    min_limbs,
                ));
            }
        }
        let work = (al.max(1) as u64).saturating_mul(bl.max(1) as u64);
        self.tick(work)?;
        let out = a.mul(b);
        self.nat_width(&out)?;
        Ok(out)
    }

    pub(crate) fn nat_div(&mut self, a: &BigNat, b: &BigNat) -> Attempt<BigNat> {
        let al = a.limbs_le().len();
        let bl = b.limbs_le().len();
        self.check_limbs(al.max(bl))?;
        let work = (al.max(1) as u64).saturating_mul(bl.max(1) as u64);
        self.tick(work)?;
        let out = a.div(b);
        self.nat_width(&out)?;
        Ok(out)
    }

    pub(crate) fn nat_rem(&mut self, a: &BigNat, b: &BigNat) -> Attempt<BigNat> {
        let al = a.limbs_le().len();
        let bl = b.limbs_le().len();
        self.check_limbs(al.max(bl))?;
        let work = (al.max(1) as u64).saturating_mul(bl.max(1) as u64);
        self.tick(work)?;
        let out = a.rem(b);
        self.nat_width(&out)?;
        Ok(out)
    }

    pub(crate) fn nat_gcd(&mut self, a: &BigNat, b: &BigNat) -> Attempt<BigNat> {
        let al = a.limbs_le().len();
        let bl = b.limbs_le().len();
        self.check_limbs(al.max(bl))?;
        let work = (al.max(bl).max(1) as u64).saturating_mul(al.max(bl).max(1) as u64);
        self.tick(work)?;
        let out = a.gcd(b);
        self.nat_width(&out)?;
        Ok(out)
    }

    /// Metered binary exponentiation for `base ^ exp` (`0 ^ 0 = 1`), rejecting
    /// exponential limb blowups BEFORE allocating.
    pub(crate) fn nat_pow(&mut self, base: &BigNat, exp: &BigNat) -> Attempt<BigNat> {
        self.nat_width(base)?;
        self.nat_width(exp)?;
        if exp.is_zero() {
            self.tick(1)?;
            return Ok(BigNat::from_u64(1));
        }
        if base.is_zero() {
            self.tick(1)?;
            return Ok(BigNat::zero());
        }
        if *base == BigNat::from_u64(1) {
            self.tick(1)?;
            return Ok(BigNat::from_u64(1));
        }
        let max_bits = (self.limits.max_limbs as u64).saturating_mul(64);
        let Some(exp_u64) = exp.to_u64() else {
            return Err(NormNumInconclusive::ResourceLimit {
                resource: NormNumResource::Limbs,
                limit: self.limits.max_limbs as u64,
                observed: u64::MAX,
            });
        };
        // Exact lower bound on result bit length for base >= 2:
        // base >= 2^(bit_length - 1) => base^exp >= 2^((bit_length - 1) * exp),
        // which needs (bit_length - 1) * exp + 1 bits.
        let base_floor_bits = base.bit_length().saturating_sub(1).max(1);
        let lower_bits = base_floor_bits.saturating_mul(exp_u64).saturating_add(1);
        if lower_bits > max_bits {
            return Err(NormNumInconclusive::ResourceLimit {
                resource: NormNumResource::Limbs,
                limit: self.limits.max_limbs as u64,
                observed: lower_bits.div_ceil(64),
            });
        }
        let mut acc = BigNat::from_u64(1);
        let mut factor = self.copy_nat(base)?;
        let mut e = exp_u64;
        while e > 0 {
            if (e & 1) == 1 {
                acc = self.nat_mul(&acc, &factor)?;
            }
            e >>= 1;
            if e > 0 {
                factor = self.nat_mul(&factor, &factor)?;
            }
        }
        Ok(acc)
    }

    pub(crate) fn int_add(&mut self, a: &BigInt, b: &BigInt) -> Attempt<BigInt> {
        let al = a.magnitude().limbs_le().len();
        let bl = b.magnitude().limbs_le().len();
        self.check_limbs(al.max(bl))?;
        self.tick(al.max(bl) as u64 + 1)?;
        let out = a.add(b);
        self.int_width(&out)?;
        Ok(out)
    }

    pub(crate) fn int_sub(&mut self, a: &BigInt, b: &BigInt) -> Attempt<BigInt> {
        let al = a.magnitude().limbs_le().len();
        let bl = b.magnitude().limbs_le().len();
        self.check_limbs(al.max(bl))?;
        self.tick(al.max(bl) as u64 + 1)?;
        let out = a.sub(b);
        self.int_width(&out)?;
        Ok(out)
    }

    pub(crate) fn int_mul(&mut self, a: &BigInt, b: &BigInt) -> Attempt<BigInt> {
        let mag = self.nat_mul(a.magnitude(), b.magnitude())?;
        Ok(BigInt::from_sign_magnitude(
            a.is_negative() ^ b.is_negative(),
            mag,
        ))
    }

    pub(crate) fn int_tdiv_tmod(&mut self, a: &BigInt, b: &BigInt) -> Attempt<(BigInt, BigInt)> {
        let al = a.magnitude().limbs_le().len();
        let bl = b.magnitude().limbs_le().len();
        self.check_limbs(al.max(bl))?;
        let work = (al.max(1) as u64).saturating_mul(bl.max(1) as u64);
        self.tick(work)?;
        let (q, r) = a.div_rem(b);
        self.int_width(&q)?;
        self.int_width(&r)?;
        Ok((q, r))
    }

    pub(crate) fn int_ediv_emod(&mut self, a: &BigInt, b: &BigInt) -> Attempt<(BigInt, BigInt)> {
        let al = a.magnitude().limbs_le().len();
        let bl = b.magnitude().limbs_le().len();
        self.check_limbs(al.max(bl))?;
        let work = (al.max(1) as u64).saturating_mul(bl.max(1) as u64);
        self.tick(work)?;
        let (q, r) = a.ediv_rem(b);
        self.int_width(&q)?;
        self.int_width(&r)?;
        Ok((q, r))
    }

    /// Floored division toward `-∞` matching Lean 4 `Int.fdiv` / `Int.fmod`.
    pub(crate) fn int_fdiv_fmod(&mut self, a: &BigInt, b: &BigInt) -> Attempt<(BigInt, BigInt)> {
        if b.is_zero() {
            return Ok((BigInt::zero(), self.copy_int(a)?));
        }
        let (q, r) = self.int_tdiv_tmod(a, b)?;
        if !r.is_zero() && (a.is_negative() ^ b.is_negative()) {
            let one = BigInt::from_i64(1);
            let q = self.int_sub(&q, &one)?;
            let r = self.int_add(&r, b)?;
            Ok((q, r))
        } else {
            Ok((q, r))
        }
    }

    pub(crate) fn int_pow(&mut self, base: &BigInt, exp: &BigNat) -> Attempt<BigInt> {
        let mag = self.nat_pow(base.magnitude(), exp)?;
        let odd_exp = (exp.limbs_le().first().copied().unwrap_or(0) & 1) == 1;
        Ok(BigInt::from_sign_magnitude(
            base.is_negative() && odd_exp,
            mag,
        ))
    }
}

/// Evaluate a primitive unary step under `meter`.
pub(crate) fn eval_unary(
    op: NormNumUnaryOp,
    arg: &NormNumValue,
    meter: &mut Meter<'_>,
) -> Result<NormNumValue, Result<NormNumInconclusive, ()>> {
    match (op, arg) {
        (NormNumUnaryOp::NatSucc, NormNumValue::Nat(n)) => {
            let one = BigNat::from_u64(1);
            meter.nat_add(n, &one).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumUnaryOp::IntOfNat, NormNumValue::Nat(n)) => meter
            .copy_nat(n)
            .map(|m| NormNumValue::Int(BigInt::from_sign_magnitude(false, m)))
            .map_err(Ok),
        (NormNumUnaryOp::IntNegSucc, NormNumValue::Nat(n)) => {
            let one = BigNat::from_u64(1);
            meter
                .nat_add(n, &one)
                .map(|m| NormNumValue::Int(BigInt::from_sign_magnitude(true, m)))
                .map_err(Ok)
        }
        (NormNumUnaryOp::IntNeg, NormNumValue::Int(i)) => {
            meter.int_width(i).map_err(Ok)?;
            meter
                .tick(i.magnitude().limbs_le().len() as u64 + 1)
                .map_err(Ok)?;
            Ok(NormNumValue::Int(i.neg()))
        }
        (NormNumUnaryOp::IntNatAbs, NormNumValue::Int(i)) => meter
            .copy_nat(i.magnitude())
            .map(NormNumValue::Nat)
            .map_err(Ok),
        (NormNumUnaryOp::RatOfInt, NormNumValue::Int(i)) => meter
            .copy_int(i)
            .map(|v| NormNumValue::Rat(BigRat::from_int(v)))
            .map_err(Ok),
        (NormNumUnaryOp::RatNeg, NormNumValue::Rat(r)) => {
            r.neg(meter).map(NormNumValue::Rat).map_err(Ok)
        }
        (NormNumUnaryOp::RatInv, NormNumValue::Rat(r)) => {
            r.inv(meter).map(NormNumValue::Rat).map_err(Ok)
        }
        (NormNumUnaryOp::BoolNot, NormNumValue::Bool(b)) => {
            meter.tick(1).map_err(Ok)?;
            Ok(NormNumValue::Bool(!b))
        }
        (NormNumUnaryOp::PropNot, NormNumValue::Prop(p)) => {
            meter.tick(1).map_err(Ok)?;
            Ok(NormNumValue::Prop(!p))
        }
        _ => Err(Err(())),
    }
}

/// Evaluate a primitive binary step under `meter`.
pub(crate) fn eval_binary(
    op: NormNumBinaryOp,
    lhs: &NormNumValue,
    rhs: &NormNumValue,
    meter: &mut Meter<'_>,
) -> Result<NormNumValue, Result<NormNumInconclusive, ()>> {
    match (op, lhs, rhs) {
        (NormNumBinaryOp::NatAdd, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter.nat_add(a, b).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumBinaryOp::NatSub, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter.nat_sub(a, b).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumBinaryOp::NatMul, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter.nat_mul(a, b).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumBinaryOp::NatDiv, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter.nat_div(a, b).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumBinaryOp::NatMod, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter.nat_rem(a, b).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumBinaryOp::NatPow, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter.nat_pow(a, b).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumBinaryOp::NatGcd, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter.nat_gcd(a, b).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumBinaryOp::NatMin, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter
                .tick(a.limbs_le().len().max(b.limbs_le().len()) as u64 + 1)
                .map_err(Ok)?;
            let chosen = if a.ble(b) { a } else { b };
            meter.copy_nat(chosen).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumBinaryOp::NatMax, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter
                .tick(a.limbs_le().len().max(b.limbs_le().len()) as u64 + 1)
                .map_err(Ok)?;
            let chosen = if a.ble(b) { b } else { a };
            meter.copy_nat(chosen).map(NormNumValue::Nat).map_err(Ok)
        }
        (NormNumBinaryOp::NatBeq, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter
                .tick(a.limbs_le().len().max(b.limbs_le().len()) as u64 + 1)
                .map_err(Ok)?;
            Ok(NormNumValue::Bool(a.beq(b)))
        }
        (NormNumBinaryOp::NatBle, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter
                .tick(a.limbs_le().len().max(b.limbs_le().len()) as u64 + 1)
                .map_err(Ok)?;
            Ok(NormNumValue::Bool(a.ble(b)))
        }
        (NormNumBinaryOp::IntAdd, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            meter.int_add(a, b).map(NormNumValue::Int).map_err(Ok)
        }
        (NormNumBinaryOp::IntSub, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            meter.int_sub(a, b).map(NormNumValue::Int).map_err(Ok)
        }
        (NormNumBinaryOp::IntMul, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            meter.int_mul(a, b).map(NormNumValue::Int).map_err(Ok)
        }
        (NormNumBinaryOp::IntTdiv, NormNumValue::Int(a), NormNumValue::Int(b)) => meter
            .int_tdiv_tmod(a, b)
            .map(|(q, _)| NormNumValue::Int(q))
            .map_err(Ok),
        (NormNumBinaryOp::IntTmod, NormNumValue::Int(a), NormNumValue::Int(b)) => meter
            .int_tdiv_tmod(a, b)
            .map(|(_, r)| NormNumValue::Int(r))
            .map_err(Ok),
        (NormNumBinaryOp::IntEdiv, NormNumValue::Int(a), NormNumValue::Int(b)) => meter
            .int_ediv_emod(a, b)
            .map(|(q, _)| NormNumValue::Int(q))
            .map_err(Ok),
        (NormNumBinaryOp::IntEmod, NormNumValue::Int(a), NormNumValue::Int(b)) => meter
            .int_ediv_emod(a, b)
            .map(|(_, r)| NormNumValue::Int(r))
            .map_err(Ok),
        (NormNumBinaryOp::IntFdiv, NormNumValue::Int(a), NormNumValue::Int(b)) => meter
            .int_fdiv_fmod(a, b)
            .map(|(q, _)| NormNumValue::Int(q))
            .map_err(Ok),
        (NormNumBinaryOp::IntFmod, NormNumValue::Int(a), NormNumValue::Int(b)) => meter
            .int_fdiv_fmod(a, b)
            .map(|(_, r)| NormNumValue::Int(r))
            .map_err(Ok),
        (NormNumBinaryOp::IntPow, NormNumValue::Int(a), NormNumValue::Nat(b)) => {
            meter.int_pow(a, b).map(NormNumValue::Int).map_err(Ok)
        }
        (NormNumBinaryOp::IntGcd, NormNumValue::Int(a), NormNumValue::Int(b)) => meter
            .nat_gcd(a.magnitude(), b.magnitude())
            .map(NormNumValue::Nat)
            .map_err(Ok),
        (NormNumBinaryOp::IntBeq, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            meter
                .tick(
                    a.magnitude()
                        .limbs_le()
                        .len()
                        .max(b.magnitude().limbs_le().len()) as u64
                        + 1,
                )
                .map_err(Ok)?;
            Ok(NormNumValue::Bool(a.beq(b)))
        }
        (NormNumBinaryOp::IntBle, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            meter
                .tick(
                    a.magnitude()
                        .limbs_le()
                        .len()
                        .max(b.magnitude().limbs_le().len()) as u64
                        + 1,
                )
                .map_err(Ok)?;
            Ok(NormNumValue::Bool(a.ble(b)))
        }
        (NormNumBinaryOp::RatDivInt, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            let a = meter.copy_int(a).map_err(Ok)?;
            let b = meter.copy_int(b).map_err(Ok)?;
            BigRat::from_int_pair(a, b, meter)
                .map(NormNumValue::Rat)
                .map_err(Ok)
        }
        (NormNumBinaryOp::RatAdd, NormNumValue::Rat(a), NormNumValue::Rat(b)) => a
            .add_sub(b, false, meter)
            .map(NormNumValue::Rat)
            .map_err(Ok),
        (NormNumBinaryOp::RatSub, NormNumValue::Rat(a), NormNumValue::Rat(b)) => {
            a.add_sub(b, true, meter).map(NormNumValue::Rat).map_err(Ok)
        }
        (NormNumBinaryOp::RatMul, NormNumValue::Rat(a), NormNumValue::Rat(b)) => {
            a.mul(b, meter).map(NormNumValue::Rat).map_err(Ok)
        }
        (NormNumBinaryOp::RatDiv, NormNumValue::Rat(a), NormNumValue::Rat(b)) => {
            a.div(b, meter).map(NormNumValue::Rat).map_err(Ok)
        }
        (NormNumBinaryOp::RatPowNat, NormNumValue::Rat(a), NormNumValue::Nat(b)) => {
            a.pow_nat(b, meter).map(NormNumValue::Rat).map_err(Ok)
        }
        (NormNumBinaryOp::RatPowInt, NormNumValue::Rat(a), NormNumValue::Int(b)) => {
            a.pow_int(b, meter).map(NormNumValue::Rat).map_err(Ok)
        }
        (NormNumBinaryOp::BoolAnd, NormNumValue::Bool(a), NormNumValue::Bool(b)) => {
            meter.tick(1).map_err(Ok)?;
            Ok(NormNumValue::Bool(*a && *b))
        }
        (NormNumBinaryOp::BoolOr, NormNumValue::Bool(a), NormNumValue::Bool(b)) => {
            meter.tick(1).map_err(Ok)?;
            Ok(NormNumValue::Bool(*a || *b))
        }
        (NormNumBinaryOp::BoolBeq, NormNumValue::Bool(a), NormNumValue::Bool(b)) => {
            meter.tick(1).map_err(Ok)?;
            Ok(NormNumValue::Bool(*a == *b))
        }
        _ => Err(Err(())),
    }
}

/// Evaluate a primitive relation step under `meter`.
pub(crate) fn eval_rel(
    op: NormNumRelOp,
    lhs: &NormNumValue,
    rhs: &NormNumValue,
    meter: &mut Meter<'_>,
) -> Result<NormNumValue, Result<NormNumInconclusive, ()>> {
    match (op, lhs, rhs) {
        (NormNumRelOp::NatEq, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter
                .tick(a.limbs_le().len().max(b.limbs_le().len()) as u64 + 1)
                .map_err(Ok)?;
            Ok(NormNumValue::Prop(a.beq(b)))
        }
        (NormNumRelOp::NatNe, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter
                .tick(a.limbs_le().len().max(b.limbs_le().len()) as u64 + 1)
                .map_err(Ok)?;
            Ok(NormNumValue::Prop(!a.beq(b)))
        }
        (NormNumRelOp::NatLe, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter
                .tick(a.limbs_le().len().max(b.limbs_le().len()) as u64 + 1)
                .map_err(Ok)?;
            Ok(NormNumValue::Prop(a.ble(b)))
        }
        (NormNumRelOp::NatLt, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            meter
                .tick(a.limbs_le().len().max(b.limbs_le().len()) as u64 + 1)
                .map_err(Ok)?;
            Ok(NormNumValue::Prop(a.ble(b) && !a.beq(b)))
        }
        (NormNumRelOp::NatDvd, NormNumValue::Nat(a), NormNumValue::Nat(b)) => {
            // `a ∣ b` in Nat: `∃ k, b = a * k`, so `0 ∣ b ↔ b = 0`, else `b % a == 0`.
            if a.is_zero() {
                meter.tick(1).map_err(Ok)?;
                Ok(NormNumValue::Prop(b.is_zero()))
            } else {
                let rem = meter.nat_rem(b, a).map_err(Ok)?;
                Ok(NormNumValue::Prop(rem.is_zero()))
            }
        }
        (NormNumRelOp::IntEq, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            meter
                .tick(
                    a.magnitude()
                        .limbs_le()
                        .len()
                        .max(b.magnitude().limbs_le().len()) as u64
                        + 1,
                )
                .map_err(Ok)?;
            Ok(NormNumValue::Prop(a.beq(b)))
        }
        (NormNumRelOp::IntNe, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            meter
                .tick(
                    a.magnitude()
                        .limbs_le()
                        .len()
                        .max(b.magnitude().limbs_le().len()) as u64
                        + 1,
                )
                .map_err(Ok)?;
            Ok(NormNumValue::Prop(!a.beq(b)))
        }
        (NormNumRelOp::IntLe, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            meter
                .tick(
                    a.magnitude()
                        .limbs_le()
                        .len()
                        .max(b.magnitude().limbs_le().len()) as u64
                        + 1,
                )
                .map_err(Ok)?;
            Ok(NormNumValue::Prop(a.ble(b)))
        }
        (NormNumRelOp::IntLt, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            meter
                .tick(
                    a.magnitude()
                        .limbs_le()
                        .len()
                        .max(b.magnitude().limbs_le().len()) as u64
                        + 1,
                )
                .map_err(Ok)?;
            Ok(NormNumValue::Prop(a.ble(b) && !a.beq(b)))
        }
        (NormNumRelOp::IntDvd, NormNumValue::Int(a), NormNumValue::Int(b)) => {
            if a.is_zero() {
                meter.tick(1).map_err(Ok)?;
                Ok(NormNumValue::Prop(b.is_zero()))
            } else {
                let (_, rem) = meter.int_tdiv_tmod(b, a).map_err(Ok)?;
                Ok(NormNumValue::Prop(rem.is_zero()))
            }
        }
        (NormNumRelOp::RatEq, NormNumValue::Rat(a), NormNumValue::Rat(b)) => {
            let ord = a.cmp_metered(b, meter).map_err(Ok)?;
            Ok(NormNumValue::Prop(ord == Ordering::Equal))
        }
        (NormNumRelOp::RatNe, NormNumValue::Rat(a), NormNumValue::Rat(b)) => {
            let ord = a.cmp_metered(b, meter).map_err(Ok)?;
            Ok(NormNumValue::Prop(ord != Ordering::Equal))
        }
        (NormNumRelOp::RatLe, NormNumValue::Rat(a), NormNumValue::Rat(b)) => {
            let ord = a.cmp_metered(b, meter).map_err(Ok)?;
            Ok(NormNumValue::Prop(ord != Ordering::Greater))
        }
        (NormNumRelOp::RatLt, NormNumValue::Rat(a), NormNumValue::Rat(b)) => {
            let ord = a.cmp_metered(b, meter).map_err(Ok)?;
            Ok(NormNumValue::Prop(ord == Ordering::Less))
        }
        (NormNumRelOp::BoolEq, NormNumValue::Bool(a), NormNumValue::Bool(b)) => {
            meter.tick(1).map_err(Ok)?;
            Ok(NormNumValue::Prop(*a == *b))
        }
        (NormNumRelOp::BoolNe, NormNumValue::Bool(a), NormNumValue::Bool(b)) => {
            meter.tick(1).map_err(Ok)?;
            Ok(NormNumValue::Prop(*a != *b))
        }
        _ => Err(Err(())),
    }
}

/// Evaluate a Lean `Expr` with the native `norm_num` core, emitting a verified
/// [`NormNumCertificate`] and (when representable in `Init.Prelude`) a kernel
/// proof term candidate.
pub fn evaluate(expr: &Expr, limits: NormNumLimits) -> NormNumEvalOutcome {
    let mut never_cancel = || false;
    evaluate_with_cancel(expr, limits, &mut never_cancel)
}

/// Like [`evaluate`], with cooperative cancellation checked on every metered step.
pub fn evaluate_with_cancel(
    expr: &Expr,
    limits: NormNumLimits,
    cancelled: &mut dyn FnMut() -> bool,
) -> NormNumEvalOutcome {
    let mut meter = Meter {
        limits,
        used: 0,
        bytes: 0,
        cancelled,
    };
    let input = match parse_expr(expr, &mut meter) {
        Ok(term) => term,
        Err(ParseError::Unsupported(reason)) => return NormNumEvalOutcome::Unsupported(reason),
        Err(ParseError::Inconclusive(reason)) => return NormNumEvalOutcome::Inconclusive(reason),
    };
    match evaluate_term_with_meter(&input, expr, &mut meter) {
        Ok(report) => NormNumEvalOutcome::Normalized(Box::new(report)),
        Err(EvalError::Unsupported(reason)) => NormNumEvalOutcome::Unsupported(reason),
        Err(EvalError::Inconclusive(reason)) => NormNumEvalOutcome::Inconclusive(reason),
    }
}

/// Evaluate a pre-parsed [`NormNumTerm`] directly, producing a canonical
/// [`NormNumCertificate`] and normalized value.
pub fn evaluate_term(term: &NormNumTerm, limits: NormNumLimits) -> NormNumEvalOutcome {
    let mut never_cancel = || false;
    let mut meter = Meter {
        limits,
        used: 0,
        bytes: 0,
        cancelled: &mut never_cancel,
    };
    let synthetic_expr = term_to_expr(term);
    match evaluate_term_with_meter(term, &synthetic_expr, &mut meter) {
        Ok(report) => NormNumEvalOutcome::Normalized(Box::new(report)),
        Err(EvalError::Unsupported(reason)) => NormNumEvalOutcome::Unsupported(reason),
        Err(EvalError::Inconclusive(reason)) => NormNumEvalOutcome::Inconclusive(reason),
    }
}

/// Normalize a Lean `Expr` into [`NormNumOutcome`]. Only returns
/// [`NormNumOutcome::Normalized`] when a concrete Lean proof term was synthesized
/// (for value normalization `expr = result`, or for a provable `Prop` goal).
pub fn normalize(expr: &Expr, limits: NormNumLimits) -> NormNumOutcome {
    match evaluate(expr, limits) {
        NormNumEvalOutcome::Normalized(report) => match report.proof {
            Some(proof) => NormNumOutcome::Normalized {
                result: report.result_expr,
                proof,
            },
            None => NormNumOutcome::Unsupported,
        },
        NormNumEvalOutcome::Unsupported(_) => NormNumOutcome::Unsupported,
        NormNumEvalOutcome::Inconclusive(_) => NormNumOutcome::Inconclusive,
    }
}

enum ParseError {
    Unsupported(NormNumRefusal),
    Inconclusive(NormNumInconclusive),
}

enum EvalError {
    Unsupported(NormNumRefusal),
    Inconclusive(NormNumInconclusive),
}

impl From<NormNumInconclusive> for ParseError {
    fn from(value: NormNumInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

impl From<NormNumInconclusive> for EvalError {
    fn from(value: NormNumInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

fn evaluate_term_with_meter(
    input: &NormNumTerm,
    original_expr: &Expr,
    meter: &mut Meter<'_>,
) -> Result<NormNumReport, EvalError> {
    enum Work<'a> {
        Visit(&'a NormNumTerm, usize),
        EmitUnary(NormNumUnaryOp),
        EmitBinary(NormNumBinaryOp),
        EmitRel(NormNumRelOp),
    }

    let mut work = vec![Work::Visit(input, 0)];
    let mut steps: Vec<NormNumStep> = Vec::new();
    let mut value_stack: Vec<(u32, NormNumValue)> = Vec::new();

    while let Some(item) = work.pop() {
        match item {
            Work::Visit(term, depth) => {
                meter.check_depth(depth)?;
                meter.check_nodes(steps.len() + 1)?;
                match term {
                    NormNumTerm::NatLit(n) => {
                        let copied = meter.copy_nat(n)?;
                        let idx = step_index(&steps, meter)?;
                        meter.reserve(&mut steps, 1)?;
                        steps.push(NormNumStep::NatLit {
                            value: copied.clone(),
                        });
                        value_stack.push((idx, NormNumValue::Nat(copied)));
                    }
                    NormNumTerm::IntLit(i) => {
                        let copied = meter.copy_int(i)?;
                        let idx = step_index(&steps, meter)?;
                        meter.reserve(&mut steps, 1)?;
                        steps.push(NormNumStep::IntLit {
                            value: copied.clone(),
                        });
                        value_stack.push((idx, NormNumValue::Int(copied)));
                    }
                    NormNumTerm::RatLit(r) => {
                        let copied = meter.copy_rat(r)?;
                        let idx = step_index(&steps, meter)?;
                        meter.reserve(&mut steps, 1)?;
                        steps.push(NormNumStep::RatLit {
                            value: copied.clone(),
                        });
                        value_stack.push((idx, NormNumValue::Rat(copied)));
                    }
                    NormNumTerm::BoolLit(b) => {
                        let idx = step_index(&steps, meter)?;
                        meter.reserve(&mut steps, 1)?;
                        steps.push(NormNumStep::BoolLit { value: *b });
                        value_stack.push((idx, NormNumValue::Bool(*b)));
                    }
                    NormNumTerm::Unary { op, arg } => {
                        work.push(Work::EmitUnary(*op));
                        work.push(Work::Visit(arg, depth + 1));
                    }
                    NormNumTerm::Binary { op, lhs, rhs } => {
                        work.push(Work::EmitBinary(*op));
                        // Push rhs first so lhs evaluates first (left-to-right postorder).
                        work.push(Work::Visit(rhs, depth + 1));
                        work.push(Work::Visit(lhs, depth + 1));
                    }
                    NormNumTerm::Rel { op, lhs, rhs } => {
                        work.push(Work::EmitRel(*op));
                        work.push(Work::Visit(rhs, depth + 1));
                        work.push(Work::Visit(lhs, depth + 1));
                    }
                }
            }
            Work::EmitUnary(op) => {
                let (arg_id, arg_val) = value_stack
                    .pop()
                    .expect("unary postorder invariant guarantees one operand");
                let result = match eval_unary(op, &arg_val, meter) {
                    Ok(v) => v,
                    Err(Ok(inc)) => return Err(EvalError::Inconclusive(inc)),
                    Err(Err(())) => {
                        return Err(EvalError::Unsupported(NormNumRefusal::UnsupportedDomain(
                            name(&["norm_num", "unary"]),
                        )));
                    }
                };
                let idx = step_index(&steps, meter)?;
                let stored = meter.copy_value(&result)?;
                meter.reserve(&mut steps, 1)?;
                steps.push(NormNumStep::Unary {
                    op,
                    arg: arg_id,
                    result: stored,
                });
                value_stack.push((idx, result));
            }
            Work::EmitBinary(op) => {
                let (rhs_id, rhs_val) = value_stack
                    .pop()
                    .expect("binary postorder invariant guarantees rhs operand");
                let (lhs_id, lhs_val) = value_stack
                    .pop()
                    .expect("binary postorder invariant guarantees lhs operand");
                let result = match eval_binary(op, &lhs_val, &rhs_val, meter) {
                    Ok(v) => v,
                    Err(Ok(inc)) => return Err(EvalError::Inconclusive(inc)),
                    Err(Err(())) => {
                        return Err(EvalError::Unsupported(NormNumRefusal::UnsupportedDomain(
                            name(&["norm_num", "binary"]),
                        )));
                    }
                };
                let idx = step_index(&steps, meter)?;
                let stored = meter.copy_value(&result)?;
                meter.reserve(&mut steps, 1)?;
                steps.push(NormNumStep::Binary {
                    op,
                    lhs: lhs_id,
                    rhs: rhs_id,
                    result: stored,
                });
                value_stack.push((idx, result));
            }
            Work::EmitRel(op) => {
                let (rhs_id, rhs_val) = value_stack
                    .pop()
                    .expect("relation postorder invariant guarantees rhs operand");
                let (lhs_id, lhs_val) = value_stack
                    .pop()
                    .expect("relation postorder invariant guarantees lhs operand");
                let result = match eval_rel(op, &lhs_val, &rhs_val, meter) {
                    Ok(v) => v,
                    Err(Ok(inc)) => return Err(EvalError::Inconclusive(inc)),
                    Err(Err(())) => {
                        return Err(EvalError::Unsupported(NormNumRefusal::UnsupportedDomain(
                            name(&["norm_num", "rel"]),
                        )));
                    }
                };
                let idx = step_index(&steps, meter)?;
                let stored = meter.copy_value(&result)?;
                meter.reserve(&mut steps, 1)?;
                steps.push(NormNumStep::Rel {
                    op,
                    lhs: lhs_id,
                    rhs: rhs_id,
                    result: stored,
                });
                value_stack.push((idx, result));
            }
        }
    }

    let (conclusion, value) = value_stack
        .pop()
        .expect("non-empty term produces exactly one root value");
    let result_expr = value.to_expr();
    let proof = synthesize_proof(original_expr, input, &value);
    let certificate = NormNumCertificate {
        version: NORM_NUM_CERTIFICATE_VERSION,
        root_input: input.clone(),
        steps,
        conclusion,
    };

    Ok(NormNumReport {
        input: input.clone(),
        value,
        result_expr,
        proof,
        certificate,
        steps_used: meter.used,
    })
}

fn step_index(steps: &[NormNumStep], meter: &mut Meter<'_>) -> Attempt<u32> {
    let idx = steps.len();
    meter.check_nodes(idx + 1)?;
    u32::try_from(idx).map_err(|_| Meter::limit(NormNumResource::Nodes, u32::MAX as usize, idx))
}

// ---------------------------------------------------------------------------
// Lean Expr recognition (iterative / depth-bounded)
// ---------------------------------------------------------------------------

fn unwrap_mdata(mut expr: &Expr) -> &Expr {
    while let ExprNode::MData { expr: inner, .. } = expr.node() {
        expr = inner;
    }
    expr
}

fn unwind_app(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    let mut cur = unwrap_mdata(expr);
    while let ExprNode::App { f, a } = cur.node() {
        args.push(unwrap_mdata(a));
        cur = unwrap_mdata(f);
    }
    args.reverse();
    (cur, args)
}

fn recognize_domain(ty: &Expr) -> Option<NormNumDomain> {
    match unwrap_mdata(ty).node() {
        ExprNode::Const { name, .. } => match name.to_display_string().as_str() {
            "Nat" => Some(NormNumDomain::Nat),
            "Int" => Some(NormNumDomain::Int),
            "Rat" => Some(NormNumDomain::Rat),
            "Bool" => Some(NormNumDomain::Bool),
            _ => None,
        },
        _ => None,
    }
}

fn nat_lit_to_bignat(lit: &NatLit, meter: &mut Meter<'_>) -> Attempt<BigNat> {
    let limbs = lit.limbs_le();
    meter.check_limbs(limbs.len())?;
    meter.tick(limbs.len() as u64 + 1)?;
    Ok(BigNat::from_limbs_le(limbs.to_vec()))
}

enum ParseFrame<'a> {
    Enter(&'a Expr, usize),
    BuildUnary(NormNumUnaryOp),
    BuildBinary(NormNumBinaryOp),
    BuildRel(NormNumRelOp),
    BuildOfNat(NormNumDomain),
}

fn push_binary<'a>(
    stack: &mut Vec<ParseFrame<'a>>,
    op: NormNumBinaryOp,
    lhs: &'a Expr,
    rhs: &'a Expr,
    depth: usize,
) {
    stack.push(ParseFrame::BuildBinary(op));
    stack.push(ParseFrame::Enter(rhs, depth + 1));
    stack.push(ParseFrame::Enter(lhs, depth + 1));
}

fn push_rel<'a>(
    stack: &mut Vec<ParseFrame<'a>>,
    op: NormNumRelOp,
    lhs: &'a Expr,
    rhs: &'a Expr,
    depth: usize,
) {
    stack.push(ParseFrame::BuildRel(op));
    stack.push(ParseFrame::Enter(rhs, depth + 1));
    stack.push(ParseFrame::Enter(lhs, depth + 1));
}

fn parse_expr(root: &Expr, meter: &mut Meter<'_>) -> Result<NormNumTerm, ParseError> {
    let mut stack = vec![ParseFrame::Enter(root, 0)];
    let mut out: Vec<NormNumTerm> = Vec::new();
    let mut visited = 0usize;

    while let Some(frame) = stack.pop() {
        match frame {
            ParseFrame::Enter(expr, depth) => {
                visited += 1;
                meter.check_depth(depth)?;
                meter.check_nodes(visited)?;
                let expr = unwrap_mdata(expr);
                match expr.node() {
                    ExprNode::Lit {
                        literal: Literal::Nat(n),
                    } => {
                        let val = nat_lit_to_bignat(n, meter)?;
                        out.push(NormNumTerm::NatLit(val));
                    }
                    ExprNode::Lit {
                        literal: Literal::Str(_),
                    } => {
                        return Err(ParseError::Unsupported(NormNumRefusal::NonNumericSyntax));
                    }
                    ExprNode::BVar { .. } | ExprNode::FVar { .. } | ExprNode::MVar { .. } => {
                        return Err(ParseError::Unsupported(NormNumRefusal::NonGroundTerm));
                    }
                    ExprNode::Sort { .. }
                    | ExprNode::Lam { .. }
                    | ExprNode::ForallE { .. }
                    | ExprNode::LetE { .. }
                    | ExprNode::Proj { .. } => {
                        return Err(ParseError::Unsupported(NormNumRefusal::NonNumericSyntax));
                    }
                    ExprNode::MData { .. } => unreachable!("unwrapped above"),
                    ExprNode::Const { name, .. } => match name.to_display_string().as_str() {
                        "Nat.zero" => out.push(NormNumTerm::NatLit(BigNat::zero())),
                        "Bool.true" => out.push(NormNumTerm::BoolLit(true)),
                        "Bool.false" => out.push(NormNumTerm::BoolLit(false)),
                        _ => {
                            return Err(ParseError::Unsupported(
                                NormNumRefusal::UnsupportedConstant(name.clone()),
                            ));
                        }
                    },
                    ExprNode::App { .. } => {
                        let (head, args) = unwind_app(expr);
                        let ExprNode::Const {
                            name: head_name,
                            levels: head_levels,
                        } = head.node()
                        else {
                            return Err(ParseError::Unsupported(NormNumRefusal::NonNumericSyntax));
                        };
                        let head_str = head_name.to_display_string();
                        match (head_str.as_str(), args.as_slice()) {
                            // Direct unary operations
                            ("Nat.succ", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::NatSucc));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Int.ofNat", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::IntOfNat));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Int.negSucc", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::IntNegSucc));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Int.neg", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::IntNeg));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Int.natAbs", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::IntNatAbs));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Rat.ofInt", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::RatOfInt));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Rat.neg", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::RatNeg));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Rat.inv", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::RatInv));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Bool.not", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::BoolNot));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Not", [a]) => {
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::PropNot));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }

                            // Direct binary operations
                            ("Nat.add", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatAdd, a, b, depth);
                            }
                            ("Nat.sub", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatSub, a, b, depth);
                            }
                            ("Nat.mul", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatMul, a, b, depth);
                            }
                            ("Nat.div", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatDiv, a, b, depth);
                            }
                            ("Nat.mod", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatMod, a, b, depth);
                            }
                            ("Nat.pow", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatPow, a, b, depth);
                            }
                            ("Nat.gcd", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatGcd, a, b, depth);
                            }
                            ("Nat.min", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatMin, a, b, depth);
                            }
                            ("Nat.max", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatMax, a, b, depth);
                            }
                            ("Nat.beq", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatBeq, a, b, depth);
                            }
                            ("Nat.ble", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::NatBle, a, b, depth);
                            }
                            ("Int.add", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntAdd, a, b, depth);
                            }
                            ("Int.sub", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntSub, a, b, depth);
                            }
                            ("Int.mul", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntMul, a, b, depth);
                            }
                            ("Int.tdiv", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntTdiv, a, b, depth);
                            }
                            ("Int.tmod", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntTmod, a, b, depth);
                            }
                            ("Int.ediv", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntEdiv, a, b, depth);
                            }
                            ("Int.emod", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntEmod, a, b, depth);
                            }
                            ("Int.fdiv", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntFdiv, a, b, depth);
                            }
                            ("Int.fmod", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntFmod, a, b, depth);
                            }
                            ("Int.pow", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntPow, a, b, depth);
                            }
                            ("Int.gcd", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntGcd, a, b, depth);
                            }
                            ("Int.beq", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntBeq, a, b, depth);
                            }
                            ("Int.ble", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::IntBle, a, b, depth);
                            }
                            ("Rat.divInt", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::RatDivInt, a, b, depth);
                            }
                            ("Rat.add", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::RatAdd, a, b, depth);
                            }
                            ("Rat.sub", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::RatSub, a, b, depth);
                            }
                            ("Rat.mul", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::RatMul, a, b, depth);
                            }
                            ("Rat.div", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::RatDiv, a, b, depth);
                            }
                            ("Rat.pow", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::RatPowNat, a, b, depth);
                            }
                            ("Rat.zpow", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::RatPowInt, a, b, depth);
                            }
                            ("Bool.and", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::BoolAnd, a, b, depth);
                            }
                            ("Bool.or", [a, b]) => {
                                push_binary(&mut stack, NormNumBinaryOp::BoolOr, a, b, depth);
                            }

                            // Direct relations
                            ("Nat.le", [a, b]) => {
                                push_rel(&mut stack, NormNumRelOp::NatLe, a, b, depth);
                            }
                            ("Nat.lt", [a, b]) => {
                                push_rel(&mut stack, NormNumRelOp::NatLt, a, b, depth);
                            }
                            ("Int.le", [a, b]) => {
                                push_rel(&mut stack, NormNumRelOp::IntLe, a, b, depth);
                            }
                            ("Int.lt", [a, b]) => {
                                push_rel(&mut stack, NormNumRelOp::IntLt, a, b, depth);
                            }
                            ("Rat.le", [a, b]) => {
                                push_rel(&mut stack, NormNumRelOp::RatLe, a, b, depth);
                            }
                            ("Rat.lt", [a, b]) => {
                                push_rel(&mut stack, NormNumRelOp::RatLt, a, b, depth);
                            }

                            // Typeclass-dispatched numerals and operators (require canonical Lean 4 instances)
                            ("OfNat.ofNat", [ty, lit, inst]) => {
                                let Some(domain) = recognize_domain(ty) else {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                    ));
                                };
                                if !matches!(
                                    domain,
                                    NormNumDomain::Nat | NormNumDomain::Int | NormNumDomain::Rat
                                ) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                    ));
                                }
                                if !is_canonical_of_nat_instance(domain, lit, inst) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                stack.push(ParseFrame::BuildOfNat(domain));
                                stack.push(ParseFrame::Enter(lit, depth + 1));
                            }
                            ("Neg.neg", [ty, inst, a]) => {
                                let op = match recognize_domain(ty) {
                                    Some(NormNumDomain::Int) => {
                                        if !is_const_named(inst, "Int.instNegInt") {
                                            return Err(ParseError::Unsupported(
                                                NormNumRefusal::UnsupportedInstance(
                                                    head_name.clone(),
                                                ),
                                            ));
                                        }
                                        NormNumUnaryOp::IntNeg
                                    }
                                    Some(NormNumDomain::Rat) => {
                                        if !is_const_named(inst, "Rat.instNeg") {
                                            return Err(ParseError::Unsupported(
                                                NormNumRefusal::UnsupportedInstance(
                                                    head_name.clone(),
                                                ),
                                            ));
                                        }
                                        NormNumUnaryOp::RatNeg
                                    }
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                stack.push(ParseFrame::BuildUnary(op));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("Inv.inv", [ty, inst, a]) => {
                                if recognize_domain(ty) != Some(NormNumDomain::Rat) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                    ));
                                }
                                if !is_const_named(inst, "Rat.instInv") {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                stack.push(ParseFrame::BuildUnary(NormNumUnaryOp::RatInv));
                                stack.push(ParseFrame::Enter(a, depth + 1));
                            }
                            ("HAdd.hAdd", [t1, t2, t3, inst, a, b]) => {
                                let d = same_domain(t1, t2, t3, head_name)?;
                                let (op, expected_inner) = match d {
                                    NormNumDomain::Nat => (NormNumBinaryOp::NatAdd, "instAddNat"),
                                    NormNumDomain::Int => (NormNumBinaryOp::IntAdd, "Int.instAdd"),
                                    NormNumDomain::Rat => (NormNumBinaryOp::RatAdd, "Rat.instAdd"),
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_canonical_hbin_instance(inst, "instHAdd", d, expected_inner)
                                {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_binary(&mut stack, op, a, b, depth);
                            }
                            ("HSub.hSub", [t1, t2, t3, inst, a, b]) => {
                                let d = same_domain(t1, t2, t3, head_name)?;
                                let (op, expected_inner) = match d {
                                    NormNumDomain::Nat => (NormNumBinaryOp::NatSub, "instSubNat"),
                                    NormNumDomain::Int => (NormNumBinaryOp::IntSub, "Int.instSub"),
                                    NormNumDomain::Rat => (NormNumBinaryOp::RatSub, "Rat.instSub"),
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_canonical_hbin_instance(inst, "instHSub", d, expected_inner)
                                {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_binary(&mut stack, op, a, b, depth);
                            }
                            ("HMul.hMul", [t1, t2, t3, inst, a, b]) => {
                                let d = same_domain(t1, t2, t3, head_name)?;
                                let (op, expected_inner) = match d {
                                    NormNumDomain::Nat => (NormNumBinaryOp::NatMul, "instMulNat"),
                                    NormNumDomain::Int => (NormNumBinaryOp::IntMul, "Int.instMul"),
                                    NormNumDomain::Rat => (NormNumBinaryOp::RatMul, "Rat.instMul"),
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_canonical_hbin_instance(inst, "instHMul", d, expected_inner)
                                {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_binary(&mut stack, op, a, b, depth);
                            }
                            ("HDiv.hDiv", [t1, t2, t3, inst, a, b]) => {
                                let d = same_domain(t1, t2, t3, head_name)?;
                                let (op, expected_inner) = match d {
                                    NormNumDomain::Nat => (NormNumBinaryOp::NatDiv, "Nat.instDiv"),
                                    // Verified live on pinned Lean v4.32.0: `Int` `/` is `Int.ediv`.
                                    NormNumDomain::Int => (NormNumBinaryOp::IntEdiv, "Int.instDiv"),
                                    NormNumDomain::Rat => (NormNumBinaryOp::RatDiv, "Rat.instDiv"),
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_canonical_hbin_instance(inst, "instHDiv", d, expected_inner)
                                {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_binary(&mut stack, op, a, b, depth);
                            }
                            ("HMod.hMod", [t1, t2, t3, inst, a, b]) => {
                                let d = same_domain(t1, t2, t3, head_name)?;
                                let (op, expected_inner) = match d {
                                    NormNumDomain::Nat => (NormNumBinaryOp::NatMod, "Nat.instMod"),
                                    // Verified live on pinned Lean v4.32.0: `Int` `%` is `Int.emod`.
                                    NormNumDomain::Int => (NormNumBinaryOp::IntEmod, "Int.instMod"),
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_canonical_hbin_instance(inst, "instHMod", d, expected_inner)
                                {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_binary(&mut stack, op, a, b, depth);
                            }
                            ("HPow.hPow", [base_ty, exp_ty, out_ty, inst, a, b]) => {
                                let bd = recognize_domain(base_ty);
                                let ed = recognize_domain(exp_ty);
                                let od = recognize_domain(out_ty);
                                if bd != od {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                    ));
                                }
                                let (op, b_dom, e_dom) = match (bd, ed) {
                                    (Some(NormNumDomain::Nat), Some(NormNumDomain::Nat)) => (
                                        NormNumBinaryOp::NatPow,
                                        NormNumDomain::Nat,
                                        NormNumDomain::Nat,
                                    ),
                                    (Some(NormNumDomain::Int), Some(NormNumDomain::Nat)) => (
                                        NormNumBinaryOp::IntPow,
                                        NormNumDomain::Int,
                                        NormNumDomain::Nat,
                                    ),
                                    (Some(NormNumDomain::Rat), Some(NormNumDomain::Nat)) => (
                                        NormNumBinaryOp::RatPowNat,
                                        NormNumDomain::Rat,
                                        NormNumDomain::Nat,
                                    ),
                                    (Some(NormNumDomain::Rat), Some(NormNumDomain::Int)) => (
                                        NormNumBinaryOp::RatPowInt,
                                        NormNumDomain::Rat,
                                        NormNumDomain::Int,
                                    ),
                                    (
                                        Some(NormNumDomain::Nat | NormNumDomain::Int),
                                        Some(NormNumDomain::Int),
                                    ) => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedExponentDomain,
                                        ));
                                    }
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_canonical_hpow_instance(inst, b_dom, e_dom) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_binary(&mut stack, op, a, b, depth);
                            }
                            ("BEq.beq", [ty, inst, a, b]) => {
                                let Some(d) = recognize_domain(ty) else {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                    ));
                                };
                                let op = match d {
                                    NormNumDomain::Nat => NormNumBinaryOp::NatBeq,
                                    NormNumDomain::Int => NormNumBinaryOp::IntBeq,
                                    NormNumDomain::Bool => NormNumBinaryOp::BoolBeq,
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_canonical_beq_instance(inst, d) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_binary(&mut stack, op, a, b, depth);
                            }
                            ("Eq", [ty, a, b]) => {
                                if head_levels.as_slice() != [level_one()] {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                    ));
                                }
                                let op = match recognize_domain(ty) {
                                    Some(NormNumDomain::Nat) => NormNumRelOp::NatEq,
                                    Some(NormNumDomain::Int) => NormNumRelOp::IntEq,
                                    Some(NormNumDomain::Rat) => NormNumRelOp::RatEq,
                                    Some(NormNumDomain::Bool) => NormNumRelOp::BoolEq,
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                push_rel(&mut stack, op, a, b, depth);
                            }
                            ("Ne", [ty, a, b]) => {
                                if head_levels.as_slice() != [level_one()] {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                    ));
                                }
                                let op = match recognize_domain(ty) {
                                    Some(NormNumDomain::Nat) => NormNumRelOp::NatNe,
                                    Some(NormNumDomain::Int) => NormNumRelOp::IntNe,
                                    Some(NormNumDomain::Rat) => NormNumRelOp::RatNe,
                                    Some(NormNumDomain::Bool) => NormNumRelOp::BoolNe,
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                push_rel(&mut stack, op, a, b, depth);
                            }
                            ("LE.le", [ty, inst, a, b]) => {
                                let (op, expected) = match recognize_domain(ty) {
                                    Some(NormNumDomain::Nat) => (NormNumRelOp::NatLe, "instLENat"),
                                    Some(NormNumDomain::Int) => {
                                        (NormNumRelOp::IntLe, "Int.instLEInt")
                                    }
                                    Some(NormNumDomain::Rat) => (NormNumRelOp::RatLe, "Rat.instLE"),
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_const_named(inst, expected) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_rel(&mut stack, op, a, b, depth);
                            }
                            ("LT.lt", [ty, inst, a, b]) => {
                                let (op, expected) = match recognize_domain(ty) {
                                    Some(NormNumDomain::Nat) => (NormNumRelOp::NatLt, "instLTNat"),
                                    Some(NormNumDomain::Int) => {
                                        (NormNumRelOp::IntLt, "Int.instLTInt")
                                    }
                                    Some(NormNumDomain::Rat) => (NormNumRelOp::RatLt, "Rat.instLT"),
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_const_named(inst, expected) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_rel(&mut stack, op, a, b, depth);
                            }
                            ("GE.ge", [ty, inst, a, b]) => {
                                // `a ≥ b` is `b ≤ a` and carries the `LE` instance.
                                let (op, expected) = match recognize_domain(ty) {
                                    Some(NormNumDomain::Nat) => (NormNumRelOp::NatLe, "instLENat"),
                                    Some(NormNumDomain::Int) => {
                                        (NormNumRelOp::IntLe, "Int.instLEInt")
                                    }
                                    Some(NormNumDomain::Rat) => (NormNumRelOp::RatLe, "Rat.instLE"),
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_const_named(inst, expected) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_rel(&mut stack, op, b, a, depth);
                            }
                            ("GT.gt", [ty, inst, a, b]) => {
                                // `a > b` is `b < a` and carries the `LT` instance.
                                let (op, expected) = match recognize_domain(ty) {
                                    Some(NormNumDomain::Nat) => (NormNumRelOp::NatLt, "instLTNat"),
                                    Some(NormNumDomain::Int) => {
                                        (NormNumRelOp::IntLt, "Int.instLTInt")
                                    }
                                    Some(NormNumDomain::Rat) => (NormNumRelOp::RatLt, "Rat.instLT"),
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_const_named(inst, expected) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_rel(&mut stack, op, b, a, depth);
                            }
                            ("Dvd.dvd", [ty, inst, a, b]) => {
                                let (op, expected) = match recognize_domain(ty) {
                                    Some(NormNumDomain::Nat) => {
                                        (NormNumRelOp::NatDvd, "Nat.instDvd")
                                    }
                                    Some(NormNumDomain::Int) => {
                                        (NormNumRelOp::IntDvd, "Int.instDvd")
                                    }
                                    _ => {
                                        return Err(ParseError::Unsupported(
                                            NormNumRefusal::UnsupportedDomain(head_name.clone()),
                                        ));
                                    }
                                };
                                if !is_const_named(inst, expected) {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedInstance(head_name.clone()),
                                    ));
                                }
                                push_rel(&mut stack, op, a, b, depth);
                            }
                            _ => {
                                let known_head = matches!(
                                    head_str.as_str(),
                                    "Nat.succ"
                                        | "Nat.add"
                                        | "Nat.sub"
                                        | "Nat.mul"
                                        | "Nat.div"
                                        | "Nat.mod"
                                        | "Nat.pow"
                                        | "Nat.gcd"
                                        | "Nat.min"
                                        | "Nat.max"
                                        | "Nat.beq"
                                        | "Nat.ble"
                                        | "Nat.le"
                                        | "Nat.lt"
                                        | "Int.ofNat"
                                        | "Int.negSucc"
                                        | "Int.neg"
                                        | "Int.natAbs"
                                        | "Int.add"
                                        | "Int.sub"
                                        | "Int.mul"
                                        | "Int.tdiv"
                                        | "Int.tmod"
                                        | "Int.ediv"
                                        | "Int.emod"
                                        | "Int.fdiv"
                                        | "Int.fmod"
                                        | "Int.pow"
                                        | "Int.gcd"
                                        | "Int.beq"
                                        | "Int.ble"
                                        | "Int.le"
                                        | "Int.lt"
                                        | "Rat.ofInt"
                                        | "Rat.divInt"
                                        | "Rat.neg"
                                        | "Rat.inv"
                                        | "Rat.add"
                                        | "Rat.sub"
                                        | "Rat.mul"
                                        | "Rat.div"
                                        | "Rat.pow"
                                        | "Rat.zpow"
                                        | "Rat.le"
                                        | "Rat.lt"
                                        | "OfNat.ofNat"
                                        | "Neg.neg"
                                        | "Inv.inv"
                                        | "HAdd.hAdd"
                                        | "HSub.hSub"
                                        | "HMul.hMul"
                                        | "HDiv.hDiv"
                                        | "HMod.hMod"
                                        | "HPow.hPow"
                                        | "BEq.beq"
                                        | "Eq"
                                        | "Ne"
                                        | "LE.le"
                                        | "LT.lt"
                                        | "GE.ge"
                                        | "GT.gt"
                                        | "Dvd.dvd"
                                        | "Bool.not"
                                        | "Bool.and"
                                        | "Bool.or"
                                        | "Not"
                                );
                                if known_head {
                                    return Err(ParseError::Unsupported(
                                        NormNumRefusal::UnsupportedArity {
                                            head: head_name.clone(),
                                            arity: args.len(),
                                        },
                                    ));
                                }
                                return Err(ParseError::Unsupported(
                                    NormNumRefusal::UnsupportedConstant(head_name.clone()),
                                ));
                            }
                        }
                    }
                }
            }
            ParseFrame::BuildUnary(op) => {
                let arg = out.pop().expect("unary arg parsed");
                out.push(NormNumTerm::Unary {
                    op,
                    arg: Box::new(arg),
                });
            }
            ParseFrame::BuildBinary(op) => {
                let rhs = out.pop().expect("binary rhs parsed");
                let lhs = out.pop().expect("binary lhs parsed");
                out.push(NormNumTerm::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                });
            }
            ParseFrame::BuildRel(op) => {
                let rhs = out.pop().expect("rel rhs parsed");
                let lhs = out.pop().expect("rel lhs parsed");
                out.push(NormNumTerm::Rel {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                });
            }
            ParseFrame::BuildOfNat(domain) => {
                let arg = out.pop().expect("OfNat literal parsed");
                let NormNumTerm::NatLit(n) = arg else {
                    return Err(ParseError::Unsupported(NormNumRefusal::NonNumericSyntax));
                };
                match domain {
                    NormNumDomain::Nat => out.push(NormNumTerm::NatLit(n)),
                    NormNumDomain::Int => {
                        out.push(NormNumTerm::IntLit(BigInt::from_sign_magnitude(false, n)));
                    }
                    NormNumDomain::Rat => {
                        out.push(NormNumTerm::RatLit(BigRat::from_int(
                            BigInt::from_sign_magnitude(false, n),
                        )));
                    }
                    _ => unreachable!("guarded before BuildOfNat"),
                }
            }
        }
    }

    Ok(out.pop().expect("non-empty expression produces one term"))
}

fn is_const_named(expr: &Expr, expected: &str) -> bool {
    matches!(
        unwrap_mdata(expr).node(),
        ExprNode::Const { name, .. } if name.to_display_string() == expected
    )
}

fn is_canonical_of_nat_instance(domain: NormNumDomain, lit: &Expr, inst: &Expr) -> bool {
    let expected = match domain {
        NormNumDomain::Nat => "instOfNatNat",
        NormNumDomain::Int => "instOfNat",
        NormNumDomain::Rat => "Rat.instOfNat",
        NormNumDomain::Bool | NormNumDomain::Prop => return false,
    };
    let (head, args) = unwind_app(inst);
    if !is_const_named(head, expected) {
        return false;
    }
    let [inst_lit] = args.as_slice() else {
        return false;
    };
    matches!(
        (unwrap_mdata(lit).node(), unwrap_mdata(inst_lit).node()),
        (
            ExprNode::Lit {
                literal: Literal::Nat(a)
            },
            ExprNode::Lit {
                literal: Literal::Nat(b)
            }
        ) if a == b
    )
}

fn is_canonical_hbin_instance(
    inst: &Expr,
    h_name: &str,
    domain: NormNumDomain,
    inner_name: &str,
) -> bool {
    let (head, args) = unwind_app(inst);
    if !is_const_named(head, h_name) {
        return false;
    }
    let [ty, inner] = args.as_slice() else {
        return false;
    };
    recognize_domain(ty) == Some(domain) && is_const_named(inner, inner_name)
}

fn is_canonical_hpow_instance(
    inst: &Expr,
    base_domain: NormNumDomain,
    exp_domain: NormNumDomain,
) -> bool {
    let (head, args) = unwind_app(inst);
    if !is_const_named(head, "instHPow") {
        return false;
    }
    let [ty_a, ty_b, inner] = args.as_slice() else {
        return false;
    };
    if recognize_domain(ty_a) != Some(base_domain) || recognize_domain(ty_b) != Some(exp_domain) {
        return false;
    }
    match (base_domain, exp_domain) {
        (NormNumDomain::Nat, NormNumDomain::Nat) => {
            let (i_head, i_args) = unwind_app(inner);
            is_const_named(i_head, "instPowNat")
                && matches!(
                    i_args.as_slice(),
                    [t, p]
                        if recognize_domain(t) == Some(NormNumDomain::Nat)
                            && is_const_named(p, "instNatPowNat")
                )
        }
        (NormNumDomain::Int, NormNumDomain::Nat) => {
            let (i_head, i_args) = unwind_app(inner);
            is_const_named(i_head, "instPowNat")
                && matches!(
                    i_args.as_slice(),
                    [t, p]
                        if recognize_domain(t) == Some(NormNumDomain::Int)
                            && is_const_named(p, "Int.instNatPow")
                )
        }
        (NormNumDomain::Rat, NormNumDomain::Nat) => is_const_named(inner, "Rat.instPowNat"),
        (NormNumDomain::Rat, NormNumDomain::Int) => is_const_named(inner, "Rat.instPowInt"),
        _ => false,
    }
}

fn is_canonical_beq_instance(inst: &Expr, domain: NormNumDomain) -> bool {
    let (head, args) = unwind_app(inst);
    if !is_const_named(head, "instBEqOfDecidableEq") {
        return false;
    }
    let [ty, dec] = args.as_slice() else {
        return false;
    };
    if recognize_domain(ty) != Some(domain) {
        return false;
    }
    match domain {
        NormNumDomain::Nat => {
            is_const_named(dec, "instDecidableEqNat") || is_const_named(dec, "Nat.decEq")
        }
        NormNumDomain::Int => {
            is_const_named(dec, "Int.instDecidableEq") || is_const_named(dec, "Int.decEq")
        }
        NormNumDomain::Bool => is_const_named(dec, "instDecidableEqBool"),
        _ => false,
    }
}

fn same_domain(t1: &Expr, t2: &Expr, t3: &Expr, head: &Name) -> Result<NormNumDomain, ParseError> {
    let d1 = recognize_domain(t1);
    let d2 = recognize_domain(t2);
    let d3 = recognize_domain(t3);
    match (d1, d2, d3) {
        (Some(a), Some(b), Some(c)) if a == b && b == c => Ok(a),
        _ => Err(ParseError::Unsupported(NormNumRefusal::UnsupportedDomain(
            head.clone(),
        ))),
    }
}

// ---------------------------------------------------------------------------
// Canonical Expr & kernel-checkable Init.Prelude proof synthesis
// ---------------------------------------------------------------------------

fn name(components: &[&str]) -> Name {
    Name::from_components(components.iter().copied())
}

fn app(f: Expr, a: Expr) -> Expr {
    Expr::app(f, a)
}

fn app2(f: Expr, a: Expr, b: Expr) -> Expr {
    app(app(f, a), b)
}

fn app3(f: Expr, a: Expr, b: Expr, c: Expr) -> Expr {
    app(app2(f, a, b), c)
}

fn nat_expr(n: &BigNat) -> Expr {
    Expr::lit(Literal::Nat(NatLit::from_limbs_le(n.limbs_le().to_vec())))
}

fn int_expr(i: &BigInt) -> Expr {
    if !i.is_negative() {
        app(
            Expr::const_(name(&["Int", "ofNat"]), Vec::new()),
            nat_expr(i.magnitude()),
        )
    } else {
        let one = BigNat::from_u64(1);
        let pred = i.magnitude().sub(&one);
        app(
            Expr::const_(name(&["Int", "negSucc"]), Vec::new()),
            nat_expr(&pred),
        )
    }
}

fn rat_expr(r: &BigRat) -> Expr {
    if *r.den() == BigNat::from_u64(1) {
        app(
            Expr::const_(name(&["Rat", "ofInt"]), Vec::new()),
            int_expr(r.num()),
        )
    } else {
        app2(
            Expr::const_(name(&["Rat", "divInt"]), Vec::new()),
            int_expr(r.num()),
            int_expr(&BigInt::from_sign_magnitude(false, r.den().clone())),
        )
    }
}

fn level_one() -> Level {
    Level::succ(Level::zero()).expect("depth 1 is within level depth budget")
}

fn eq_refl_u1(ty: Expr, val: Expr) -> Expr {
    app2(
        Expr::const_(name(&["Eq", "refl"]), vec![level_one()]),
        ty,
        val,
    )
}

fn bool_true_refl() -> Expr {
    eq_refl_u1(
        Expr::const_(name(&["Bool"]), Vec::new()),
        Expr::const_(name(&["Bool", "true"]), Vec::new()),
    )
}

fn of_decide_eq_true(prop: Expr, dec_inst: Expr) -> Expr {
    app3(
        Expr::const_(name(&["of_decide_eq_true"]), Vec::new()),
        prop,
        dec_inst,
        bool_true_refl(),
    )
}

/// Synthesize a genuine `Init.Prelude` kernel proof term candidate when the
/// normalized value/proposition is directly provable in `Init.Prelude`.
///
/// For value terms (`Nat`, `Int`, `Bool`), returns `@Eq.refl.{1} α canonical`,
/// which proves `original = canonical` by kernel definitional reduction.
/// For `Prop(true)` relations over `Nat`, `Int`, or `Bool`, returns an
/// `Init.Prelude` proof term (`@Eq.refl` or `@of_decide_eq_true ...`) that
/// passes Crucible K1 and `fln-checker` directly.
fn synthesize_proof(original: &Expr, term: &NormNumTerm, value: &NormNumValue) -> Option<Expr> {
    match value {
        NormNumValue::Nat(_) => Some(eq_refl_u1(
            Expr::const_(name(&["Nat"]), Vec::new()),
            value.to_expr(),
        )),
        NormNumValue::Int(_) => Some(eq_refl_u1(
            Expr::const_(name(&["Int"]), Vec::new()),
            value.to_expr(),
        )),
        NormNumValue::Bool(_) => Some(eq_refl_u1(
            Expr::const_(name(&["Bool"]), Vec::new()),
            value.to_expr(),
        )),
        NormNumValue::Rat(_) => None,
        NormNumValue::Prop(false) => None,
        NormNumValue::Prop(true) => synthesize_true_prop_proof(original, term),
    }
}

fn synthesize_true_prop_proof(original: &Expr, term: &NormNumTerm) -> Option<Expr> {
    let orig = unwrap_mdata(original);
    let (_, args) = unwind_app(orig);
    match term {
        NormNumTerm::Rel {
            op: NormNumRelOp::NatEq,
            ..
        } => {
            let lhs = (*args.get(1)?).clone();
            Some(eq_refl_u1(Expr::const_(name(&["Nat"]), Vec::new()), lhs))
        }
        NormNumTerm::Rel {
            op: NormNumRelOp::IntEq,
            ..
        } => {
            let lhs = (*args.get(1)?).clone();
            Some(eq_refl_u1(Expr::const_(name(&["Int"]), Vec::new()), lhs))
        }
        NormNumTerm::Rel {
            op: NormNumRelOp::BoolEq,
            ..
        } => {
            let lhs = (*args.get(1)?).clone();
            Some(eq_refl_u1(Expr::const_(name(&["Bool"]), Vec::new()), lhs))
        }
        NormNumTerm::Rel { .. }
        | NormNumTerm::Unary {
            op: NormNumUnaryOp::PropNot,
            ..
        } => {
            let dec = decidable_instance_for_prop(orig, term)?;
            Some(of_decide_eq_true(orig.clone(), dec))
        }
        _ => None,
    }
}

fn binary_rel_operands(orig: &Expr) -> Option<(Expr, Expr)> {
    let (head, args) = unwind_app(orig);
    let ExprNode::Const { name, .. } = head.node() else {
        return None;
    };
    match (name.to_display_string().as_str(), args.as_slice()) {
        ("Nat.le" | "Nat.lt" | "Int.le" | "Int.lt", [a, b]) => Some(((*a).clone(), (*b).clone())),
        ("LE.le" | "LT.lt", [_, _, a, b]) => Some(((*a).clone(), (*b).clone())),
        ("GE.ge" | "GT.gt", [_, _, a, b]) => Some(((*b).clone(), (*a).clone())),
        _ => None,
    }
}

fn decidable_instance_for_prop(orig: &Expr, term: &NormNumTerm) -> Option<Expr> {
    let mut cur_orig = unwrap_mdata(orig);
    let mut cur_term = term;
    let mut not_inners: Vec<Expr> = Vec::new();

    while let NormNumTerm::Unary {
        op: NormNumUnaryOp::PropNot,
        arg,
    } = cur_term
    {
        let (_, args) = unwind_app(cur_orig);
        let [inner] = args.as_slice() else {
            return None;
        };
        not_inners.push((*inner).clone());
        cur_orig = unwrap_mdata(inner);
        cur_term = arg;
    }

    let (_, args) = unwind_app(cur_orig);
    let NormNumTerm::Rel { op, .. } = cur_term else {
        return None;
    };
    let mut dec = match op {
        NormNumRelOp::NatEq => app2(
            Expr::const_(name(&["Nat", "decEq"]), Vec::new()),
            (*args.get(1)?).clone(),
            (*args.get(2)?).clone(),
        ),
        NormNumRelOp::IntEq => app2(
            Expr::const_(name(&["Int", "decEq"]), Vec::new()),
            (*args.get(1)?).clone(),
            (*args.get(2)?).clone(),
        ),
        NormNumRelOp::BoolEq => app2(
            Expr::const_(name(&["instDecidableEqBool"]), Vec::new()),
            (*args.get(1)?).clone(),
            (*args.get(2)?).clone(),
        ),
        NormNumRelOp::NatNe => {
            let a = (*args.get(1)?).clone();
            let b = (*args.get(2)?).clone();
            let eq_prop = app3(
                Expr::const_(name(&["Eq"]), vec![level_one()]),
                Expr::const_(name(&["Nat"]), Vec::new()),
                a.clone(),
                b.clone(),
            );
            let dec_eq = app2(Expr::const_(name(&["Nat", "decEq"]), Vec::new()), a, b);
            app2(
                Expr::const_(name(&["instDecidableNot"]), Vec::new()),
                eq_prop,
                dec_eq,
            )
        }
        NormNumRelOp::IntNe => {
            let a = (*args.get(1)?).clone();
            let b = (*args.get(2)?).clone();
            let eq_prop = app3(
                Expr::const_(name(&["Eq"]), vec![level_one()]),
                Expr::const_(name(&["Int"]), Vec::new()),
                a.clone(),
                b.clone(),
            );
            let dec_eq = app2(Expr::const_(name(&["Int", "decEq"]), Vec::new()), a, b);
            app2(
                Expr::const_(name(&["instDecidableNot"]), Vec::new()),
                eq_prop,
                dec_eq,
            )
        }
        NormNumRelOp::BoolNe => {
            let a = (*args.get(1)?).clone();
            let b = (*args.get(2)?).clone();
            let eq_prop = app3(
                Expr::const_(name(&["Eq"]), vec![level_one()]),
                Expr::const_(name(&["Bool"]), Vec::new()),
                a.clone(),
                b.clone(),
            );
            let dec_eq = app2(
                Expr::const_(name(&["instDecidableEqBool"]), Vec::new()),
                a,
                b,
            );
            app2(
                Expr::const_(name(&["instDecidableNot"]), Vec::new()),
                eq_prop,
                dec_eq,
            )
        }
        NormNumRelOp::NatLe => {
            let (a, b) = binary_rel_operands(cur_orig)?;
            app2(Expr::const_(name(&["Nat", "decLe"]), Vec::new()), a, b)
        }
        NormNumRelOp::NatLt => {
            let (a, b) = binary_rel_operands(cur_orig)?;
            app2(Expr::const_(name(&["Nat", "decLt"]), Vec::new()), a, b)
        }
        NormNumRelOp::IntLe => {
            let (a, b) = binary_rel_operands(cur_orig)?;
            app2(Expr::const_(name(&["Int", "decLe"]), Vec::new()), a, b)
        }
        NormNumRelOp::IntLt => {
            let (a, b) = binary_rel_operands(cur_orig)?;
            app2(Expr::const_(name(&["Int", "decLt"]), Vec::new()), a, b)
        }
        NormNumRelOp::NatDvd
        | NormNumRelOp::IntDvd
        | NormNumRelOp::RatEq
        | NormNumRelOp::RatNe
        | NormNumRelOp::RatLe
        | NormNumRelOp::RatLt => return None,
    };

    for inner in not_inners.into_iter().rev() {
        dec = app2(
            Expr::const_(name(&["instDecidableNot"]), Vec::new()),
            inner,
            dec,
        );
    }
    Some(dec)
}

/// Render a [`NormNumTerm`] back into a canonical Lean `Expr` (iterative).
pub fn term_to_expr(root: &NormNumTerm) -> Expr {
    enum Work<'a> {
        Enter(&'a NormNumTerm),
        Unary(NormNumUnaryOp),
        Binary(NormNumBinaryOp),
        Rel(NormNumRelOp),
    }

    let mut stack = vec![Work::Enter(root)];
    let mut out: Vec<Expr> = Vec::new();
    while let Some(item) = stack.pop() {
        match item {
            Work::Enter(term) => match term {
                NormNumTerm::NatLit(n) => out.push(nat_expr(n)),
                NormNumTerm::IntLit(i) => out.push(int_expr(i)),
                NormNumTerm::RatLit(r) => out.push(rat_expr(r)),
                NormNumTerm::BoolLit(b) => out.push(NormNumValue::Bool(*b).to_expr()),
                NormNumTerm::Unary { op, arg } => {
                    stack.push(Work::Unary(*op));
                    stack.push(Work::Enter(arg));
                }
                NormNumTerm::Binary { op, lhs, rhs } => {
                    stack.push(Work::Binary(*op));
                    stack.push(Work::Enter(rhs));
                    stack.push(Work::Enter(lhs));
                }
                NormNumTerm::Rel { op, lhs, rhs } => {
                    stack.push(Work::Rel(*op));
                    stack.push(Work::Enter(rhs));
                    stack.push(Work::Enter(lhs));
                }
            },
            Work::Unary(op) => {
                let a = out.pop().expect("unary arg");
                let head = match op {
                    NormNumUnaryOp::NatSucc => name(&["Nat", "succ"]),
                    NormNumUnaryOp::IntOfNat => name(&["Int", "ofNat"]),
                    NormNumUnaryOp::IntNegSucc => name(&["Int", "negSucc"]),
                    NormNumUnaryOp::IntNeg => name(&["Int", "neg"]),
                    NormNumUnaryOp::IntNatAbs => name(&["Int", "natAbs"]),
                    NormNumUnaryOp::RatOfInt => name(&["Rat", "ofInt"]),
                    NormNumUnaryOp::RatNeg => name(&["Rat", "neg"]),
                    NormNumUnaryOp::RatInv => name(&["Rat", "inv"]),
                    NormNumUnaryOp::BoolNot => name(&["Bool", "not"]),
                    NormNumUnaryOp::PropNot => name(&["Not"]),
                };
                out.push(app(Expr::const_(head, Vec::new()), a));
            }
            Work::Binary(op) => {
                let b = out.pop().expect("binary rhs");
                let a = out.pop().expect("binary lhs");
                let head = match op {
                    NormNumBinaryOp::NatAdd => name(&["Nat", "add"]),
                    NormNumBinaryOp::NatSub => name(&["Nat", "sub"]),
                    NormNumBinaryOp::NatMul => name(&["Nat", "mul"]),
                    NormNumBinaryOp::NatDiv => name(&["Nat", "div"]),
                    NormNumBinaryOp::NatMod => name(&["Nat", "mod"]),
                    NormNumBinaryOp::NatPow => name(&["Nat", "pow"]),
                    NormNumBinaryOp::NatGcd => name(&["Nat", "gcd"]),
                    NormNumBinaryOp::NatMin => name(&["Nat", "min"]),
                    NormNumBinaryOp::NatMax => name(&["Nat", "max"]),
                    NormNumBinaryOp::NatBeq => name(&["Nat", "beq"]),
                    NormNumBinaryOp::NatBle => name(&["Nat", "ble"]),
                    NormNumBinaryOp::IntAdd => name(&["Int", "add"]),
                    NormNumBinaryOp::IntSub => name(&["Int", "sub"]),
                    NormNumBinaryOp::IntMul => name(&["Int", "mul"]),
                    NormNumBinaryOp::IntTdiv => name(&["Int", "tdiv"]),
                    NormNumBinaryOp::IntTmod => name(&["Int", "tmod"]),
                    NormNumBinaryOp::IntEdiv => name(&["Int", "ediv"]),
                    NormNumBinaryOp::IntEmod => name(&["Int", "emod"]),
                    NormNumBinaryOp::IntFdiv => name(&["Int", "fdiv"]),
                    NormNumBinaryOp::IntFmod => name(&["Int", "fmod"]),
                    NormNumBinaryOp::IntPow => name(&["Int", "pow"]),
                    NormNumBinaryOp::IntGcd => name(&["Int", "gcd"]),
                    NormNumBinaryOp::IntBeq => name(&["Int", "beq"]),
                    NormNumBinaryOp::IntBle => name(&["Int", "ble"]),
                    NormNumBinaryOp::RatDivInt => name(&["Rat", "divInt"]),
                    NormNumBinaryOp::RatAdd => name(&["Rat", "add"]),
                    NormNumBinaryOp::RatSub => name(&["Rat", "sub"]),
                    NormNumBinaryOp::RatMul => name(&["Rat", "mul"]),
                    NormNumBinaryOp::RatDiv => name(&["Rat", "div"]),
                    NormNumBinaryOp::RatPowNat => name(&["Rat", "pow"]),
                    NormNumBinaryOp::RatPowInt => name(&["Rat", "zpow"]),
                    NormNumBinaryOp::BoolAnd => name(&["Bool", "and"]),
                    NormNumBinaryOp::BoolOr => name(&["Bool", "or"]),
                    NormNumBinaryOp::BoolBeq => {
                        let bool_ty = Expr::const_(name(&["Bool"]), Vec::new());
                        let inst = app2(
                            Expr::const_(name(&["instBEqOfDecidableEq"]), vec![Level::zero()]),
                            bool_ty.clone(),
                            Expr::const_(name(&["instDecidableEqBool"]), Vec::new()),
                        );
                        out.push(app(
                            app(
                                app2(
                                    Expr::const_(name(&["BEq", "beq"]), vec![Level::zero()]),
                                    bool_ty,
                                    inst,
                                ),
                                a,
                            ),
                            b,
                        ));
                        continue;
                    }
                };
                out.push(app2(Expr::const_(head, Vec::new()), a, b));
            }
            Work::Rel(op) => {
                let b = out.pop().expect("rel rhs");
                let a = out.pop().expect("rel lhs");
                let expr = match op {
                    NormNumRelOp::NatEq => app3(
                        Expr::const_(name(&["Eq"]), vec![level_one()]),
                        Expr::const_(name(&["Nat"]), Vec::new()),
                        a,
                        b,
                    ),
                    NormNumRelOp::NatNe => app3(
                        Expr::const_(name(&["Ne"]), vec![level_one()]),
                        Expr::const_(name(&["Nat"]), Vec::new()),
                        a,
                        b,
                    ),
                    NormNumRelOp::NatLe => {
                        app2(Expr::const_(name(&["Nat", "le"]), Vec::new()), a, b)
                    }
                    NormNumRelOp::NatLt => {
                        app2(Expr::const_(name(&["Nat", "lt"]), Vec::new()), a, b)
                    }
                    NormNumRelOp::NatDvd => app(
                        app(
                            app2(
                                Expr::const_(name(&["Dvd", "dvd"]), vec![Level::zero()]),
                                Expr::const_(name(&["Nat"]), Vec::new()),
                                Expr::const_(name(&["Nat", "instDvd"]), Vec::new()),
                            ),
                            a,
                        ),
                        b,
                    ),
                    NormNumRelOp::IntEq => app3(
                        Expr::const_(name(&["Eq"]), vec![level_one()]),
                        Expr::const_(name(&["Int"]), Vec::new()),
                        a,
                        b,
                    ),
                    NormNumRelOp::IntNe => app3(
                        Expr::const_(name(&["Ne"]), vec![level_one()]),
                        Expr::const_(name(&["Int"]), Vec::new()),
                        a,
                        b,
                    ),
                    NormNumRelOp::IntLe => {
                        app2(Expr::const_(name(&["Int", "le"]), Vec::new()), a, b)
                    }
                    NormNumRelOp::IntLt => {
                        app2(Expr::const_(name(&["Int", "lt"]), Vec::new()), a, b)
                    }
                    NormNumRelOp::IntDvd => app(
                        app(
                            app2(
                                Expr::const_(name(&["Dvd", "dvd"]), vec![Level::zero()]),
                                Expr::const_(name(&["Int"]), Vec::new()),
                                Expr::const_(name(&["Int", "instDvd"]), Vec::new()),
                            ),
                            a,
                        ),
                        b,
                    ),
                    NormNumRelOp::RatEq => app3(
                        Expr::const_(name(&["Eq"]), vec![level_one()]),
                        Expr::const_(name(&["Rat"]), Vec::new()),
                        a,
                        b,
                    ),
                    NormNumRelOp::RatNe => app3(
                        Expr::const_(name(&["Ne"]), vec![level_one()]),
                        Expr::const_(name(&["Rat"]), Vec::new()),
                        a,
                        b,
                    ),
                    NormNumRelOp::RatLe => {
                        app2(Expr::const_(name(&["Rat", "le"]), Vec::new()), a, b)
                    }
                    NormNumRelOp::RatLt => {
                        app2(Expr::const_(name(&["Rat", "lt"]), Vec::new()), a, b)
                    }
                    NormNumRelOp::BoolEq => app3(
                        Expr::const_(name(&["Eq"]), vec![level_one()]),
                        Expr::const_(name(&["Bool"]), Vec::new()),
                        a,
                        b,
                    ),
                    NormNumRelOp::BoolNe => app3(
                        Expr::const_(name(&["Ne"]), vec![level_one()]),
                        Expr::const_(name(&["Bool"]), Vec::new()),
                        a,
                        b,
                    ),
                };
                out.push(expr);
            }
        }
    }
    out.pop().expect("term_to_expr produces one expression")
}
