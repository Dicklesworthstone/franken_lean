//! Owned, pure IEEE-754 binary64 double-double arithmetic and high-precision
//! transcendental kernels for `fln-libm` (plan §6.8, D21, `franken_lean-yzd`).
//!
//! Uses Dekker/Veltkamp splitting with strictly IEEE-754 additions,
//! subtractions, multiplications, and divisions — zero hardware FMA, zero
//! `unsafe`, zero platform `libm` calls — so every operation produces identical
//! bits across x86-64, aarch64, and wasm32 while keeping transcendental errors
//! within 1 ULP across the full binary64 and binary32 domains.

// 106-bit (+ third tail term where needed) constants computed at 140-digit
// decimal precision from exact mathematical definitions.
pub(crate) const LN2_HI: f64 = f64::from_bits(0x3fe6_2e42_fefa_39ef);
pub(crate) const LN2_LO: f64 = f64::from_bits(0x3c7a_bc9e_3b39_803f);
pub(crate) const LN2_T3: f64 = 5.707_708_438_416_212e-34;

pub(crate) const INV_LN2: Dd = Dd {
    hi: f64::from_bits(0x3ff7_1547_652b_82fe),
    lo: f64::from_bits(0x3c77_77d0_ffda_0d24),
};

pub(crate) const INV_LN10: Dd = Dd {
    hi: f64::from_bits(0x3fdb_cb7b_1526_e50e),
    lo: f64::from_bits(0x3c69_5355_baaa_fad3),
};

pub(crate) const PI: Dd = Dd {
    hi: f64::from_bits(0x4009_21fb_5444_2d18),
    lo: f64::from_bits(0x3ca1_a626_3314_5c07),
};

pub(crate) const HALF_PI: Dd = Dd {
    hi: f64::from_bits(0x3ff9_21fb_5444_2d18),
    lo: f64::from_bits(0x3c91_a626_3314_5c07),
};

pub(crate) const QUARTER_PI: Dd = Dd {
    hi: f64::from_bits(0x3fe9_21fb_5444_2d18),
    lo: f64::from_bits(0x3c81_a626_3314_5c07),
};

pub(crate) const LN2: Dd = Dd {
    hi: LN2_HI,
    lo: LN2_LO,
};

/// `sqrt(0.5)` rounded to binary64, used to center `dd_log` in `[sqrt(0.5), sqrt(2))`.
const SQRT_HALF: f64 = f64::from_bits(0x3fe6_a09e_667f_3bcd);

/// Veltkamp splitting factor `2^27 + 1` for binary64 (exact for `|a| <= 2^996`).
const VELTKAMP_SPLIT: f64 = 134_217_729.0;

/// Threshold `2^-55` below which `x^2` is smaller than 2^-110 relative to `1`.
const TINY_THRESHOLD: f64 = f64::from_bits(0x3c80_0000_0000_0000);

/// Unevaluated sum `hi + lo` representing ~106 bits of precision with
/// `|lo| <= 0.5 ulp(hi)`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Dd {
    pub(crate) hi: f64,
    pub(crate) lo: f64,
}

impl Dd {
    pub(crate) const ZERO: Self = Self { hi: 0.0, lo: 0.0 };
    pub(crate) const ONE: Self = Self { hi: 1.0, lo: 0.0 };

    #[inline]
    pub(crate) const fn new(hi: f64, lo: f64) -> Self {
        Self { hi, lo }
    }

    #[inline]
    pub(crate) const fn from_f64(hi: f64) -> Self {
        Self { hi, lo: 0.0 }
    }

    #[inline]
    pub(crate) const fn neg(self) -> Self {
        Self {
            hi: -self.hi,
            lo: -self.lo,
        }
    }

    #[inline]
    pub(crate) fn to_f64(self) -> f64 {
        self.hi + self.lo
    }

    /// Error-free sum assuming `|a| >= |b|`.
    #[inline]
    pub(crate) fn quick_two_sum(a: f64, b: f64) -> Self {
        let s = a + b;
        let e = b - (s - a);
        Self { hi: s, lo: e }
    }

    /// Knuth error-free sum for arbitrary finite `a, b`.
    #[inline]
    pub(crate) fn two_sum(a: f64, b: f64) -> Self {
        let s = a + b;
        let v = s - a;
        let e = (a - (s - v)) + (b - v);
        Self { hi: s, lo: e }
    }

    #[inline]
    fn split(a: f64) -> (f64, f64) {
        let p = VELTKAMP_SPLIT * a;
        let hi = p - (p - a);
        let lo = a - hi;
        (hi, lo)
    }

    /// Dekker/Veltkamp error-free product for finite inputs with
    /// `|a|, |b| <= 2^996` and non-underflowing intermediate products.
    #[inline]
    pub(crate) fn two_prod(a: f64, b: f64) -> Self {
        let p = a * b;
        let (ah, al) = Self::split(a);
        let (bh, bl) = Self::split(b);
        let err = ((ah * bh - p) + ah * bl + al * bh) + al * bl;
        Self { hi: p, lo: err }
    }

    /// Accurate IEEE double-double addition (~105+ bits).
    #[inline]
    pub(crate) fn add(self, other: Self) -> Self {
        let s = Self::two_sum(self.hi, other.hi);
        let t = Self::two_sum(self.lo, other.lo);
        let s = Self::quick_two_sum(s.hi, s.lo + t.hi);
        Self::quick_two_sum(s.hi, s.lo + t.lo)
    }

    #[inline]
    pub(crate) fn add_f64(self, other: f64) -> Self {
        let s = Self::two_sum(self.hi, other);
        Self::quick_two_sum(s.hi, s.lo + self.lo)
    }

    #[inline]
    pub(crate) fn sub(self, other: Self) -> Self {
        self.add(other.neg())
    }

    #[inline]
    pub(crate) fn mul(self, other: Self) -> Self {
        let p = Self::two_prod(self.hi, other.hi);
        let lo = p.lo + (self.hi * other.lo + self.lo * other.hi);
        Self::quick_two_sum(p.hi, lo)
    }

    #[inline]
    pub(crate) fn mul_f64(self, other: f64) -> Self {
        let p = Self::two_prod(self.hi, other);
        let lo = p.lo + self.lo * other;
        Self::quick_two_sum(p.hi, lo)
    }

    /// 3-term accurate double-double division (~106 bits).
    #[inline]
    pub(crate) fn div(self, other: Self) -> Self {
        let q1 = self.hi / other.hi;
        let r = self.sub(other.mul_f64(q1));
        let q2 = r.hi / other.hi;
        let r = r.sub(other.mul_f64(q2));
        let q3 = r.hi / other.hi;
        let s = Self::quick_two_sum(q1, q2);
        s.add_f64(q3)
    }

    #[inline]
    pub(crate) fn div_f64(self, other: f64) -> Self {
        let q1 = self.hi / other;
        let r = self.sub(Self::two_prod(q1, other));
        let q2 = r.hi / other;
        let r = r.sub(Self::two_prod(q2, other));
        let q3 = r.hi / other;
        let s = Self::quick_two_sum(q1, q2);
        s.add_f64(q3)
    }

    /// Double-double square root for `self.hi > 0.0`.
    #[inline]
    pub(crate) fn sqrt(self) -> Self {
        if self.hi == 0.0 && self.lo == 0.0 {
            return Self::ZERO;
        }
        // `crate::sqrt` is already correctly rounded to 53 bits, so one
        // double-double Newton refinement yields ~105 bits.
        let y0 = crate::sqrt(self.hi);
        let rem = self.sub(Self::two_prod(y0, y0));
        let corr = rem.div_f64(2.0 * y0);
        Self::from_f64(y0).add(corr)
    }
}

/// Exact `k * ln(2)` to ~105+ bits for moderate integer `k` (`|k| <= 2048`).
#[inline]
fn k_times_ln2(k: i32) -> Dd {
    let kf = k as f64;
    let p_hi = Dd::two_prod(kf, LN2_HI);
    let p_lo = Dd::two_prod(kf, LN2_LO);
    p_hi.add(p_lo).add_f64(kf * LN2_T3)
}

/// Evaluate `exp(r) - 1` in double-double for `|r.hi| <= 0.5` (~105 bits).
pub(crate) fn expm1_small(r: Dd) -> Dd {
    if crate::abs(r.hi) < TINY_THRESHOLD {
        return r;
    }
    let mut term = r;
    let mut sum = r;
    for n in 2..=26 {
        term = term.mul(r).div_f64(n as f64);
        sum = sum.add(term);
    }
    sum
}

/// Decompose `exp(x) = m * 2^k` with `m ∈ [0.7, 1.42]` accurate to ~104 bits.
///
/// Caller ensures `|x.hi| <= 746.0`.
pub(crate) fn exp_core(x: Dd) -> (Dd, i32) {
    let k = crate::round(x.hi * INV_LN2.hi) as i32;
    let r = x.sub(k_times_ln2(k));
    let m = Dd::ONE.add(expm1_small(r));
    (m, k)
}

/// Evaluate `2^x` for a double-double `x` with single final `scalbn` rounding
/// (~105-bit precision before final rounding; exact on integer `x`).
pub(crate) fn exp2_to_f64(x: Dd) -> f64 {
    // Respect `x.lo` at the exact overflow/underflow boundaries: e.g.,
    // `pow(2^-1074, -1024/1074)` has `x.hi == 1024.0` with `x.lo < 0.0`
    // and is finite (~42 ULPs below `f64::MAX`), while `x.hi == -1075.0`
    // with `x.lo > 0.0` is strictly above half the smallest subnormal.
    if x.hi > 1024.0 || (x.hi == 1024.0 && x.lo >= 0.0) {
        return f64::INFINITY;
    }
    if x.hi < -1075.0 || (x.hi == -1075.0 && x.lo <= 0.0) {
        return 0.0;
    }
    if x.hi == -1075.0 && x.lo > 0.0 && x.lo < 0.5 {
        return f64::from_bits(1);
    }
    if x.lo == 0.0 && crate::trunc(x.hi) == x.hi {
        return crate::scalbn(1.0, x.hi as i32);
    }
    let exponent = crate::round(x.hi);
    let fraction = x.sub(Dd::from_f64(exponent));
    let arg = LN2.mul(fraction);
    let m = Dd::ONE.add(expm1_small(arg));
    crate::scalbn(m.to_f64(), exponent as i32)
}

/// Evaluate `exp(x)` as a binary64 with single final `scalbn` rounding.
pub(crate) fn exp_to_f64(x: Dd) -> f64 {
    if x.hi > 710.0 {
        return f64::INFINITY;
    }
    if x.hi < -746.0 {
        return 0.0;
    }
    let (m, k) = exp_core(x);
    crate::scalbn(m.to_f64(), k)
}

/// Evaluate `exp(x)` in double-double for `|x.hi| <= 709.0` (safe for `scalbn`
/// on both `.hi` and `.lo` without overflow).
pub(crate) fn exp_val(x: Dd) -> Dd {
    let (m, k) = exp_core(x);
    Dd::new(crate::scalbn(m.hi, k), crate::scalbn(m.lo, k))
}

/// Evaluate `exp(x) - 1` in double-double for `|x.hi| <= 45.0`.
pub(crate) fn expm1_dd(x: Dd) -> Dd {
    if crate::abs(x.hi) <= 0.35 {
        expm1_small(x)
    } else {
        exp_val(x).sub(Dd::ONE)
    }
}

/// Natural logarithm `ln(x)` in double-double for finite `x.hi > 0.0` (~105 bits).
pub(crate) fn log_dd(x: Dd) -> Dd {
    let (_, mut e) = crate::frexp(x.hi);
    let mut m = Dd::new(crate::scalbn(x.hi, -e), crate::scalbn(x.lo, -e));
    if m.hi < SQRT_HALF {
        m = Dd::new(m.hi * 2.0, m.lo * 2.0);
        e -= 1;
    }
    // Now m ∈ [sqrt(0.5), sqrt(2)), so t = (m - 1)/(m + 1) satisfies |t| <= 0.1716.
    let num = m.sub(Dd::ONE);
    if num.hi == 0.0 && num.lo == 0.0 {
        return k_times_ln2(e);
    }
    let t = num.div(m.add(Dd::ONE));
    let ln_m = log_atanh_series(t);
    if e == 0 {
        ln_m
    } else {
        ln_m.add(k_times_ln2(e))
    }
}

/// Evaluate `2 * (t + t^3/3 + t^5/5 + ...)` for `|t.hi| <= 0.172` (~106 bits).
fn log_atanh_series(t: Dd) -> Dd {
    if crate::abs(t.hi) < TINY_THRESHOLD {
        return Dd::new(t.hi * 2.0, t.lo * 2.0);
    }
    let t2 = t.mul(t);
    let mut power = t;
    let mut sum = t;
    for k in 1..=21 {
        power = power.mul(t2);
        sum = sum.add(power.div_f64((2 * k + 1) as f64));
    }
    Dd::new(sum.hi * 2.0, sum.lo * 2.0)
}

/// Natural logarithm of a single finite positive `f64` in double-double.
#[inline]
pub(crate) fn log_f64(x: f64) -> Dd {
    log_dd(Dd::from_f64(x))
}

/// `log(1 + x)` in double-double for finite `x.hi > -1.0` without cancellation.
pub(crate) fn log1p_dd(x: Dd) -> Dd {
    if crate::abs(x.hi) < TINY_THRESHOLD {
        return x;
    }
    if crate::abs(x.hi) <= 0.25 {
        // ln(1 + x) = 2 * atanh(x / (2 + x)), with |t| <= 1/7 ≈ 0.143.
        let t = x.div(x.add_f64(2.0));
        log_atanh_series(t)
    } else {
        log_dd(x.add_f64(1.0))
    }
}

/// Simultaneous `(sin(x), cos(x))` in double-double for `|x.hi| <= pi/4 + eps`.
pub(crate) fn sin_cos(x: Dd) -> (Dd, Dd) {
    if crate::abs(x.hi) < TINY_THRESHOLD {
        return (x, Dd::ONE);
    }
    let x2 = x.mul(x);
    let mut s_term = x;
    let mut s_sum = x;
    let mut c_term = Dd::ONE;
    let mut c_sum = Dd::ONE;
    for k in 1..=14 {
        let d1 = (2 * k - 1) as f64;
        let d2 = (2 * k) as f64;
        let d3 = (2 * k + 1) as f64;
        c_term = c_term.mul(x2).neg().div_f64(d1 * d2);
        c_sum = c_sum.add(c_term);
        s_term = s_term.mul(x2).neg().div_f64(d2 * d3);
        s_sum = s_sum.add(s_term);
    }
    (s_sum, c_sum)
}

/// `atan(z)` in double-double for `0 <= z.hi <= 0.42` (~105 bits).
fn atan_reduced(z: Dd) -> Dd {
    if crate::abs(z.hi) < TINY_THRESHOLD {
        return z;
    }
    let (u, doubled) = if z.hi > 0.2 {
        // Half-angle identity: atan(z) = 2 * atan(z / (1 + sqrt(1 + z^2))).
        let denom = Dd::ONE.add(Dd::ONE.add(z.mul(z)).sqrt());
        (z.div(denom), true)
    } else {
        (z, false)
    };
    let u2 = u.mul(u);
    let mut power = u;
    let mut sum = u;
    for k in 1..=24 {
        power = power.mul(u2).neg();
        sum = sum.add(power.div_f64((2 * k + 1) as f64));
    }
    if doubled {
        Dd::new(sum.hi * 2.0, sum.lo * 2.0)
    } else {
        sum
    }
}

/// `atan(a)` in double-double for finite `a.hi >= 0.0` (~105 bits).
pub(crate) fn atan_pos(a: Dd) -> Dd {
    if a.hi == 0.0 && a.lo == 0.0 {
        return Dd::ZERO;
    }
    if a.hi > 2.414_213_562_373_095 {
        if a.hi > 1.0e18 {
            // For |a| > 1e18, 1/a < 1e-18 so HALF_PI - 1/a rounds within 0.5 ulp
            // of HALF_PI without risking split overflow in Dd::div.
            return HALF_PI.sub(Dd::from_f64(1.0 / a.hi));
        }
        HALF_PI.sub(atan_reduced(Dd::ONE.div(a)))
    } else if a.hi > 0.414_213_562_373_095_03 {
        QUARTER_PI.add(atan_reduced(a.sub(Dd::ONE).div(a.add(Dd::ONE))))
    } else {
        atan_reduced(a)
    }
}

/// Exact binary exponentiation `m^n` in double-double for `m ∈ [0.5, 1.0)` and
/// small `n <= 64`, tracking the power-of-two exponent separately so `two_prod`
/// never overflows or underflows.
pub(crate) fn pow_scaled_small_u64(m: f64, exp_m: i32, n: u64, invert: bool) -> f64 {
    let mut base = Dd::from_f64(m);
    let mut base_exp = i64::from(exp_m);
    let mut acc = Dd::ONE;
    let mut acc_exp = 0_i64;
    let mut rem = n;

    while rem != 0 {
        if rem & 1 != 0 {
            acc = acc.mul(base);
            let (_, shift) = crate::frexp(acc.hi);
            acc = Dd::new(crate::scalbn(acc.hi, -shift), crate::scalbn(acc.lo, -shift));
            acc_exp += base_exp + i64::from(shift);
        }
        rem >>= 1;
        if rem != 0 {
            base = base.mul(base);
            let (_, shift) = crate::frexp(base.hi);
            base = Dd::new(
                crate::scalbn(base.hi, -shift),
                crate::scalbn(base.lo, -shift),
            );
            base_exp = base_exp * 2 + i64::from(shift);
        }
    }

    if invert {
        acc = Dd::ONE.div(acc);
        let (_, shift) = crate::frexp(acc.hi);
        acc = Dd::new(crate::scalbn(acc.hi, -shift), crate::scalbn(acc.lo, -shift));
        acc_exp = -acc_exp + i64::from(shift);
    }

    let clamped = acc_exp.clamp(i64::from(i32::MIN), i64::from(i32::MAX)) as i32;
    crate::scalbn(acc.to_f64(), clamped)
}
