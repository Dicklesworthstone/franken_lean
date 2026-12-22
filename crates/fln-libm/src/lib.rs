//! Owned, deterministic binary64 elementary functions.
//!
//! This crate deliberately uses only IEEE-754 additions, multiplications,
//! divisions, comparisons, and bit operations.  In particular it never calls
//! Rust's platform-math methods.  `NaN` results are canonicalized so their
//! payload is also an explicit part of the cross-platform contract.
//!
//! The algorithms below are fixed polynomial/rational schemes with fixed
//! reduction constants.  They are a deterministic implementation baseline;
//! accuracy certification is intentionally a separate Tribunal artifact.

#![forbid(unsafe_code)]

mod dd;
mod reduction;

use dd::Dd;

/// The one NaN representation returned for invalid operations.
pub const CANONICAL_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;
const CANONICAL_NAN: f64 = f64::from_bits(CANONICAL_NAN_BITS);
const SIGN: u64 = 1_u64 << 63;
const EXP: u64 = 0x7ff0_0000_0000_0000;
const FRAC: u64 = 0x000f_ffff_ffff_ffff;
const PI: f64 = f64::from_bits(0x4009_21fb_5444_2d18);
const HALF_PI: f64 = f64::from_bits(0x3ff9_21fb_5444_2d18);
const QUARTER_PI: f64 = f64::from_bits(0x3fe9_21fb_5444_2d18);
const LOG_MAX: f64 = 709.782_712_893_384;
const LOG_2_MAX: f64 = 710.475_860_073_943_9;
// exp(-746) is strictly below half the least positive binary64. Let scalbn
// perform the final ties-to-even rounding throughout the transition interval.
const EXP_ZERO_CUTOFF: f64 = -746.0;

#[inline]
const fn canonical_nan() -> f64 {
    CANONICAL_NAN
}

#[inline]
fn invalid(x: f64) -> bool {
    x.is_nan()
}

#[inline]
fn signed_zero(x: f64) -> f64 {
    f64::from_bits(x.to_bits() & SIGN)
}

/// Returns `x` with the sign bit of `sign`.
#[inline]
pub fn copysign(x: f64, sign: f64) -> f64 {
    f64::from_bits((x.to_bits() & !SIGN) | (sign.to_bits() & SIGN))
}

/// Absolute value, implemented in terms of the binary64 encoding.
#[inline]
pub fn abs(x: f64) -> f64 {
    f64::from_bits(x.to_bits() & !SIGN)
}

/// Truncation toward zero with no dependency on a platform rounding mode.
pub fn trunc(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    let bits = x.to_bits();
    let exponent = ((bits & EXP) >> 52) as i32 - 1023;
    if exponent < 0 {
        return signed_zero(x);
    }
    if exponent >= 52 || (bits & EXP) == EXP {
        return x;
    }
    let mask = (1_u64 << (52 - exponent as u32)) - 1;
    f64::from_bits(bits & !mask)
}

/// Floor with exact signed-zero handling.
pub fn floor(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x.is_infinite() || x == 0.0 {
        return x;
    }
    let t = trunc(x);
    if x < 0.0 && t != x { t - 1.0 } else { t }
}

/// Ceiling with exact signed-zero handling.
pub fn ceil(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x.is_infinite() || x == 0.0 {
        return x;
    }
    let t = trunc(x);
    if x > 0.0 && t != x { t + 1.0 } else { t }
}

/// Round to nearest, with ties away from zero (Lean's `Float.round` rule).
pub fn round(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x.is_infinite() || x == 0.0 {
        return x;
    }
    let integral = trunc(x);
    if abs(x - integral) < 0.5 {
        integral
    } else if x > 0.0 {
        integral + 1.0
    } else {
        integral - 1.0
    }
}

/// Decompose a finite non-zero number as `fraction * 2^exponent`, where the
/// magnitude of `fraction` is in `[0.5, 1)`.
pub fn frexp(x: f64) -> (f64, i32) {
    if invalid(x) {
        return (canonical_nan(), 0);
    }
    if x == 0.0 || x.is_infinite() {
        return (x, 0);
    }
    let sign = x.to_bits() & SIGN;
    let mut magnitude = x.to_bits() & !SIGN;
    let mut exponent = ((magnitude & EXP) >> 52) as i32;
    if exponent == 0 {
        // Normalize the subnormal without asking the platform to do it.
        let mut fraction = magnitude & FRAC;
        while fraction & (1_u64 << 52) == 0 {
            fraction <<= 1;
            exponent -= 1;
        }
        magnitude = fraction & FRAC;
        exponent += 1;
    } else {
        magnitude &= FRAC;
    }
    (
        f64::from_bits(sign | (1022_u64 << 52) | magnitude),
        exponent - 1022,
    )
}

/// Normalize a nonzero finite magnitude into a significand with a leading one
/// and its biased exponent (which can be negative for subnormal inputs).
fn normalized_significand(fraction: u64, encoded_exponent: u64, fraction_bits: u32) -> (u64, i64) {
    if encoded_exponent == 0 {
        let shift = fraction.leading_zeros() - (63 - fraction_bits);
        (fraction << shift, 1 - i64::from(shift))
    } else {
        ((1_u64 << fraction_bits) | fraction, encoded_exponent as i64)
    }
}

/// Scale an IEEE input by an exact power of two with one ties-to-even
/// rounding. Splitting a negative exponent across host multiplications can
/// round twice after the first multiplication enters the subnormal range.
/// This integer path also handles subnormal inputs, signed zeros and the
/// complete i32 exponent range without an exponent-sized loop.
fn scale_binary_bits(bits: u64, exponent: i32, fraction_bits: u32, exponent_bits: u32) -> u64 {
    let sign = bits & (1_u64 << (fraction_bits + exponent_bits));
    let fraction_mask = (1_u64 << fraction_bits) - 1;
    let exponent_mask = (1_u64 << exponent_bits) - 1;
    let fraction = bits & fraction_mask;
    let encoded_exponent = (bits >> fraction_bits) & exponent_mask;
    if encoded_exponent == exponent_mask {
        return if fraction == 0 {
            bits
        } else {
            (exponent_mask << fraction_bits) | (1 << (fraction_bits - 1))
        };
    }
    if encoded_exponent == 0 && fraction == 0 {
        return bits;
    }
    let (significand, encoded_exponent) =
        normalized_significand(fraction, encoded_exponent, fraction_bits);
    let scaled_exponent = encoded_exponent + i64::from(exponent);
    if scaled_exponent >= exponent_mask as i64 {
        return sign | (exponent_mask << fraction_bits);
    }
    if scaled_exponent > 0 {
        return sign | ((scaled_exponent as u64) << fraction_bits) | (significand & fraction_mask);
    }
    let shift = 1 - scaled_exponent;
    if shift > i64::from(fraction_bits + 1) {
        return sign;
    }
    let shift = shift as u32;
    let quotient = significand >> shift;
    let remainder = significand & ((1_u64 << shift) - 1);
    let halfway = 1_u64 << (shift - 1);
    let rounded =
        quotient + u64::from(remainder > halfway || (remainder == halfway && quotient & 1 != 0));
    sign | rounded
}

/// Scale binary64 by an exact power of two, rounding once at underflow.
pub fn scalbn(x: f64, exponent: i32) -> f64 {
    f64::from_bits(scale_binary_bits(x.to_bits(), exponent, 52, 11))
}

/// Round the square root in the input's own IEEE format. The square root of
/// every positive finite binary32 or binary64 input is normal, including
/// when its input is subnormal.
fn sqrt_binary_bits(bits: u64, fraction_bits: u32, exponent_bits: u32) -> u64 {
    let exponent_mask = (1_u64 << exponent_bits) - 1;
    let infinity = exponent_mask << fraction_bits;
    let sign = 1_u64 << (fraction_bits + exponent_bits);
    if bits & !sign == 0 || bits == infinity {
        return bits;
    }
    if bits & sign != 0 || bits > infinity {
        return infinity | (1 << (fraction_bits - 1));
    }
    let fraction = bits & ((1_u64 << fraction_bits) - 1);
    let (significand, biased) =
        normalized_significand(fraction, bits >> fraction_bits, fraction_bits);
    let bias = (exponent_mask >> 1) as i64;
    let exponent = biased - bias;

    // The exact root in units of one result ulp is sqrt(radicand).
    // For floor root r, the midpoint squared is r*r + r + 1/4.
    // An integer radicand therefore rounds up exactly when the remainder exceeds r.
    let radicand = u128::from(significand) << (fraction_bits + exponent.rem_euclid(2) as u32);
    let root = radicand.isqrt();
    let rounded = root + u128::from(radicand - root * root > root);
    let result_exponent = exponent.div_euclid(2) + bias;
    (((result_exponent - 1) as u64) << fraction_bits) + rounded as u64
}

/// Correctly rounded binary64 square root, including signed zero.
pub fn sqrt(x: f64) -> f64 {
    f64::from_bits(sqrt_binary_bits(x.to_bits(), 52, 11))
}

fn reduce_quadrant(x: f64) -> (f64, f64, i32) {
    let (quadrant, head, tail) = reduction::rem_pio2(x);
    (head, tail, quadrant & 3)
}

fn sin_kernel(x: f64, tail: f64) -> f64 {
    let z = x * x;
    let w = z * z;
    let r = 8.333_333_333_322_49e-3
        + z * (-1.984_126_982_985_795e-4 + z * 2.755_731_370_707_006_8e-6)
        + z * w * (-2.505_076_025_340_686_3e-8 + z * 1.589_690_995_211_55e-10);
    let v = z * x;
    if tail == 0.0 {
        x + v * (-1.666_666_666_666_663_2e-1 + z * r)
    } else {
        x - ((z * (0.5 * tail - v * r) - tail) + v * 1.666_666_666_666_663_2e-1)
    }
}

fn cos_kernel(x: f64, tail: f64) -> f64 {
    let z = x * x;
    let w = z * z;
    let r = z
        * (4.166_666_666_666_66e-2
            + z * (-1.388_888_888_887_411e-3 + z * 2.480_158_728_947_673e-5))
        + w * w
            * (-2.755_731_435_139_066e-7
                + z * (2.087_572_321_298_175e-9 - z * 1.135_964_755_778_819_5e-11));
    let half_z = 0.5 * z;
    let head = 1.0 - half_z;
    head + (((1.0 - head) - half_z) + (z * r - x * tail))
}

/// Sine with fixed range reduction and polynomial evaluation.
pub fn sin(x: f64) -> f64 {
    if invalid(x) || x.is_infinite() {
        return canonical_nan();
    }
    if x == 0.0 {
        return x;
    }
    let (r, tail, q) = reduce_quadrant(x);
    match q {
        0 => sin_kernel(r, tail),
        1 => cos_kernel(r, tail),
        2 => -sin_kernel(r, tail),
        _ => -cos_kernel(r, tail),
    }
}

/// Cosine with fixed range reduction and polynomial evaluation.
pub fn cos(x: f64) -> f64 {
    if invalid(x) || x.is_infinite() {
        return canonical_nan();
    }
    let (r, tail, q) = reduce_quadrant(x);
    match q {
        0 => cos_kernel(r, tail),
        1 => -sin_kernel(r, tail),
        2 => -cos_kernel(r, tail),
        _ => sin_kernel(r, tail),
    }
}

/// Tangent with the same reduction as [`sin`] and [`cos`], evaluated in
/// double-double precision before the final division.
pub fn tan(x: f64) -> f64 {
    if invalid(x) || x.is_infinite() {
        return canonical_nan();
    }
    if x == 0.0 || abs(x) < f64::from_bits(0x3c80_0000_0000_0000) {
        return x;
    }
    let (r, tail, q) = reduce_quadrant(x);
    let (s, c) = dd::sin_cos(Dd::quick_two_sum(r, tail));
    if q & 1 == 0 {
        s.div(c).to_f64()
    } else {
        c.div(s).neg().to_f64()
    }
}

/// Arctangent with double-double reduction and series evaluation.
pub fn atan(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x.is_infinite() {
        return copysign(HALF_PI, x);
    }
    if x == 0.0 {
        return x;
    }
    let result = dd::atan_pos(Dd::from_f64(abs(x))).to_f64();
    copysign(result, x)
}

/// Two-argument arctangent with IEEE signed-zero quadrant rules and
/// scale-safe double-double ratio evaluation.
pub fn atan2(y: f64, x: f64) -> f64 {
    if invalid(x) || invalid(y) {
        return canonical_nan();
    }
    if y == 0.0 {
        if x.is_sign_negative() {
            return copysign(PI, y);
        }
        return y;
    }
    if x == 0.0 {
        return copysign(HALF_PI, y);
    }
    if x.is_infinite() && y.is_infinite() {
        return match (x.is_sign_negative(), y.is_sign_negative()) {
            (false, false) => QUARTER_PI,
            (false, true) => -QUARTER_PI,
            (true, false) => 3.0 * QUARTER_PI,
            (true, true) => -3.0 * QUARTER_PI,
        };
    }
    if x.is_infinite() {
        return if x.is_sign_negative() {
            copysign(PI, y)
        } else {
            copysign(0.0, y)
        };
    }
    if y.is_infinite() {
        return copysign(HALF_PI, y);
    }
    let ay = abs(y);
    let ax = abs(x);
    let (my, ey) = frexp(ay);
    let (mx, ex) = frexp(ax);
    let delta = ey - ex;
    if delta < -60 {
        // At |y/x| < 2^-59 the cubic correction is negligible. Divide
        // directly so a subnormal quotient rounds only once. Rounding the
        // normalized ratio first can put it on the wrong side of a tie.
        let mag = if x < 0.0 { PI } else { ay / ax };
        return copysign(mag, y);
    }
    let angle = if delta > 60 {
        dd::HALF_PI
    } else {
        let ys = scalbn(my, delta);
        dd::atan_pos(Dd::from_f64(ys).div(Dd::from_f64(mx)))
    };
    let mag = if x < 0.0 {
        dd::PI.sub(angle).to_f64()
    } else {
        angle.to_f64()
    };
    copysign(mag, y)
}

/// Arcsine, evaluated through double-double `sqrt((1 - x)(1 + x))` and `atan`.
pub fn asin(x: f64) -> f64 {
    if invalid(x) || abs(x) > 1.0 {
        return canonical_nan();
    }
    if x == 0.0 {
        return x;
    }
    let a = abs(x);
    if a < f64::from_bits(0x3e30_0000_0000_0000) {
        return x;
    }
    if a == 1.0 {
        return copysign(HALF_PI, x);
    }
    let rad = Dd::two_sum(1.0, -a).mul(Dd::two_sum(1.0, a));
    let root = rad.sqrt();
    let angle = dd::atan_pos(Dd::from_f64(a).div(root)).to_f64();
    copysign(angle, x)
}

/// Arccosine, preserving the exact endpoint conventions and double-double accuracy.
pub fn acos(x: f64) -> f64 {
    if invalid(x) || abs(x) > 1.0 {
        return canonical_nan();
    }
    if x == 1.0 {
        return 0.0;
    }
    if x == -1.0 {
        return PI;
    }
    if x == 0.0 {
        return HALF_PI;
    }
    let a = abs(x);
    let rad = Dd::two_sum(1.0, -a).mul(Dd::two_sum(1.0, a));
    let root = rad.sqrt();
    // Divide the smaller magnitude by the larger. Near zero, root / a
    // can overflow even the split used to refine a finite quotient.
    // Near one, keep the small angle directly to avoid cancellation.
    let angle = if a < root.hi {
        dd::HALF_PI.sub(dd::atan_pos(Dd::from_f64(a).div(root)))
    } else {
        dd::atan_pos(root.div(Dd::from_f64(a)))
    };
    if x < 0.0 {
        dd::PI.sub(angle).to_f64()
    } else {
        angle.to_f64()
    }
}

/// Exponential with 106-bit `ln(2)` reduction and double-double Taylor kernel.
pub fn exp(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x == f64::INFINITY {
        return f64::INFINITY;
    }
    if x == f64::NEG_INFINITY {
        return 0.0;
    }
    if x > LOG_MAX {
        return f64::INFINITY;
    }
    if x <= EXP_ZERO_CUTOFF {
        return 0.0;
    }
    dd::exp_to_f64(Dd::from_f64(x))
}

/// Base-two exponential with exact integer fast path and double-double kernel.
pub fn exp2(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x >= 1024.0 {
        return f64::INFINITY;
    }
    if x <= -1075.0 {
        return 0.0;
    }
    if trunc(x) == x {
        return scalbn(1.0, x as i32);
    }
    let exponent = round(x);
    let fraction = x - exponent;
    let arg = dd::LN2.mul_f64(fraction);
    let m = Dd::ONE.add(dd::expm1_small(arg));
    scalbn(m.to_f64(), exponent as i32)
}

/// Exponential minus one, using double-double evaluation without cancellation.
pub fn expm1(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x == 0.0 {
        return x;
    }
    if x == f64::INFINITY || x > LOG_MAX {
        return f64::INFINITY;
    }
    if x > 40.0 {
        return exp(x);
    }
    if x < -40.0 {
        return -1.0;
    }
    dd::expm1_dd(Dd::from_f64(x)).to_f64()
}

/// Natural logarithm through binary decomposition and double-double atanh series.
pub fn log(x: f64) -> f64 {
    if invalid(x) || x < 0.0 {
        return canonical_nan();
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x == f64::INFINITY {
        return f64::INFINITY;
    }
    dd::log_f64(x).to_f64()
}

/// Base-two logarithm.
pub fn log2(x: f64) -> f64 {
    if invalid(x) || x < 0.0 {
        return canonical_nan();
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x == f64::INFINITY {
        return f64::INFINITY;
    }
    let (fraction, exponent) = frexp(x);
    if fraction == 0.5 {
        return (exponent - 1) as f64;
    }
    dd::log_f64(x).mul(dd::INV_LN2).to_f64()
}

/// Base-ten logarithm.
pub fn log10(x: f64) -> f64 {
    if invalid(x) || x < 0.0 {
        return canonical_nan();
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x == f64::INFINITY {
        return f64::INFINITY;
    }
    dd::log_f64(x).mul(dd::INV_LN10).to_f64()
}

/// Logarithm of one plus x, with cancellation-safe double-double evaluation.
pub fn log1p(x: f64) -> f64 {
    if invalid(x) || x < -1.0 {
        return canonical_nan();
    }
    if x == -1.0 {
        return f64::NEG_INFINITY;
    }
    if x == 0.0 || x == f64::INFINITY {
        return x;
    }
    dd::log1p_dd(Dd::from_f64(x)).to_f64()
}

/// Hyperbolic sine in double-double precision across the full finite domain.
pub fn sinh(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x == 0.0 || x.is_infinite() {
        return x;
    }
    let a = abs(x);
    let value = if a <= 0.35 {
        // (e^a - e^-a) / 2 = (expm1(a) + expm1(a) / (expm1(a) + 1)) / 2, zero cancellation.
        let t = dd::expm1_small(Dd::from_f64(a));
        t.add(t.div(t.add_f64(1.0))).mul_f64(0.5).to_f64()
    } else if a <= 38.0 {
        let e = dd::exp_val(Dd::from_f64(a));
        e.sub(Dd::ONE.div(e)).mul_f64(0.5).to_f64()
    } else if a <= LOG_2_MAX {
        // Above 38, exp(-2a) < 2^-109 so sinh(a) = exp(a - ln 2) to > 105 bits
        // without approaching Veltkamp split overflow in `1 / exp(a)`.
        dd::exp_to_f64(Dd::from_f64(a).sub(dd::LN2))
    } else {
        f64::INFINITY
    };
    copysign(value, x)
}

/// Hyperbolic cosine in double-double precision across the full finite domain.
pub fn cosh(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    let a = abs(x);
    if a > LOG_2_MAX {
        return f64::INFINITY;
    }
    if a > 38.0 {
        return dd::exp_to_f64(Dd::from_f64(a).sub(dd::LN2));
    }
    let e = dd::exp_val(Dd::from_f64(a));
    e.add(Dd::ONE.div(e)).mul_f64(0.5).to_f64()
}

/// Hyperbolic tangent in double-double precision.
pub fn tanh(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x == 0.0 {
        return x;
    }
    let a = abs(x);
    if a > 20.0 {
        return copysign(1.0, x);
    }
    let e = dd::expm1_dd(Dd::from_f64(2.0 * a));
    copysign(e.div(e.add_f64(2.0)).to_f64(), x)
}

/// Inverse hyperbolic sine in double-double precision.
pub fn asinh(x: f64) -> f64 {
    if invalid(x) || x.is_infinite() || x == 0.0 {
        return if invalid(x) { canonical_nan() } else { x };
    }
    let a = abs(x);
    let value = if a < f64::from_bits(0x3e30_0000_0000_0000) {
        a
    } else if a < 0.5 {
        let a2 = Dd::two_prod(a, a);
        let denom = Dd::ONE.add(Dd::ONE.add(a2).sqrt());
        dd::log1p_dd(Dd::from_f64(a).add(a2.div(denom))).to_f64()
    } else if a > 268_435_456.0 {
        dd::log_f64(a).add(dd::LN2).to_f64()
    } else {
        let a2 = Dd::two_prod(a, a);
        dd::log_dd(Dd::from_f64(a).add(a2.add_f64(1.0).sqrt())).to_f64()
    };
    copysign(value, x)
}

/// Inverse hyperbolic cosine in double-double precision.
pub fn acosh(x: f64) -> f64 {
    if invalid(x) || x < 1.0 {
        return canonical_nan();
    }
    if x == 1.0 {
        return 0.0;
    }
    if x == f64::INFINITY {
        return x;
    }
    if x < 2.0 {
        let t = x - 1.0;
        let rad = Dd::two_prod(t, x + 1.0);
        dd::log1p_dd(Dd::from_f64(t).add(rad.sqrt())).to_f64()
    } else if x > 268_435_456.0 {
        dd::log_f64(x).add(dd::LN2).to_f64()
    } else {
        let rad = Dd::two_sum(x, -1.0).mul(Dd::two_sum(x, 1.0));
        dd::log_dd(Dd::from_f64(x).add(rad.sqrt())).to_f64()
    }
}

/// Inverse hyperbolic tangent in double-double precision.
pub fn atanh(x: f64) -> f64 {
    if invalid(x) || abs(x) > 1.0 {
        return canonical_nan();
    }
    if x == 1.0 {
        return f64::INFINITY;
    }
    if x == -1.0 {
        return f64::NEG_INFINITY;
    }
    if x == 0.0 {
        return x;
    }
    let a = abs(x);
    let mag = if a < f64::from_bits(0x3e30_0000_0000_0000) {
        a
    } else {
        let arg = Dd::from_f64(2.0 * a).div(Dd::two_sum(1.0, -a));
        dd::log1p_dd(arg).mul_f64(0.5).to_f64()
    };
    copysign(mag, x)
}

/// Real cube root using a fixed Newton schedule.
pub fn cbrt(x: f64) -> f64 {
    if invalid(x) || x.is_infinite() || x == 0.0 {
        return if invalid(x) { canonical_nan() } else { x };
    }
    let a = abs(x);
    let (m, e) = frexp(a);
    let binary_exponent = e - 1;
    if m == 0.5 && binary_exponent % 3 == 0 {
        return copysign(scalbn(1.0, binary_exponent / 3), x);
    }
    let q = e.div_euclid(3);
    let r = e.rem_euclid(3);
    let mut y = if r == 0 {
        0.896 * m + 0.34
    } else if r == 1 {
        1.13 * m + 0.42
    } else {
        1.42 * m + 0.53
    };
    let scaled = scalbn(m, r);
    for _ in 0..8 {
        y = (2.0 * y + scaled / (y * y)) / 3.0;
    }
    // One double-double Newton refinement brings cbrt within ~0.501 ULP.
    let y_dd = Dd::from_f64(y);
    let y2 = y_dd.mul(y_dd);
    let rem = Dd::from_f64(scaled).sub(y2.mul(y_dd));
    let refined = y_dd.add(rem.div(y2.mul_f64(3.0))).to_f64();
    copysign(scalbn(refined, q), x)
}

fn is_integral(x: f64) -> bool {
    x.is_finite() && trunc(x) == x
}

fn odd_integer(x: f64) -> bool {
    if !is_integral(x) || abs(x) >= 9_007_199_254_740_992.0 {
        return false;
    }
    (abs(x) as u64) & 1 == 1
}

/// Power with specified negative-base, integer-exponent, and double-double
/// precision behavior (<= 1 ULP across the finite domain).
pub fn pow(x: f64, y: f64) -> f64 {
    // IEEE-754 / C99 / Lean 4 `Float.pow` identities hold even when the
    // other operand is NaN: `x^0 = 1` and `1^y = 1`.
    if y == 0.0 {
        return 1.0;
    }
    if x == 1.0 {
        return 1.0;
    }
    if invalid(x) || invalid(y) {
        return canonical_nan();
    }
    if x == -1.0 && y.is_infinite() {
        return 1.0;
    }
    if y.is_infinite() {
        // IEEE pow treats an infinite exponent as a limit in the magnitude of
        // the base.  In particular, -2 raised to +infinity is +infinity, not
        // the negative-base/non-integral-exponent domain error below.
        let magnitude = abs(x);
        return if (magnitude > 1.0) == y.is_sign_positive() {
            f64::INFINITY
        } else {
            0.0
        };
    }
    if x == f64::INFINITY {
        return if y < 0.0 { 0.0 } else { f64::INFINITY };
    }
    if x == f64::NEG_INFINITY {
        // Once the base has reached negative infinity, the real-valued limit
        // is defined by its magnitude even for a finite fractional exponent.
        // An odd integral exponent is the only case that carries the sign.
        return if y < 0.0 {
            copysign(0.0, if odd_integer(y) { -1.0 } else { 1.0 })
        } else {
            copysign(f64::INFINITY, if odd_integer(y) { -1.0 } else { 1.0 })
        };
    }
    if x == 0.0 {
        if y < 0.0 {
            return if odd_integer(y) {
                copysign(f64::INFINITY, x)
            } else {
                f64::INFINITY
            };
        }
        return if odd_integer(y) { x } else { 0.0 };
    }
    if y == 1.0 {
        return x;
    }
    if y == -1.0 {
        return 1.0 / x;
    }
    if y == 2.0 {
        return x * x;
    }
    if x < 0.0 && !is_integral(y) {
        return canonical_nan();
    }
    let sign = if x < 0.0 && odd_integer(y) { -1.0 } else { 1.0 };
    let ax = abs(x);
    if ax == 1.0 {
        return copysign(1.0, sign);
    }
    if y == 0.5 && x >= 0.0 {
        return sqrt(ax);
    }

    // Huge exponents where |y * ln(ax)| cannot be finite bypass Veltkamp split
    // (smallest possible |ln(ax)| for ax != 1 is ~1.11e-16, so |y| > 1e20 guarantees
    // |y * ln(ax)| > 11_000 >> 746).
    if abs(y) > 1.0e20 {
        let mag = if (ax > 1.0) == (y > 0.0) {
            f64::INFINITY
        } else {
            0.0
        };
        return copysign(mag, sign);
    }

    // Exact power-of-two bases compute `base_exp * y` in exact double-double
    // so fractional exponents with large `|base_exp * y|` never lose low bits.
    let (m, e) = frexp(ax);
    if m == 0.5 {
        let base_exp = (e - 1) as f64;
        let scaled = Dd::two_prod(base_exp, y);
        return copysign(dd::exp2_to_f64(scaled), sign);
    }

    // Small integer exponents use scaled double-double binary exponentiation.
    if is_integral(y) && abs(y) <= 64.0 {
        let mag = dd::pow_scaled_small_u64(m, e, abs(y) as u64, y < 0.0);
        return copysign(mag, sign);
    }

    let ln_ax = dd::log_f64(ax);
    let prod = ln_ax.mul_f64(y);
    copysign(dd::exp_to_f64(prod), sign)
}

/// Stable `sqrt(x*x + y*y)` in double-double precision without overflow or
/// spurious underflow (<= 1 ULP everywhere).
pub fn hypot(x: f64, y: f64) -> f64 {
    if x.is_infinite() || y.is_infinite() {
        return f64::INFINITY;
    }
    if invalid(x) || invalid(y) {
        return canonical_nan();
    }
    let a = abs(x);
    let b = abs(y);
    let (hi, lo) = if a >= b { (a, b) } else { (b, a) };
    if hi == 0.0 {
        return 0.0;
    }
    let (_, e) = frexp(hi);
    let hs = scalbn(hi, -e);
    let ls = scalbn(lo, -e);
    if ls < f64::from_bits(0x3c80_0000_0000_0000) {
        return hi;
    }
    let sum_sq = Dd::two_prod(hs, hs).add(Dd::two_prod(ls, ls));
    scalbn(sum_sq.sqrt().to_f64(), e)
}

/// IEEE 754-2019 `minimum`: propagates NaN (canonicalized) and orders `-0.0 < +0.0`.
pub fn minimum(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        return canonical_nan();
    }
    if a == b {
        return if (a.to_bits() & SIGN) != 0 { a } else { b };
    }
    if a < b { a } else { b }
}

/// IEEE 754-2019 `minimumNumber`: prefers non-NaN operand and orders `-0.0 < +0.0`.
pub fn minimum_number(a: f64, b: f64) -> f64 {
    if a.is_nan() && b.is_nan() {
        return canonical_nan();
    }
    if a.is_nan() {
        return b;
    }
    if b.is_nan() {
        return a;
    }
    if a == b {
        return if (a.to_bits() & SIGN) != 0 { a } else { b };
    }
    if a < b { a } else { b }
}

/// IEEE 754-2019 `maximum`: propagates NaN (canonicalized) and orders `+0.0 > -0.0`.
pub fn maximum(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        return canonical_nan();
    }
    if a == b {
        return if (a.to_bits() & SIGN) != 0 { b } else { a };
    }
    if a > b { a } else { b }
}

/// IEEE 754-2019 `maximumNumber`: prefers non-NaN operand and orders `+0.0 > -0.0`.
pub fn maximum_number(a: f64, b: f64) -> f64 {
    if a.is_nan() && b.is_nan() {
        return canonical_nan();
    }
    if a.is_nan() {
        return b;
    }
    if b.is_nan() {
        return a;
    }
    if a == b {
        return if (a.to_bits() & SIGN) != 0 { b } else { a };
    }
    if a > b { a } else { b }
}

fn shift_right_sticky_u128(val: u128, shift: u32) -> u128 {
    if shift == 0 {
        return val;
    }
    if shift >= 128 {
        return u128::from(val != 0);
    }
    let shifted = val >> shift;
    let mask = (1u128 << shift) - 1;
    shifted | u128::from((val & mask) != 0)
}

/// Bit-exact IEEE 754-2008 software fused multiply-add (`a * b + c`) with a
/// single round-to-nearest-even step for any binary IEEE format up to binary64.
fn fma_binary_bits(a_bits: u64, b_bits: u64, c_bits: u64, mant_bits: u32, exp_bits: u32) -> u64 {
    let sign_shift = mant_bits + exp_bits;
    let sign_mask = 1u64 << sign_shift;
    let exp_mask = ((1u64 << exp_bits) - 1) << mant_bits;
    let frac_mask = (1u64 << mant_bits) - 1;
    let bias = (1i32 << (exp_bits - 1)) - 1;
    let max_biased_exp = ((1u64 << exp_bits) - 1) as i32;
    let qnan = exp_mask | (1u64 << (mant_bits - 1));

    let decode_special = |bits: u64| -> (bool, i32, u64) {
        let s = (bits & sign_mask) != 0;
        let e = ((bits & exp_mask) >> mant_bits) as i32;
        let f = bits & frac_mask;
        (s, e, f)
    };

    let (sa, ea, fa) = decode_special(a_bits);
    let (sb, eb, fb) = decode_special(b_bits);
    let (sc, ec, fc) = decode_special(c_bits);

    let a_nan = ea == max_biased_exp && fa != 0;
    let b_nan = eb == max_biased_exp && fb != 0;
    let c_nan = ec == max_biased_exp && fc != 0;
    if a_nan || b_nan || c_nan {
        return qnan;
    }

    let a_inf = ea == max_biased_exp && fa == 0;
    let b_inf = eb == max_biased_exp && fb == 0;
    let c_inf = ec == max_biased_exp && fc == 0;
    let a_zero = ea == 0 && fa == 0;
    let b_zero = eb == 0 && fb == 0;
    let c_zero = ec == 0 && fc == 0;
    let prod_sign = sa ^ sb;

    if a_inf || b_inf {
        if a_zero || b_zero {
            return qnan;
        }
        if c_inf && sc != prod_sign {
            return qnan;
        }
        return (u64::from(prod_sign) << sign_shift) | exp_mask;
    }
    if c_inf {
        return c_bits;
    }
    if a_zero || b_zero {
        if c_zero {
            let zsign = prod_sign && sc;
            return u64::from(zsign) << sign_shift;
        }
        return c_bits;
    }

    // Normalize a, b into sig * 2^exp with MSB at bit `mant_bits`.
    let norm = |e: i32, f: u64| -> (i32, u64) {
        if e == 0 {
            let lz = f.leading_zeros() as i32 - (63 - mant_bits as i32);
            ((1 - bias) - (mant_bits as i32) - lz, f << (lz as u32))
        } else {
            ((e - bias) - (mant_bits as i32), (1u64 << mant_bits) | f)
        }
    };

    let (ea_u, ma) = norm(ea, fa);
    let (eb_u, mb) = norm(eb, fb);
    let mut p_sig: u128 = u128::from(ma) * u128::from(mb);
    let mut p_exp: i32 = ea_u + eb_u;

    // Position product MSB at bit 115 (12 bits of headroom below bit 127).
    let target_msb: u32 = 115;
    let p_msb = 127 - p_sig.leading_zeros();
    if p_msb < target_msb {
        let sh = target_msb - p_msb;
        p_sig <<= sh;
        p_exp -= sh as i32;
    } else if p_msb > target_msb {
        let sh = p_msb - target_msb;
        p_sig = shift_right_sticky_u128(p_sig, sh);
        p_exp += sh as i32;
    }

    let (res_sign, mut res_sig, mut res_exp) = if c_zero {
        (prod_sign, p_sig, p_exp)
    } else {
        let (ec_u, mc) = norm(ec, fc);
        let c_shift = target_msb - mant_bits;
        let c_sig: u128 = u128::from(mc) << c_shift;
        let c_exp: i32 = ec_u - c_shift as i32;

        let (hi_sign, hi_sig, lo_sign, lo_sig, base_exp) = if p_exp >= c_exp {
            let diff = (p_exp - c_exp) as u32;
            (
                prod_sign,
                p_sig,
                sc,
                shift_right_sticky_u128(c_sig, diff),
                p_exp,
            )
        } else {
            let diff = (c_exp - p_exp) as u32;
            (
                sc,
                c_sig,
                prod_sign,
                shift_right_sticky_u128(p_sig, diff),
                c_exp,
            )
        };

        if hi_sign == lo_sign {
            (hi_sign, hi_sig + lo_sig, base_exp)
        } else if hi_sig == lo_sig {
            // Exact cancellation under round-to-nearest-even produces +0.0.
            return 0;
        } else if hi_sig > lo_sig {
            (hi_sign, hi_sig - lo_sig, base_exp)
        } else {
            (lo_sign, lo_sig - hi_sig, base_exp)
        }
    };

    // Normalize res_sig so MSB sits at bit `mant_bits + 3` (guard, round, sticky).
    let r_msb = 127 - res_sig.leading_zeros();
    let keep_msb = mant_bits + 3;
    if r_msb > keep_msb {
        let sh = r_msb - keep_msb;
        res_sig = shift_right_sticky_u128(res_sig, sh);
        res_exp += sh as i32;
    } else if r_msb < keep_msb {
        let sh = keep_msb - r_msb;
        res_sig <<= sh;
        res_exp -= sh as i32;
    }

    // Mathematical value is now `res_sig * 2^res_exp` with `res_sig` in `[2^(m+3), 2^(m+4))`.
    // Normal unbiased exponent is `unbiased = res_exp + mant_bits + 3`.
    let unbiased = res_exp + (mant_bits as i32) + 3;
    let biased = unbiased + bias;
    let sign_out = u64::from(res_sign) << sign_shift;

    if biased >= max_biased_exp {
        return sign_out | exp_mask;
    }

    let (mut final_biased, final_sig) = if biased <= 0 {
        let sub_shift = (1 - biased) as u32;
        (0i32, shift_right_sticky_u128(res_sig, sub_shift))
    } else {
        (biased, res_sig)
    };

    // Round-to-nearest-even using bottom 3 bits (guard=bit 2, round=bit 1, sticky=bit 0).
    let mut mant = (final_sig >> 3) as u64;
    let rem = (final_sig & 0b111) as u64;
    if rem > 4 || (rem == 4 && (mant & 1) != 0) {
        mant += 1;
        if final_biased == 0 {
            if mant == (1u64 << mant_bits) {
                final_biased = 1;
                mant = 0;
            }
        } else if mant == (1u64 << (mant_bits + 1)) {
            mant >>= 1;
            final_biased += 1;
            if final_biased >= max_biased_exp {
                return sign_out | exp_mask;
            }
        }
    }

    if final_biased == 0 {
        sign_out | (mant & frac_mask)
    } else {
        sign_out | ((final_biased as u64) << mant_bits) | (mant & frac_mask)
    }
}

/// Bit-exact deterministic IEEE 754-2008 fused multiply-add (`a * b + c`) with
/// single rounding and no platform-libm or hardware-FMA dependence.
pub fn fma(a: f64, b: f64, c: f64) -> f64 {
    f64::from_bits(fma_binary_bits(
        a.to_bits(),
        b.to_bits(),
        c.to_bits(),
        52,
        11,
    ))
}

/// Deterministic f32 entry points use the binary64 implementation then round
/// exactly once at the public boundary.
pub mod f32 {
    macro_rules! unary {
        ($($name:ident),+ $(,)?) => { $(pub fn $name(x: f32) -> f32 { super::$name(x as f64) as f32 })+ };
    }
    unary!(
        sin, cos, tan, asin, acos, atan, sinh, cosh, tanh, asinh, acosh, atanh, exp, exp2, expm1,
        log, log2, log10, log1p, cbrt, floor, ceil, trunc, round
    );
    const CANONICAL_NAN32_BITS: u32 = 0x7fc0_0000;
    const SIGN32: u32 = 1u32 << 31;

    pub fn minimum(a: f32, b: f32) -> f32 {
        if a.is_nan() || b.is_nan() {
            return f32::from_bits(CANONICAL_NAN32_BITS);
        }
        if a == b {
            return if (a.to_bits() & SIGN32) != 0 { a } else { b };
        }
        if a < b { a } else { b }
    }
    pub fn minimum_number(a: f32, b: f32) -> f32 {
        if a.is_nan() && b.is_nan() {
            return f32::from_bits(CANONICAL_NAN32_BITS);
        }
        if a.is_nan() {
            return b;
        }
        if b.is_nan() {
            return a;
        }
        if a == b {
            return if (a.to_bits() & SIGN32) != 0 { a } else { b };
        }
        if a < b { a } else { b }
    }
    pub fn maximum(a: f32, b: f32) -> f32 {
        if a.is_nan() || b.is_nan() {
            return f32::from_bits(CANONICAL_NAN32_BITS);
        }
        if a == b {
            return if (a.to_bits() & SIGN32) != 0 { b } else { a };
        }
        if a > b { a } else { b }
    }
    pub fn maximum_number(a: f32, b: f32) -> f32 {
        if a.is_nan() && b.is_nan() {
            return f32::from_bits(CANONICAL_NAN32_BITS);
        }
        if a.is_nan() {
            return b;
        }
        if b.is_nan() {
            return a;
        }
        if a == b {
            return if (a.to_bits() & SIGN32) != 0 { b } else { a };
        }
        if a > b { a } else { b }
    }
    /// Bit-exact deterministic IEEE 754-2008 binary32 fused multiply-add.
    pub fn fma(a: f32, b: f32, c: f32) -> f32 {
        f32::from_bits(super::fma_binary_bits(
            u64::from(a.to_bits()),
            u64::from(b.to_bits()),
            u64::from(c.to_bits()),
            23,
            8,
        ) as u32)
    }
    /// Absolute value by binary32 sign-bit clearing.
    pub fn abs(x: f32) -> f32 {
        f32::from_bits(x.to_bits() & !(1_u32 << 31))
    }
    /// Copy a binary32 sign bit without delegating to platform math.
    pub fn copysign(x: f32, sign: f32) -> f32 {
        f32::from_bits((x.to_bits() & !(1_u32 << 31)) | (sign.to_bits() & (1_u32 << 31)))
    }
    /// Correctly rounded binary32 square root.
    pub fn sqrt(x: f32) -> f32 {
        f32::from_bits(super::sqrt_binary_bits(u64::from(x.to_bits()), 23, 8) as u32)
    }
    /// Binary32 decomposition through the owned binary64 bit-level routine.
    pub fn frexp(x: f32) -> (f32, i32) {
        let (fraction, exponent) = super::frexp(x as f64);
        (fraction as f32, exponent)
    }
    /// Scale directly in the binary32 format, including ties at underflow.
    pub fn scalbn(x: f32, exponent: i32) -> f32 {
        f32::from_bits(super::scale_binary_bits(u64::from(x.to_bits()), exponent, 23, 8) as u32)
    }
    pub fn atan2(y: f32, x: f32) -> f32 {
        let angle = super::atan2(y as f64, x as f64) as f32;
        let magnitude = abs(angle);
        if x > 0.0 && magnitude > 0.0 && magnitude <= f32::MIN_POSITIVE {
            // For a subnormal ratio exactly halfway between two binary32
            // values, atan(r) is just below r in magnitude. Binary64 loses
            // that cubic correction. The midpoint times x is exact here
            // (at most 24 + 24 significant bits), so distinguish a true
            // midpoint from a nearby ratio before undoing an upward tie.
            let lower = magnitude.next_down();
            let midpoint = (f64::from(lower) + f64::from(magnitude)) * 0.5;
            if midpoint * f64::from(x) == f64::from(abs(y)) {
                return copysign(lower, y);
            }
        }
        angle
    }
    pub fn pow(x: f32, y: f32) -> f32 {
        super::pow(x as f64, y as f64) as f32
    }
    pub fn hypot(x: f32, y: f32) -> f32 {
        super::hypot(x as f64, y as f64) as f32
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn same_bits(a: f64, b: f64) {
        assert_eq!(a.to_bits(), b.to_bits());
    }
    fn close(a: f64, b: f64, tolerance: f64) {
        assert!(abs(a - b) <= tolerance, "{a:?} != {b:?}");
    }
    fn ulp_distance(a: f64, b: f64) -> u64 {
        let ordered = |x: f64| {
            let bits = x.to_bits();
            if bits & SIGN == 0 { bits | SIGN } else { !bits }
        };
        ordered(a).abs_diff(ordered(b))
    }

    #[test]
    fn special_values_and_signed_zero_are_specified() {
        same_bits(sin(-0.0), -0.0);
        same_bits(tan(-0.0), -0.0);
        same_bits(sqrt(-0.0), -0.0);
        same_bits(floor(-0.0), -0.0);
        assert_eq!(asin(2.0).to_bits(), CANONICAL_NAN_BITS);
        assert_eq!(log(-1.0).to_bits(), CANONICAL_NAN_BITS);
        assert_eq!(pow(-2.0, 0.5).to_bits(), CANONICAL_NAN_BITS);
        assert_eq!(atan2(-0.0, -1.0).to_bits(), (-PI).to_bits());
    }

    #[test]
    fn square_roots_round_in_the_result_format() {
        for (bits, expected) in [
            (0x0000_0000_0000_0001, 0x1e60_0000_0000_0000),
            (0x0000_0000_0000_0002, 0x1e66_a09e_667f_3bcd),
            (0x000f_ffff_ffff_ffff, 0x1fff_ffff_ffff_ffff),
            (0x0010_0000_0000_0000, 0x2000_0000_0000_0000),
            (0x4000_0000_0000_0000, 0x3ff6_a09e_667f_3bcd),
            (0x4008_0000_0000_0000, 0x3ffb_b67a_e858_4caa),
            (0x400f_ffff_ffff_ffff, 0x3fff_ffff_ffff_ffff),
            (0x4010_0000_0000_0001, 0x4000_0000_0000_0000),
            (0x7fef_ffff_ffff_ffff, 0x5fef_ffff_ffff_ffff),
        ] {
            assert_eq!(sqrt(f64::from_bits(bits)).to_bits(), expected);
        }
        for (bits, expected) in [
            (0x0000_0001, 0x1a35_04f3),
            (0x0000_0002, 0x1a80_0000),
            (0x007f_ffff, 0x1fff_ffff),
            (0x0080_0000, 0x2000_0000),
            (0x4000_0000, 0x3fb5_04f3),
            (0x4040_0000, 0x3fdd_b3d7),
            (0x407f_ffff, 0x3fff_ffff),
            (0x4080_0001, 0x4000_0000),
            (0x7f7f_ffff, 0x5f7f_ffff),
        ] {
            assert_eq!(f32::sqrt(f32::from_bits(bits)).to_bits(), expected);
        }
    }

    #[test]
    fn exp_rounds_through_the_smallest_subnormal() {
        // Adjacent binary64 inputs straddle log(2^-1075).
        assert_eq!(exp(f64::from_bits(0xc087_4910_d52d_3052)).to_bits(), 0);
        assert_eq!(exp(f64::from_bits(0xc087_4910_d52d_3051)).to_bits(), 1);
        assert_eq!(exp(-745.0).to_bits(), 1);
    }

    #[test]
    fn scaling_rounds_once_at_subnormal_ties_and_handles_extreme_exponents() {
        for (bits, exponent, expected) in [
            (1.0_f64.to_bits(), -1075, 0),
            (1.0_f64.to_bits() + 1, -1075, 1),
            ((-1.0_f64).to_bits() + 1, -1075, SIGN | 1),
            (1.5_f64.to_bits(), -1074, 2),
            (1, 1074, 1.0_f64.to_bits()),
            (1, i32::MAX, f64::INFINITY.to_bits()),
            (SIGN | 1, i32::MIN, SIGN),
        ] {
            assert_eq!(scalbn(f64::from_bits(bits), exponent).to_bits(), expected);
        }
        for (bits, exponent, expected) in [
            (1.0_f32.to_bits(), -150, 0),
            (1.0_f32.to_bits() + 1, -150, 1),
            ((-1.0_f32).to_bits() + 1, -150, (1 << 31) | 1),
            (1.5_f32.to_bits(), -149, 2),
            (1, 149, 1.0_f32.to_bits()),
            (1, i32::MAX, f32::INFINITY.to_bits()),
            ((1 << 31) | 1, i32::MIN, 1 << 31),
        ] {
            assert_eq!(
                f32::scalbn(f32::from_bits(bits), exponent).to_bits(),
                expected
            );
        }
    }

    #[test]
    fn exact_anchor_vectors_are_stable() {
        same_bits(sin(0.0), 0.0);
        same_bits(cos(0.0), 1.0);
        same_bits(exp(0.0), 1.0);
        same_bits(log(1.0), 0.0);
        same_bits(pow(1.0, f64::INFINITY), 1.0);
        same_bits(hypot(3.0, 4.0), 5.0);
        same_bits(round(-2.5), -3.0);
        same_bits(round(2.5), 3.0);
    }

    #[test]
    fn pow_infinite_exponents_follow_base_magnitude() {
        for (base, exponent, expected) in [
            (-2.0, f64::INFINITY, f64::INFINITY),
            (-2.0, f64::NEG_INFINITY, 0.0),
            (-0.5, f64::INFINITY, 0.0),
            (-0.5, f64::NEG_INFINITY, f64::INFINITY),
            (f64::NEG_INFINITY, f64::INFINITY, f64::INFINITY),
            (f64::NEG_INFINITY, f64::NEG_INFINITY, 0.0),
        ] {
            same_bits(pow(base, exponent), expected);
        }
    }

    #[test]
    fn pow_negative_infinity_keeps_only_odd_integer_signs() {
        for (exponent, expected) in [
            (0.5, f64::INFINITY),
            (-0.5, 0.0),
            (3.0, f64::NEG_INFINITY),
            (-3.0, -0.0),
        ] {
            same_bits(pow(f64::NEG_INFINITY, exponent), expected);
        }
    }

    #[test]
    fn hypot_infinity_dominates_nan() {
        let nan = f64::from_bits(CANONICAL_NAN_BITS);
        same_bits(hypot(f64::INFINITY, nan), f64::INFINITY);
        same_bits(hypot(nan, f64::NEG_INFINITY), f64::INFINITY);
        assert_eq!(hypot(nan, 1.0).to_bits(), CANONICAL_NAN_BITS);
    }

    #[test]
    fn expm1_canonicalizes_nan_before_its_series_path() {
        let payload_nan = f64::from_bits(0x7ff8_0000_0000_0042);
        assert_eq!(expm1(payload_nan).to_bits(), CANONICAL_NAN_BITS);
    }

    #[test]
    fn rounding_operations_canonicalize_nan() {
        let payload_nan = f64::from_bits(0x7ff8_0000_0000_0042);
        for operation in [trunc, floor, ceil, round] {
            assert_eq!(operation(payload_nan).to_bits(), CANONICAL_NAN_BITS);
        }
    }

    #[test]
    fn decomposition_and_scaling_canonicalize_nan() {
        let payload_nan = f64::from_bits(0x7ff8_0000_0000_0042);
        let (fraction, exponent) = frexp(payload_nan);
        assert_eq!(fraction.to_bits(), CANONICAL_NAN_BITS);
        assert_eq!(exponent, 0);
        assert_eq!(scalbn(payload_nan, 5).to_bits(), CANONICAL_NAN_BITS);
    }

    #[test]
    fn derived_logarithms_canonicalize_nan() {
        let payload_nan = f64::from_bits(0x7ff8_0000_0000_0042);
        assert_eq!(log2(payload_nan).to_bits(), CANONICAL_NAN_BITS);
        assert_eq!(log10(payload_nan).to_bits(), CANONICAL_NAN_BITS);
    }

    #[test]
    fn exp2_integral_exponents_cover_binary64_boundaries_exactly() {
        for (input, expected) in [
            (f64::NEG_INFINITY, 0.0),
            (-1075.0, 0.0),
            (-1074.0, f64::from_bits(1)),
            (-1022.0, f64::MIN_POSITIVE),
            (-1.0, 0.5),
            (0.0, 1.0),
            (10.0, 1024.0),
            (1023.0, f64::from_bits(0x7fe0_0000_0000_0000)),
            (1024.0, f64::INFINITY),
            (f64::INFINITY, f64::INFINITY),
        ] {
            same_bits(exp2(input), expected);
        }
    }

    #[test]
    fn exp2_fractional_exponents_reduce_before_ln2_multiplication() {
        for (input, expected) in [
            (-1074.75, 0x0000_0000_0000_0001),
            (-1021.75, 0x0013_06fe_0a31_b715),
            (-512.25, 0x1fea_e89f_995a_d3ad),
            (-100.5, 0x39a6_a09e_667f_3bcd),
            (100.5, 0x4636_a09e_667f_3bcd),
            (512.125, 0x5ff1_72b8_3c7d_517b),
            (971.75, 0x7caa_e89f_995a_d3ad),
            (1023.5, 0x7fe6_a09e_667f_3bcd),
        ] {
            assert!(
                ulp_distance(exp2(input), f64::from_bits(expected)) <= 1,
                "input={input:?}"
            );
        }
    }

    #[test]
    fn log2_binary64_powers_are_exact_integers() {
        for (input, expected) in [
            (f64::from_bits(1), -1074.0),
            (f64::MIN_POSITIVE, -1022.0),
            (0.5, -1.0),
            (1.0, 0.0),
            (2.0, 1.0),
            (1024.0, 10.0),
        ] {
            same_bits(log2(input), expected);
        }
    }

    #[test]
    fn log_reduction_reference_vectors_stay_within_one_ulp() {
        for (input, expected) in [
            (0x3fe6_a09e_667f_2c55, 0xbfd6_2e42_fefa_65af),
            (0x3ff2_1fe8_642e_b8eb, 0x3fbf_eb43_bd4c_81b0),
            (0x3fe5_5555_5555_5554, 0xbfd9_f323_ecbf_9850),
            (0x3fe5_5555_5555_5555, 0xbfd9_f323_ecbf_984d),
            (0x3fe5_5555_5555_5556, 0xbfd9_f323_ecbf_984a),
            (0x0000_0000_0000_0001, 0xc087_4385_446d_71c3),
            (0x0010_0000_0000_0000, 0xc086_232b_dd7a_bcd2),
            (0x7fef_ffff_ffff_ffff, 0x4086_2e42_fefa_39ef),
        ] {
            assert!(
                ulp_distance(log(f64::from_bits(input)), f64::from_bits(expected)) <= 1,
                "input={input:016x}"
            );
        }
    }

    #[test]
    fn pow_integral_exponents_use_exact_binary_operations() {
        for (base, exponent, expected) in [
            (2.0, 10.0, 1024.0),
            (0.5, -10.0, 1024.0),
            (-2.0, 3.0, -8.0),
            (-2.0, 4.0, 16.0),
            (2.0, -1074.0, f64::from_bits(1)),
            (2.0, 1024.0, f64::INFINITY),
        ] {
            same_bits(pow(base, exponent), expected);
        }
    }

    #[test]
    fn sqrt_powers_of_four_cover_binary64_boundaries_exactly() {
        for (input, expected) in [
            (f64::from_bits(1), scalbn(1.0, -537)),
            (f64::MIN_POSITIVE, scalbn(1.0, -511)),
            (0.25, 0.5),
            (1.0, 1.0),
            (4.0, 2.0),
            (scalbn(1.0, 1022), scalbn(1.0, 511)),
        ] {
            same_bits(sqrt(input), expected);
        }
    }

    #[test]
    fn cbrt_powers_of_eight_cover_binary64_boundaries_exactly() {
        for (input, expected) in [
            (f64::from_bits(1), scalbn(1.0, -358)),
            (1.0, 1.0),
            (8.0, 2.0),
            (-8.0, -2.0),
            (scalbn(1.0, 1023), scalbn(1.0, 341)),
        ] {
            same_bits(cbrt(input), expected);
        }
    }

    #[test]
    fn rounding_boundaries_distinguish_adjacent_values_from_ties() {
        let smallest = f64::from_bits(1);
        same_bits(floor(smallest), 0.0);
        same_bits(ceil(smallest), 1.0);
        same_bits(trunc(smallest), 0.0);
        same_bits(round(smallest), 0.0);
        same_bits(floor(-smallest), -1.0);
        same_bits(ceil(-smallest), -0.0);
        same_bits(trunc(-smallest), -0.0);
        same_bits(round(-smallest), -0.0);

        let below_half = f64::from_bits(0x3fdf_ffff_ffff_ffff);
        let above_half = f64::from_bits(0x3fe0_0000_0000_0001);
        same_bits(round(below_half), 0.0);
        same_bits(round(0.5), 1.0);
        same_bits(round(above_half), 1.0);
        same_bits(round(-below_half), -0.0);
        same_bits(round(-0.5), -1.0);
        same_bits(round(-above_half), -1.0);
    }

    #[test]
    fn deterministic_vector_corpus_replays_bit_for_bit() {
        const VECTORS: [f64; 24] = [
            -0.0,
            0.0,
            f64::from_bits(1),
            -f64::from_bits(1),
            -10.0,
            -1.0,
            -0.5,
            -0.03125,
            0.03125,
            0.5,
            1.0,
            2.0,
            10.0,
            f64::from_bits(0x1ff0_0000_0000_0000),
            f64::from_bits(0x5ff0_0000_0000_0000),
            HALF_PI,
            PI,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::from_bits(CANONICAL_NAN_BITS),
            0.1,
            -0.1,
            12345.678,
            -12345.678,
        ];
        for x in VECTORS {
            for f in [sin, cos, tan, exp, log, atan, sinh, cosh, tanh, cbrt] {
                same_bits(f(x), f(x));
            }
            same_bits(atan2(x, -x), atan2(x, -x));
            same_bits(pow(x, 3.0), pow(x, 3.0));
            same_bits(hypot(x, 1.0), hypot(x, 1.0));
        }
    }

    #[test]
    fn conditioned_identities_hold_on_fixed_vectors() {
        for x in [-1.0, -0.5, -0.125, 0.125, 0.5, 1.0] {
            close(sin(-x), -sin(x), 2.0e-14);
            close(cos(-x), cos(x), 2.0e-14);
            close(exp(log(x.abs())), x.abs(), 2.0e-13);
            close(tanh(-x), -tanh(x), 2.0e-14);
        }
        for x in [0.125, 0.5, 1.0, 2.0, 8.0] {
            close(sqrt(x) * sqrt(x), x, 2.0e-14);
            close(cbrt(x) * cbrt(x) * cbrt(x), x, 2.0e-13);
        }
    }

    #[test]
    fn small_hyperbolic_vectors_preserve_low_bits() {
        // Correctly-rounded binary64 bits verified at 140-digit decimal precision
        // (matching `high_precision_small_domain_table_stays_within_one_ulp`).
        for (input, expected_sinh, expected_asinh) in [
            (0.1, 0x3fb9_a487_337b_59b3, 0x3fb9_8eb9_e7e5_fc3e),
            (-0.1, 0xbfb9_a487_337b_59b3, 0xbfb9_8eb9_e7e5_fc3e),
        ] {
            assert_eq!(sinh(input).to_bits(), expected_sinh);
            assert_eq!(asinh(input).to_bits(), expected_asinh);
        }
    }

    #[test]
    fn cancellation_sensitive_vectors_preserve_low_bits() {
        // Correctly-rounded binary64 bits verified at 140-digit decimal precision.
        for (input, expected_expm1, expected_log1p, expected_tanh) in [
            (
                0.1,
                0x3fba_ec7b_35a0_0d3a,
                0x3fb8_663f_793c_46c7,
                0x3fb9_83d7_795f_413a,
            ),
            (
                -0.1,
                0xbfb8_5c93_3156_a62c,
                0xbfba_f8e8_210a_415e,
                0xbfb9_83d7_795f_413a,
            ),
        ] {
            assert_eq!(expm1(input).to_bits(), expected_expm1);
            assert_eq!(log1p(input).to_bits(), expected_log1p);
            assert_eq!(tanh(input).to_bits(), expected_tanh);
        }
    }

    #[test]
    fn hyperbolic_overflow_window_is_not_premature() {
        // Include x = 700.0 (where exp(x) > 2^996) to prove no Veltkamp split
        // overflow occurs anywhere in the upper finite hyperbolic window.
        for finite in [700.0, 709.5, 710.0] {
            assert!(sinh(finite).is_finite(), "sinh({finite})");
            assert!(cosh(finite).is_finite(), "cosh({finite})");
            same_bits(sinh(-finite), -sinh(finite));
            same_bits(cosh(-finite), cosh(finite));
        }
        assert!(sinh(710.5).is_infinite());
        assert!(cosh(710.5).is_infinite());
        // Subnormal y with unit x in atan2 must never underflow to zero.
        same_bits(atan2(f64::from_bits(1), 1.0), f64::from_bits(1));
        same_bits(atan2(-f64::from_bits(1), 1.0), -f64::from_bits(1));
        same_bits(atan2(f64::from_bits(1), -1.0), PI);
        // Large finite expm1 near LOG_MAX must remain finite and match exp(x).
        same_bits(expm1(709.5), exp(709.5));
    }

    #[test]
    fn acos_near_positive_one_avoids_subtractive_cancellation() {
        assert_eq!(acos(0.999_999).to_bits(), 0x3f57_2ba4_6065_af16);
    }

    #[test]
    fn floor_ceil_and_frexp_cover_subnormal_boundaries() {
        assert_eq!(floor(-1.25), -2.0);
        assert_eq!(ceil(-1.25), -1.0);
        assert_eq!(trunc(-1.25), -1.0);
        let (fraction, exponent) = frexp(f64::from_bits(1));
        same_bits(scalbn(fraction, exponent), f64::from_bits(1));
    }

    #[test]
    fn binary32_facade_preserves_bit_level_boundaries() {
        assert_eq!(f32::abs(-0.0).to_bits(), 0.0_f32.to_bits());
        assert_eq!(f32::copysign(1.0, -0.0).to_bits(), (-1.0_f32).to_bits());
        let smallest = f32::from_bits(1);
        let (fraction, exponent) = f32::frexp(smallest);
        assert_eq!(fraction.to_bits(), 0.5_f32.to_bits());
        assert_eq!(exponent, -148);
        assert_eq!(
            f32::scalbn(fraction, exponent).to_bits(),
            smallest.to_bits()
        );
        assert_eq!(f32::sin(f32::NAN).to_bits(), 0x7fc0_0000);
    }

    #[test]
    fn binary32_facade_replays_exact_exp_log_root_and_power_vectors() {
        let smallest = f32::from_bits(1);
        assert_eq!(f32::exp2(-150.0).to_bits(), 0.0_f32.to_bits());
        assert_eq!(f32::exp2(-149.0).to_bits(), smallest.to_bits());
        assert_eq!(f32::exp2(127.0).to_bits(), 0x7f00_0000);
        assert_eq!(f32::exp2(128.0).to_bits(), f32::INFINITY.to_bits());
        assert_eq!(f32::log2(smallest).to_bits(), (-149.0_f32).to_bits());
        assert_eq!(f32::sqrt(4.0).to_bits(), 2.0_f32.to_bits());
        assert_eq!(f32::cbrt(8.0).to_bits(), 2.0_f32.to_bits());
        assert_eq!(f32::pow(2.0, 10.0).to_bits(), 1024.0_f32.to_bits());
    }

    #[test]
    fn atan2_special_quadrants_are_bit_locked() {
        for (y, x, expected) in [
            (0.0, 1.0, 0.0),
            (-0.0, 1.0, -0.0),
            (0.0, -1.0, PI),
            (-0.0, -1.0, -PI),
            (1.0, 0.0, HALF_PI),
            (-1.0, -0.0, -HALF_PI),
            (f64::INFINITY, f64::INFINITY, QUARTER_PI),
            (f64::NEG_INFINITY, f64::INFINITY, -QUARTER_PI),
            (f64::INFINITY, f64::NEG_INFINITY, 3.0 * QUARTER_PI),
            (f64::NEG_INFINITY, f64::NEG_INFINITY, -3.0 * QUARTER_PI),
        ] {
            same_bits(atan2(y, x), expected);
        }
        assert_eq!(atan2(f64::NAN, 1.0).to_bits(), CANONICAL_NAN_BITS);
        assert_eq!(atan2(1.0, f64::NAN).to_bits(), CANONICAL_NAN_BITS);
    }

    #[test]
    fn hyperbolic_endpoint_and_domain_vectors_are_bit_locked() {
        same_bits(sinh(-0.0), -0.0);
        same_bits(cosh(-0.0), 1.0);
        same_bits(tanh(-0.0), -0.0);
        same_bits(asinh(-0.0), -0.0);
        same_bits(atanh(-0.0), -0.0);
        same_bits(sinh(f64::NEG_INFINITY), f64::NEG_INFINITY);
        same_bits(cosh(f64::NEG_INFINITY), f64::INFINITY);
        same_bits(tanh(f64::NEG_INFINITY), -1.0);
        same_bits(asinh(f64::INFINITY), f64::INFINITY);
        same_bits(acosh(f64::INFINITY), f64::INFINITY);
        same_bits(atanh(1.0), f64::INFINITY);
        same_bits(atanh(-1.0), f64::NEG_INFINITY);
        same_bits(acosh(1.0), 0.0);
        assert_eq!(acosh(0.5).to_bits(), CANONICAL_NAN_BITS);
        assert_eq!(atanh(2.0).to_bits(), CANONICAL_NAN_BITS);
    }

    #[test]
    fn hypot_scaled_subnormal_and_overflow_boundaries_are_bit_locked() {
        let smallest = f64::from_bits(1);
        let largest = f64::MAX;
        same_bits(hypot(smallest, smallest), smallest);
        same_bits(hypot(largest, smallest), largest);
        same_bits(hypot(largest, largest), f64::INFINITY);
        same_bits(hypot(-largest, largest), f64::INFINITY);
    }

    #[test]
    fn high_precision_small_domain_table_stays_within_one_ulp() {
        // Correctly-rounded binary64 reference values, generated at 200 decimal
        // digits from the exact binary64 inputs.  The four points partition the
        // cancellation-sensitive small domains on either side of zero.
        for (input, expected_exp, expected_log1p, expected_expm1, expected_asinh, expected_atanh) in [
            (
                -0.5,
                0x3fe3_68b2_fc6f_960a,
                0xbfe6_2e42_fefa_39ef,
                0xbfd9_2e9a_0720_d3ec,
                0xbfde_cc2c_aec5_160a,
                0xbfe1_93ea_7aad_030b,
            ),
            (
                -0.1,
                0x3fec_f46d_99d5_2b3a,
                0xbfba_f8e8_210a_415e,
                0xbfb8_5c93_3156_a62c,
                0xbfb9_8eb9_e7e5_fc3e,
                0xbfb9_af93_cd23_4412,
            ),
            (
                0.1,
                0x3ff1_aec7_b35a_00d4,
                0x3fb8_663f_793c_46c7,
                0x3fba_ec7b_35a0_0d3a,
                0x3fb9_8eb9_e7e5_fc3e,
                0x3fb9_af93_cd23_4412,
            ),
            (
                0.5,
                0x3ffa_6129_8e1e_069c,
                0x3fd9_f323_ecbf_984c,
                0x3fe4_c253_1c3c_0d38,
                0x3fde_cc2c_aec5_160a,
                0x3fe1_93ea_7aad_030b,
            ),
        ] {
            for (actual, expected) in [
                (exp(input), expected_exp),
                (log1p(input), expected_log1p),
                (expm1(input), expected_expm1),
                (asinh(input), expected_asinh),
                (atanh(input), expected_atanh),
            ] {
                assert!(
                    ulp_distance(actual, f64::from_bits(expected)) <= 1,
                    "input={input:?} actual={actual:?}"
                );
            }
        }
    }

    #[test]
    fn acos_stays_finite_across_small_exponents_and_rounds_near_half_pi() {
        // The nearest rounding boundary to pi/2 is more than 2^-55 away.
        for exponent in -1074..=-55 {
            let x = scalbn(1.0, exponent);
            same_bits(acos(x), HALF_PI);
            same_bits(acos(-x), HALF_PI);
        }
        // Check that the low bits of pi/2 still participate in rounding.
        let x = f64::from_bits(0x3c90_0000_0000_0000); // 2^-54
        same_bits(acos(x), HALF_PI);
        same_bits(acos(-x), f64::from_bits(0x3ff9_21fb_5444_2d19));
        same_bits(acos(1.0), 0.0);
        same_bits(acos(-1.0), PI);
        assert_eq!(acos(1.0_f64.next_up()).to_bits(), CANONICAL_NAN_BITS);
    }

    #[test]
    fn atan2_rounds_tiny_ratios_once_in_the_subnormal_range() {
        // Adjacent denominators straddle 2/5. The angles straddle 2.5
        // times the least subnormal even though both normalized quotients
        // round to the midpoint before scaling.
        let tiny = f64::from_bits(1);
        for (denominator, expected) in [(0.4_f64.next_down(), 3), (0.4, 2)] {
            let angle = f64::from_bits(expected);
            same_bits(atan2(tiny, denominator), angle);
            same_bits(atan2(-tiny, denominator), -angle);
            same_bits(atan2(tiny, -denominator), PI);
            same_bits(atan2(-tiny, -denominator), -PI);
        }
        same_bits(atan2(-tiny, f64::MAX), -0.0);
    }

    #[test]
    fn binary32_atan2_rounds_a_subnormal_midpoint_toward_zero() {
        let y = f32::from_bits(3);
        for (x, bits) in [(2.0_f32.next_down(), 2), (2.0, 1), (2.0_f32.next_up(), 1)] {
            assert_eq!(f32::atan2(y, x).to_bits(), bits);
            assert_eq!(f32::atan2(-y, x).to_bits(), bits | (1 << 31));
        }
        // The upper neighbor of the last subnormal is normal.
        let edge = f32::from_bits(0x00ff_ffff);
        assert_eq!(f32::atan2(edge, 2.0).to_bits(), 0x007f_ffff);
        assert_eq!(f32::atan2(-f32::from_bits(1), 2.0).to_bits(), 1 << 31);
    }

    #[test]
    fn inverse_trig_reference_vectors_stay_within_one_ulp() {
        for (actual, expected) in [
            (atan(-0.1), 0xbfb9_83e2_82e2_cc4d),
            (atan(0.1), 0x3fb9_83e2_82e2_cc4d),
            (acos(0.95), 0x3fd4_52e8_fa93_e43c),
        ] {
            assert!(
                ulp_distance(actual, f64::from_bits(expected)) <= 1,
                "actual={actual:?}"
            );
        }
    }

    #[test]
    fn inverse_hyperbolic_near_domain_boundaries_stay_within_one_ulp() {
        for (actual, expected) in [
            (acosh(1.000_001), 0x3f57_2ba4_1f96_166c),
            (atanh(-0.9), 0xbff7_8e36_0604_b32d),
            (atanh(0.9), 0x3ff7_8e36_0604_b32d),
        ] {
            assert!(
                ulp_distance(actual, f64::from_bits(expected)) <= 1,
                "actual={actual:?}"
            );
        }
    }

    #[test]
    fn pow_ieee_nan_identities_and_power_of_two_boundaries_match_reference() {
        let nan = f64::from_bits(CANONICAL_NAN_BITS);
        same_bits(pow(1.0, nan), 1.0);
        same_bits(pow(nan, 0.0), 1.0);
        same_bits(pow(nan, -0.0), 1.0);
        assert_eq!(pow(-1.0, nan).to_bits(), CANONICAL_NAN_BITS);
        assert_eq!(pow(nan, 1.0).to_bits(), CANONICAL_NAN_BITS);

        let nan32 = f32::from_bits(0x7fc0_0000);
        assert_eq!(f32::pow(1.0, nan32).to_bits(), 1.0_f32.to_bits());
        assert_eq!(f32::pow(nan32, 0.0).to_bits(), 1.0_f32.to_bits());
        assert_eq!(f32::pow(nan32, -0.0).to_bits(), 1.0_f32.to_bits());

        // `pow(2^-1074, -1024/1074)` has `two_prod(-1074.0, -1024.0/1074.0).hi == 1024.0`
        // with `lo < 0.0`; exact value is 42 ULPs below `f64::MAX`, never `+Inf`.
        assert_eq!(
            pow(f64::from_bits(1), -1024.0 / 1074.0).to_bits(),
            0x7fef_ffff_ffff_ffd5
        );
        // Lower subnormal boundary: `x.hi == -1075.0` with `x.lo > 0.0` is strictly
        // above `2^-1075` (exact tie-to-even midpoint) and must round up to `2^-1074`.
        assert_eq!(pow(f64::from_bits(1), 1075.0 / 1074.0).to_bits(), 0);
        assert_eq!(
            pow(
                f64::from_bits(1),
                f64::from_bits((1075.0_f64 / 1074.0_f64).to_bits() - 1)
            )
            .to_bits(),
            1
        );
        assert_eq!(dd::exp2_to_f64(Dd::new(-1075.0, 1.0e-25)).to_bits(), 1);
        assert_eq!(dd::exp2_to_f64(Dd::new(-1075.0, 0.0)).to_bits(), 0);
        assert_eq!(dd::exp2_to_f64(Dd::new(-1075.0, -1.0e-25)).to_bits(), 0);
        assert!(dd::exp2_to_f64(Dd::new(1024.0, -3.0e-15)).is_finite());
        assert!(dd::exp2_to_f64(Dd::new(1024.0, 0.0)).is_infinite());
    }

    #[test]
    fn ieee_minimum_maximum_and_software_fma_are_bit_exact() {
        let nan = f64::from_bits(CANONICAL_NAN_BITS);
        // Signed zeros & NaN propagation per IEEE 754-2019 / lean.h:3392-3470
        same_bits(minimum(-0.0, 0.0), -0.0);
        same_bits(minimum(0.0, -0.0), -0.0);
        same_bits(maximum(-0.0, 0.0), 0.0);
        same_bits(maximum(0.0, -0.0), 0.0);
        same_bits(minimum(1.0, nan), nan);
        same_bits(maximum(1.0, nan), nan);
        same_bits(minimum_number(1.0, nan), 1.0);
        same_bits(minimum_number(nan, -2.0), -2.0);
        same_bits(maximum_number(1.0, nan), 1.0);
        same_bits(maximum_number(nan, -2.0), -2.0);

        // Software FMA: catastrophic cancellation (1 + 2^-27)^2 - 1 = 2^-26 + 2^-54
        // Without FMA, (1 + 2^-27)^2 rounds away 2^-54! With exact single-rounding FMA,
        // the exact result `2^-26 + 2^-54` is preserved bit-for-bit.
        let x = 1.0_f64 + f64::from_bits(0x3e40_0000_0000_0000); // 1 + 2^-27
        let expected = f64::from_bits(0x3e50_0000_0000_0000) // 2^-26
            + f64::from_bits(0x3c90_0000_0000_0000); // 2^-54
        same_bits(fma(x, x, -1.0), expected);

        // Overflowing intermediate product cancelled by large negative c stays finite!
        let big = f64::from_bits(0x7fe0_0000_0000_0000); // 2^1023
        same_bits(fma(big, 2.0, -big), big);

        // Signed-zero exact cancellation and infinities
        same_bits(fma(-0.0, 0.0, -0.0), -0.0);
        same_bits(fma(0.0, 0.0, -0.0), 0.0);
        same_bits(fma(1.0, -1.0, 1.0), 0.0);
        same_bits(fma(f64::INFINITY, 0.0, 1.0), nan);
        same_bits(fma(f64::INFINITY, 1.0, f64::NEG_INFINITY), nan);
        same_bits(fma(f64::INFINITY, -2.0, 5.0), f64::NEG_INFINITY);

        // Binary32 FMA & min/max parity
        let x32 = 1.0_f32 + f32::from_bits(0x3980_0000); // 1 + 2^-12
        let exp32 = f32::from_bits(0x3a00_0000) + f32::from_bits(0x3380_0000); // 2^-11 + 2^-24
        assert_eq!(f32::fma(x32, x32, -1.0_f32).to_bits(), exp32.to_bits());
        assert_eq!(
            f32::minimum(-0.0_f32, 0.0_f32).to_bits(),
            (-0.0_f32).to_bits()
        );
        assert_eq!(f32::maximum(-0.0_f32, 0.0_f32).to_bits(), 0.0_f32.to_bits());
        assert_eq!(
            f32::minimum_number(3.0_f32, f32::NAN).to_bits(),
            3.0_f32.to_bits()
        );
    }
}
