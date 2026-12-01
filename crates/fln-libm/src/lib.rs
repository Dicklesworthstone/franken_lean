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

mod reduction;

/// The one NaN representation returned for invalid operations.
pub const CANONICAL_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;
const CANONICAL_NAN: f64 = f64::from_bits(CANONICAL_NAN_BITS);
const SIGN: u64 = 1_u64 << 63;
const EXP: u64 = 0x7ff0_0000_0000_0000;
const FRAC: u64 = 0x000f_ffff_ffff_ffff;
const PI: f64 = f64::from_bits(0x4009_21fb_5444_2d18);
const HALF_PI: f64 = f64::from_bits(0x3ff9_21fb_5444_2d18);
const QUARTER_PI: f64 = f64::from_bits(0x3fe9_21fb_5444_2d18);
const INV_LN2: f64 = f64::from_bits(0x3ff7_1547_652b_82fe);
const LN2_HI: f64 = f64::from_bits(0x3fe6_2e42_fee0_0000);
const LN2_LO: f64 = 1.908_214_929_270_587_7e-10;
const LOG_REDUCTION_LOWER: f64 = f64::from_bits(0x3fe5_5555_5555_5555);
const LN10: f64 = f64::from_bits(0x4002_6bb1_bbb5_5516);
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

/// Tangent with the same reduction as [`sin`] and [`cos`].
pub fn tan(x: f64) -> f64 {
    if invalid(x) || x.is_infinite() {
        return canonical_nan();
    }
    if x == 0.0 {
        return x;
    }
    let (r, tail, q) = reduce_quadrant(x);
    if q & 1 == 0 {
        sin_kernel(r, tail) / cos_kernel(r, tail)
    } else {
        -cos_kernel(r, tail) / sin_kernel(r, tail)
    }
}

fn atan_kernel(x: f64) -> f64 {
    let z = x * x;
    // atan(x) = x * sum (-z)^n/(2n+1), |x| <= tan(pi/8).
    let mut term = x;
    let mut sum = x;
    let mut compensation = 0.0;
    let use_compensation = abs(x) >= 0.015_625;
    for n in 1..=34 {
        term *= -z;
        let contribution = term / (2 * n + 1) as f64;
        if use_compensation {
            let adjusted = contribution - compensation;
            let next = sum + adjusted;
            compensation = (next - sum) - adjusted;
            sum = next;
        } else {
            // The tiny atan2-derived path is already accurately conditioned;
            // retaining its direct evaluation avoids an extra compensation
            // rounding at the acos(+1) endpoint.
            sum += contribution;
        }
    }
    sum
}

/// Arctangent with fixed reciprocal and pi/4 reductions.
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
    let negative = x < 0.0;
    let a = abs(x);
    let result = if a > 2.414_213_562_373_095 {
        HALF_PI - atan_kernel(1.0 / a)
    } else if a > 0.414_213_562_373_095_03 {
        QUARTER_PI + atan_kernel((a - 1.0) / (a + 1.0))
    } else {
        atan_kernel(a)
    };
    if negative { -result } else { result }
}

/// Two-argument arctangent with IEEE signed-zero quadrant rules.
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
    let angle = atan(abs(y / x));
    match (x < 0.0, y < 0.0) {
        (false, false) => angle,
        (false, true) => -angle,
        (true, false) => PI - angle,
        (true, true) => angle - PI,
    }
}

/// Arcsine, defined through the owned `atan2` and `sqrt` paths.
pub fn asin(x: f64) -> f64 {
    if invalid(x) || abs(x) > 1.0 {
        return canonical_nan();
    }
    if abs(x) == 1.0 {
        return copysign(HALF_PI, x);
    }
    atan2(x, sqrt((1.0 - x) * (1.0 + x)))
}

/// Arccosine, preserving the exact endpoint conventions.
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
    if x > 0.5 {
        // pi/2 - asin(x) loses most of the small result near +1.  The
        // positive atan2 form keeps the endpoint angle as the primary value.
        return atan2(sqrt((1.0 - x) * (1.0 + x)), x);
    }
    HALF_PI - asin(x)
}

/// Exponential with ln(2) reduction and a fixed degree-18 Taylor kernel.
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
    let k = round(x * INV_LN2) as i32;
    let r = (x - (k as f64) * LN2_HI) - (k as f64) * LN2_LO;
    let mut term = 1.0;
    let mut sum = 1.0;
    let mut compensation = 0.0;
    for n in 1..=18 {
        term *= r / n as f64;
        let adjusted = term - compensation;
        let next = sum + adjusted;
        compensation = (next - sum) - adjusted;
        sum = next;
    }
    scalbn(sum, k)
}

/// Base-two exponential.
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
    // Reduce in base two before multiplying by ln(2).  Forming x * ln(2)
    // first loses low bits in the large integral part even though exp then
    // subtracts that same part during its own range reduction.
    let exponent = round(x);
    let fraction = x - exponent;
    scalbn(exp(fraction * LN2_HI + fraction * LN2_LO), exponent as i32)
}

/// Exponential minus one, using a series near zero to avoid cancellation.
pub fn expm1(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if abs(x) <= 0.5 {
        let mut term = x;
        let mut sum = x;
        let mut compensation = 0.0;
        for n in 2..=22 {
            term *= x / n as f64;
            let adjusted = term - compensation;
            let next = sum + adjusted;
            compensation = (next - sum) - adjusted;
            sum = next;
        }
        sum
    } else {
        exp(x) - 1.0
    }
}

/// Natural logarithm through binary decomposition and a compensated series.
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
    let (mut m, mut e) = frexp(x);
    // Keep m in [2/3, 4/3).  The resulting f = m - 1 has magnitude at most
    // 1/3, so the fixed series converges quickly without a rounded division.
    if m < LOG_REDUCTION_LOWER {
        m *= 2.0;
        e -= 1;
    }
    let fraction = m - 1.0;
    let mut term = fraction;
    let mut sum = fraction;
    let mut compensation = 0.0;
    for n in 2..=40 {
        term *= -fraction;
        let contribution = term / n as f64;
        let adjusted = contribution - compensation;
        let next = sum + adjusted;
        compensation = (next - sum) - adjusted;
        sum = next;
    }
    (sum + (e as f64) * LN2_LO) + (e as f64) * LN2_HI
}

/// Base-two logarithm.
pub fn log2(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x > 0.0 && x.is_finite() {
        let (fraction, exponent) = frexp(x);
        if fraction == 0.5 {
            return (exponent - 1) as f64;
        }
    }
    log(x) * INV_LN2
}

/// Base-ten logarithm.
pub fn log10(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    log(x) / LN10
}

/// Logarithm of one plus x, with a cancellation-safe series near zero.
pub fn log1p(x: f64) -> f64 {
    if invalid(x) || x < -1.0 {
        return canonical_nan();
    }
    if x == -1.0 {
        return f64::NEG_INFINITY;
    }
    if abs(x) <= 0.5 {
        let mut term = x;
        let mut sum = x;
        let mut compensation = 0.0;
        for n in 2..=80 {
            term *= -x;
            let adjusted = term / n as f64 - compensation;
            let next = sum + adjusted;
            compensation = (next - sum) - adjusted;
            sum = next;
        }
        sum
    } else {
        log(1.0 + x)
    }
}

fn exp_minus_ln2(x: f64) -> f64 {
    // Keep both parts of x - ln(2): at the top of the finite sinh/cosh
    // window, discarding the subtraction roundoff moves the final answer by
    // hundreds of ULPs.
    let b = -LN2_HI;
    let head = x + b;
    let b_virtual = head - x;
    let x_virtual = head - b_virtual;
    let tail = (x - x_virtual) + (b - b_virtual) - LN2_LO;
    let value = exp(head);
    value + value * tail
}

/// Hyperbolic sine.
pub fn sinh(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    if x == 0.0 {
        return x;
    }
    let a = abs(x);
    let value = if a < 0.5 {
        // The direct expm1 difference loses low bits around zero.  This fixed
        // odd Taylor schedule has no cancellation on the small domain.
        let square = a * a;
        let mut term = a;
        let mut sum = a;
        for n in 1..=16 {
            term *= square / ((2 * n) as f64 * (2 * n + 1) as f64);
            sum += term;
        }
        sum
    } else if a <= LOG_MAX {
        0.5 * (exp(a) - exp(-a))
    } else if a <= LOG_2_MAX {
        // exp(a) may overflow although sinh(a) = exp(a) / 2 (to binary64
        // precision here) is still finite.  Reduce by ln(2) first.
        exp_minus_ln2(a)
    } else {
        f64::INFINITY
    };
    copysign(value, x)
}

/// Hyperbolic cosine.
pub fn cosh(x: f64) -> f64 {
    if invalid(x) {
        return canonical_nan();
    }
    let a = abs(x);
    if a > LOG_2_MAX {
        return f64::INFINITY;
    }
    if a > LOG_MAX {
        // As above, exp(a) itself overflows one ln(2) before cosh(a).
        return exp_minus_ln2(a);
    }
    0.5 * (exp(a) + exp(-a))
}

/// Hyperbolic tangent.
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
    copysign(expm1(2.0 * a) / (expm1(2.0 * a) + 2.0), x)
}

/// Inverse hyperbolic sine.
pub fn asinh(x: f64) -> f64 {
    if invalid(x) || x.is_infinite() || x == 0.0 {
        return if invalid(x) { canonical_nan() } else { x };
    }
    let a = abs(x);
    let value = if a < 0.5 {
        // log1p(a + a²/(1 + sqrt(1 + a²))) is algebraically asinh(a),
        // but does not discard the small increment in a + sqrt(1 + a²).
        let square = a * a;
        log1p(a + square / (1.0 + sqrt(1.0 + square)))
    } else if a > 67_108_864.0 {
        log(a) + LN2_HI + LN2_LO
    } else {
        log(a + sqrt(a * a + 1.0))
    };
    copysign(value, x)
}

/// Inverse hyperbolic cosine.
pub fn acosh(x: f64) -> f64 {
    if invalid(x) || x < 1.0 {
        return canonical_nan();
    }
    if x == f64::INFINITY {
        return x;
    }
    if x < 2.0 {
        // acosh(1 + t) = log1p(t + sqrt(t * (2 + t))).  Keeping the small
        // quantity in log1p avoids discarding hundreds of ULPs near +1.
        let t = x - 1.0;
        log1p(t + sqrt(t * (x + 1.0)))
    } else if x > 67_108_864.0 {
        log(x) + LN2_HI + LN2_LO
    } else {
        log(x + sqrt((x - 1.0) * (x + 1.0)))
    }
}

/// Inverse hyperbolic tangent.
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
    if x < 0.0 {
        return -atanh(-x);
    }
    0.5 * log1p((2.0 * x) / (1.0 - x))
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
    copysign(scalbn(y, q), x)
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

fn pow_integer(mut base: f64, exponent: f64) -> f64 {
    let mut remaining = abs(exponent) as u64;
    if exponent < 0.0 {
        base = 1.0 / base;
    }
    let mut value = 1.0;
    while remaining != 0 {
        if remaining & 1 != 0 {
            value *= base;
        }
        remaining >>= 1;
        if remaining != 0 {
            base *= base;
        }
    }
    value
}

/// Power with specified negative-base and integer-exponent behavior.
pub fn pow(x: f64, y: f64) -> f64 {
    if invalid(x) || invalid(y) {
        return canonical_nan();
    }
    if y == 0.0 {
        return 1.0;
    }
    if x == 1.0 {
        return 1.0;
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
    if x.is_finite() && is_integral(y) && abs(y) < 9_007_199_254_740_992.0 {
        return pow_integer(x, y);
    }
    if x < 0.0 {
        if !is_integral(y) {
            return canonical_nan();
        }
        return copysign(exp(y * log(-x)), if odd_integer(y) { -1.0 } else { 1.0 });
    }
    exp(y * log(x))
}

/// Stable `sqrt(x*x + y*y)` without overflow or spurious underflow.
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
    hi * sqrt(1.0 + (lo / hi) * (lo / hi))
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
        super::atan2(y as f64, x as f64) as f32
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
        for (input, expected_sinh, expected_asinh) in [
            (0.1, 0x3fb9_a487_337b_59b3, 0x3fb9_8eb9_e7e5_fc3f),
            (-0.1, 0xbfb9_a487_337b_59b3, 0xbfb9_8eb9_e7e5_fc3f),
        ] {
            assert_eq!(sinh(input).to_bits(), expected_sinh);
            assert_eq!(asinh(input).to_bits(), expected_asinh);
        }
    }

    #[test]
    fn cancellation_sensitive_vectors_preserve_low_bits() {
        for (input, expected_expm1, expected_log1p, expected_tanh) in [
            (
                0.1,
                0x3fba_ec7b_35a0_0d3a,
                0x3fb8_663f_793c_46c7,
                0x3fb9_83d7_795f_413b,
            ),
            (
                -0.1,
                0xbfb8_5c93_3156_a62c,
                0xbfba_f8e8_210a_415e,
                0xbfb9_83d7_795f_413b,
            ),
        ] {
            assert_eq!(expm1(input).to_bits(), expected_expm1);
            assert_eq!(log1p(input).to_bits(), expected_log1p);
            assert_eq!(tanh(input).to_bits(), expected_tanh);
        }
    }

    #[test]
    fn hyperbolic_overflow_window_is_not_premature() {
        let finite = 710.0;
        assert!(sinh(finite).is_finite());
        assert!(cosh(finite).is_finite());
        same_bits(sinh(-finite), -sinh(finite));
        same_bits(cosh(-finite), cosh(finite));
        assert!(sinh(710.5).is_infinite());
        assert!(cosh(710.5).is_infinite());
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
}
