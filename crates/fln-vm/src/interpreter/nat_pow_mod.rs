//! Native Nat.powMod with bounded intermediates and interruptible work.
//!
//! The pinned Init.Data.Nat.PowMod definition reduces after each multiply.
//! Keep the exponent as a borrowed arbitrary-width Nat: narrowing it or
//! computing the ordinary power first would reject useful modular powers.

use super::{
    IntrinsicFailure, IntrinsicImplementation, IntrinsicResult, MAX_LIMBS, Obj, Stop, VmRefusal,
    dispatch_intrinsic, ensure_nat_bits, expect_arity, finish_abi_bignum_result, with_nat_view,
};

pub(super) enum Failure {
    Intrinsic(IntrinsicFailure),
    Stopped(Stop),
}

impl From<IntrinsicFailure> for Failure {
    fn from(failure: IntrinsicFailure) -> Self {
        Self::Intrinsic(failure)
    }
}

impl From<VmRefusal> for Failure {
    fn from(refusal: VmRefusal) -> Self {
        Self::Intrinsic(refusal.into())
    }
}

impl From<Stop> for Failure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

pub(super) fn invoke(
    row: &str,
    args: &[Obj],
    max_nat_magnitude_bytes: u64,
    mut poll: impl FnMut() -> Result<(), Stop>,
) -> Result<IntrinsicResult, Failure> {
    expect_arity(row, args, 3)?;
    let max_nat_magnitude_bytes = max_nat_magnitude_bytes.min(
        u64::try_from(MAX_LIMBS)
            .expect("the bignum limb ceiling fits u64")
            .saturating_mul(8),
    );
    // Validate every operand before an identity can skip arithmetic.
    let base_word = with_nat_view(&args[0], "Nat.powMod", 0, |base| base.to_u64())?;
    let exponent_zero = with_nat_view(&args[1], "Nat.powMod", 1, |exponent| exponent.is_zero())?;
    let modulus_word = with_nat_view(&args[2], "Nat.powMod", 2, |modulus| modulus.to_u64())?;
    if exponent_zero {
        // Includes 0^0 % 0 = 1 and b^0 % 1 = 0.
        return Ok(IntrinsicResult::owned(Obj::mk_nat(usize::from(
            modulus_word != Some(1),
        ))));
    }
    if modulus_word == Some(1) || base_word == Some(0) {
        return Ok(IntrinsicResult::owned(Obj::mk_nat(0)));
    }
    if base_word == Some(1) {
        return Ok(IntrinsicResult::owned(Obj::mk_nat(1)));
    }

    let modulus = (modulus_word != Some(0)).then_some(&args[2]);
    let base = match modulus {
        Some(modulus) => arithmetic(
            IntrinsicImplementation::NatMod,
            "extern:Nat.mod",
            &args[0],
            modulus,
            max_nat_magnitude_bytes,
            &mut poll,
        )?,
        None => {
            // Nat.mod by zero is the identity. For b >= 2, the ordinary
            // power needs at least (bit_length(b)-1)*e+1 bits. Reject an
            // impossible output before constructing progressively huge powers.
            // Feasible outputs still use the per-multiply bounds below.
            let base_bits = with_nat_view(&args[0], "Nat.powMod", 0, |base| base.bit_length())?;
            let exponent_minimum = with_nat_view(&args[1], "Nat.powMod", 1, |exponent| {
                exponent
                    .to_u64()
                    .map_or(u128::from(u64::MAX) + 1, u128::from)
            })?;
            ensure_nat_bits(
                max_nat_magnitude_bytes,
                u128::from(base_bits - 1)
                    .saturating_mul(exponent_minimum)
                    .saturating_add(1),
            )?;
            args[0].clone_ref()
        }
    };
    let reduced_word = with_nat_view(&base, "Nat.powMod", 0, |base| base.to_u64())?;
    if matches!(reduced_word, Some(0 | 1)) {
        return Ok(finish_abi_bignum_result(base, max_nat_magnitude_bytes)?);
    }

    with_nat_view(&args[1], "Nat.powMod", 1, |exponent| {
        // The leading bit is one. Starting with b avoids a redundant 1*b.
        let mut result = base.clone_ref();
        for bit in (0..exponent.bit_length() - 1).rev() {
            result = arithmetic(
                IntrinsicImplementation::NatMul,
                "extern:Nat.mul",
                &result,
                &result,
                max_nat_magnitude_bytes,
                &mut poll,
            )?;
            if let Some(modulus) = modulus {
                result = arithmetic(
                    IntrinsicImplementation::NatMod,
                    "extern:Nat.mod",
                    &result,
                    modulus,
                    max_nat_magnitude_bytes,
                    &mut poll,
                )?;
            }
            if (exponent.limbs_le()[(bit / 64) as usize] >> (bit % 64)) & 1 != 0 {
                result = arithmetic(
                    IntrinsicImplementation::NatMul,
                    "extern:Nat.mul",
                    &result,
                    &base,
                    max_nat_magnitude_bytes,
                    &mut poll,
                )?;
                if let Some(modulus) = modulus {
                    result = arithmetic(
                        IntrinsicImplementation::NatMod,
                        "extern:Nat.mod",
                        &result,
                        modulus,
                        max_nat_magnitude_bytes,
                        &mut poll,
                    )?;
                }
            }
        }
        Ok(finish_abi_bignum_result(result, max_nat_magnitude_bytes)?)
    })?
}

fn arithmetic(
    implementation: IntrinsicImplementation,
    row: &str,
    left: &Obj,
    right: &Obj,
    max_nat_magnitude_bytes: u64,
    poll: &mut impl FnMut() -> Result<(), Stop>,
) -> Result<Obj, Failure> {
    // Reuse the single checked ABI path, including conservative preallocation
    // bounds for multiplication and division workspace. A cancelled or
    // exhausted operation drops both temporary handles before publishing.
    poll()?;
    Ok(dispatch_intrinsic(
        implementation,
        row,
        &[left.clone_ref(), right.clone_ref()],
        max_nat_magnitude_bytes,
    )?
    .into_object())
}
