//! Linear replay checker and canonical bounded V1 codec (`FLNNORMN`) for
//! `norm_num` evaluation certificates (FL-INV-06, bead `fln-7kv`).
//!
//! Neither routine invokes `Expr` parsing or normalization search, and neither
//! grants proof or environment-admission authority: verified certificates return
//! plain [`NormNumValue`] data only.

use super::*;

/// Current canonical certificate format version.
pub const NORM_NUM_CERTIFICATE_VERSION: u32 = 1;

const MAGIC: &[u8; 8] = b"FLNNORMN";

/// One postorder step in a [`NormNumCertificate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormNumStep {
    NatLit {
        value: BigNat,
    },
    IntLit {
        value: BigInt,
    },
    RatLit {
        value: BigRat,
    },
    BoolLit {
        value: bool,
    },
    Unary {
        op: NormNumUnaryOp,
        arg: u32,
        result: NormNumValue,
    },
    Binary {
        op: NormNumBinaryOp,
        lhs: u32,
        rhs: u32,
        result: NormNumValue,
    },
    Rel {
        op: NormNumRelOp,
        lhs: u32,
        rhs: u32,
        result: NormNumValue,
    },
}

/// Self-contained versioned evaluation certificate for one [`NormNumTerm`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormNumCertificate {
    pub version: u32,
    pub root_input: NormNumTerm,
    pub steps: Vec<NormNumStep>,
    pub conclusion: u32,
}

/// Typed certificate replay or framing failure; distinct from [`NormNumInconclusive`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NormNumCertificateError {
    UnsupportedVersion(u32),
    InputMismatch,
    Parent { step: u32, parent: u32 },
    DomainMismatch { step: u32 },
    NonCanonicalRational { step: u32 },
    ArithmeticMismatch { step: u32 },
    Conclusion,
    Encoding(&'static str),
    Inconclusive(NormNumInconclusive),
}

impl From<NormNumInconclusive> for NormNumCertificateError {
    fn from(value: NormNumInconclusive) -> Self {
        Self::Inconclusive(value)
    }
}

type Checked<T> = Result<T, NormNumCertificateError>;

fn ensure_canonical_value(value: &NormNumValue, step: usize, meter: &mut Meter<'_>) -> Checked<()> {
    match value {
        NormNumValue::Nat(n) => meter.nat_width(n)?,
        NormNumValue::Int(i) => meter.int_width(i)?,
        NormNumValue::Rat(r) => {
            meter.int_width(r.num())?;
            meter.nat_width(r.den())?;
            if r.den().is_zero() {
                return Err(NormNumCertificateError::NonCanonicalRational { step: step as u32 });
            }
            if r.num().is_zero() {
                if *r.den() != BigNat::from_u64(1) {
                    return Err(NormNumCertificateError::NonCanonicalRational {
                        step: step as u32,
                    });
                }
            } else {
                let g = meter.nat_gcd(r.num().magnitude(), r.den())?;
                if g != BigNat::from_u64(1) {
                    return Err(NormNumCertificateError::NonCanonicalRational {
                        step: step as u32,
                    });
                }
            }
        }
        NormNumValue::Bool(_) | NormNumValue::Prop(_) => meter.tick(1)?,
    }
    Ok(())
}

fn parent_value(values: &[NormNumValue], step: usize, id: u32) -> Checked<&NormNumValue> {
    if (id as usize) >= step {
        return Err(NormNumCertificateError::Parent {
            step: step as u32,
            parent: id,
        });
    }
    values
        .get(id as usize)
        .ok_or(NormNumCertificateError::Parent {
            step: step as u32,
            parent: id,
        })
}

/// Verify that the certificate DAG rooted at `certificate.conclusion` matches
/// `expected_input` structurally (iteratively, depth- and node-bounded).
fn verify_root_binding(
    expected_input: &NormNumTerm,
    certificate: &NormNumCertificate,
    meter: &mut Meter<'_>,
) -> Checked<()> {
    let mut work: Vec<(&NormNumTerm, u32, usize)> =
        vec![(expected_input, certificate.conclusion, 0)];
    let mut visited = 0usize;
    while let Some((term, step_id, depth)) = work.pop() {
        visited += 1;
        meter.check_depth(depth)?;
        meter.check_nodes(visited)?;
        let Some(step) = certificate.steps.get(step_id as usize) else {
            return Err(NormNumCertificateError::Conclusion);
        };
        match (term, step) {
            (NormNumTerm::NatLit(expected), NormNumStep::NatLit { value }) => {
                meter.nat_width(expected)?;
                meter.nat_width(value)?;
                if expected != value {
                    return Err(NormNumCertificateError::InputMismatch);
                }
            }
            (NormNumTerm::IntLit(expected), NormNumStep::IntLit { value }) => {
                meter.int_width(expected)?;
                meter.int_width(value)?;
                if expected != value {
                    return Err(NormNumCertificateError::InputMismatch);
                }
            }
            (NormNumTerm::RatLit(expected), NormNumStep::RatLit { value }) => {
                meter.int_width(expected.num())?;
                meter.nat_width(expected.den())?;
                if expected != value {
                    return Err(NormNumCertificateError::InputMismatch);
                }
            }
            (NormNumTerm::BoolLit(expected), NormNumStep::BoolLit { value }) => {
                if expected != value {
                    return Err(NormNumCertificateError::InputMismatch);
                }
            }
            (
                NormNumTerm::Unary { op: e_op, arg },
                NormNumStep::Unary {
                    op: s_op,
                    arg: s_arg,
                    ..
                },
            ) if e_op == s_op => {
                if *s_arg >= step_id {
                    return Err(NormNumCertificateError::Parent {
                        step: step_id,
                        parent: *s_arg,
                    });
                }
                work.push((arg, *s_arg, depth + 1));
            }
            (
                NormNumTerm::Binary { op: e_op, lhs, rhs },
                NormNumStep::Binary {
                    op: s_op,
                    lhs: s_lhs,
                    rhs: s_rhs,
                    ..
                },
            ) if e_op == s_op => {
                if *s_lhs >= step_id {
                    return Err(NormNumCertificateError::Parent {
                        step: step_id,
                        parent: *s_lhs,
                    });
                }
                if *s_rhs >= step_id {
                    return Err(NormNumCertificateError::Parent {
                        step: step_id,
                        parent: *s_rhs,
                    });
                }
                work.push((rhs, *s_rhs, depth + 1));
                work.push((lhs, *s_lhs, depth + 1));
            }
            (
                NormNumTerm::Rel { op: e_op, lhs, rhs },
                NormNumStep::Rel {
                    op: s_op,
                    lhs: s_lhs,
                    rhs: s_rhs,
                    ..
                },
            ) if e_op == s_op => {
                if *s_lhs >= step_id {
                    return Err(NormNumCertificateError::Parent {
                        step: step_id,
                        parent: *s_lhs,
                    });
                }
                if *s_rhs >= step_id {
                    return Err(NormNumCertificateError::Parent {
                        step: step_id,
                        parent: *s_rhs,
                    });
                }
                work.push((rhs, *s_rhs, depth + 1));
                work.push((lhs, *s_lhs, depth + 1));
            }
            _ => return Err(NormNumCertificateError::InputMismatch),
        }
    }
    Ok(())
}

fn terms_equal_metered(
    left: &NormNumTerm,
    right: &NormNumTerm,
    meter: &mut Meter<'_>,
) -> Checked<bool> {
    let mut work = vec![(left, right, 0usize)];
    let mut visited = 0usize;
    while let Some((a, b, depth)) = work.pop() {
        visited += 1;
        meter.check_depth(depth)?;
        meter.check_nodes(visited)?;
        match (a, b) {
            (NormNumTerm::NatLit(x), NormNumTerm::NatLit(y)) => {
                meter.nat_width(x)?;
                meter.nat_width(y)?;
                if x != y {
                    return Ok(false);
                }
            }
            (NormNumTerm::IntLit(x), NormNumTerm::IntLit(y)) => {
                meter.int_width(x)?;
                meter.int_width(y)?;
                if x != y {
                    return Ok(false);
                }
            }
            (NormNumTerm::RatLit(x), NormNumTerm::RatLit(y)) => {
                meter.int_width(x.num())?;
                meter.nat_width(x.den())?;
                meter.int_width(y.num())?;
                meter.nat_width(y.den())?;
                if x != y {
                    return Ok(false);
                }
            }
            (NormNumTerm::BoolLit(x), NormNumTerm::BoolLit(y)) => {
                if x != y {
                    return Ok(false);
                }
            }
            (NormNumTerm::Unary { op: op1, arg: a1 }, NormNumTerm::Unary { op: op2, arg: a2 })
                if op1 == op2 =>
            {
                work.push((a1, a2, depth + 1));
            }
            (
                NormNumTerm::Binary {
                    op: op1,
                    lhs: l1,
                    rhs: r1,
                },
                NormNumTerm::Binary {
                    op: op2,
                    lhs: l2,
                    rhs: r2,
                },
            ) if op1 == op2 => {
                work.push((r1, r2, depth + 1));
                work.push((l1, l2, depth + 1));
            }
            (
                NormNumTerm::Rel {
                    op: op1,
                    lhs: l1,
                    rhs: r1,
                },
                NormNumTerm::Rel {
                    op: op2,
                    lhs: l2,
                    rhs: r2,
                },
            ) if op1 == op2 => {
                work.push((r1, r2, depth + 1));
                work.push((l1, l2, depth + 1));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

// FLN-FL-INV-06-CERTIFICATE-BOUNDARY: norm-num-certificate-check
pub(super) fn check(
    expected_input: &NormNumTerm,
    certificate: &NormNumCertificate,
    meter: &mut Meter<'_>,
) -> Checked<NormNumValue> {
    if certificate.version != NORM_NUM_CERTIFICATE_VERSION {
        return Err(NormNumCertificateError::UnsupportedVersion(
            certificate.version,
        ));
    }
    if !terms_equal_metered(&certificate.root_input, expected_input, meter)? {
        return Err(NormNumCertificateError::InputMismatch);
    }
    meter.check_nodes(certificate.steps.len())?;
    if certificate.steps.is_empty()
        || certificate.conclusion as usize != certificate.steps.len() - 1
    {
        return Err(NormNumCertificateError::Conclusion);
    }

    let mut values: Vec<NormNumValue> = Vec::new();
    meter.reserve(&mut values, certificate.steps.len())?;

    for (index, step) in certificate.steps.iter().enumerate() {
        meter.tick(1)?;
        let derived = match step {
            NormNumStep::NatLit { value } => {
                let v = NormNumValue::Nat(meter.copy_nat(value)?);
                ensure_canonical_value(&v, index, meter)?;
                v
            }
            NormNumStep::IntLit { value } => {
                let v = NormNumValue::Int(meter.copy_int(value)?);
                ensure_canonical_value(&v, index, meter)?;
                v
            }
            NormNumStep::RatLit { value } => {
                let v = NormNumValue::Rat(meter.copy_rat(value)?);
                ensure_canonical_value(&v, index, meter)?;
                v
            }
            NormNumStep::BoolLit { value } => NormNumValue::Bool(*value),
            NormNumStep::Unary { op, arg, result } => {
                ensure_canonical_value(result, index, meter)?;
                let arg_val = parent_value(&values, index, *arg)?;
                let recomputed = match eval_unary(*op, arg_val, meter) {
                    Ok(v) => v,
                    Err(Ok(inc)) => return Err(inc.into()),
                    Err(Err(())) => {
                        return Err(NormNumCertificateError::DomainMismatch { step: index as u32 });
                    }
                };
                if recomputed != *result {
                    return Err(NormNumCertificateError::ArithmeticMismatch { step: index as u32 });
                }
                recomputed
            }
            NormNumStep::Binary {
                op,
                lhs,
                rhs,
                result,
            } => {
                ensure_canonical_value(result, index, meter)?;
                let lhs_val = parent_value(&values, index, *lhs)?;
                let rhs_val = parent_value(&values, index, *rhs)?;
                let recomputed = match eval_binary(*op, lhs_val, rhs_val, meter) {
                    Ok(v) => v,
                    Err(Ok(inc)) => return Err(inc.into()),
                    Err(Err(())) => {
                        return Err(NormNumCertificateError::DomainMismatch { step: index as u32 });
                    }
                };
                if recomputed != *result {
                    return Err(NormNumCertificateError::ArithmeticMismatch { step: index as u32 });
                }
                recomputed
            }
            NormNumStep::Rel {
                op,
                lhs,
                rhs,
                result,
            } => {
                ensure_canonical_value(result, index, meter)?;
                let lhs_val = parent_value(&values, index, *lhs)?;
                let rhs_val = parent_value(&values, index, *rhs)?;
                let recomputed = match eval_rel(*op, lhs_val, rhs_val, meter) {
                    Ok(v) => v,
                    Err(Ok(inc)) => return Err(inc.into()),
                    Err(Err(())) => {
                        return Err(NormNumCertificateError::DomainMismatch { step: index as u32 });
                    }
                };
                if recomputed != *result {
                    return Err(NormNumCertificateError::ArithmeticMismatch { step: index as u32 });
                }
                recomputed
            }
        };
        values.push(derived);
    }

    verify_root_binding(expected_input, certificate, meter)?;
    Ok(values
        .pop()
        .expect("non-empty verified certificate has a conclusion value"))
}

/// Replay and verify a [`NormNumCertificate`] against `expected_input`.
/// Returns plain [`NormNumValue`] data; grants zero admission authority.
// FLN-FL-INV-06-CERTIFICATE-ALIAS: norm-num-certificate-check
pub fn check_certificate(
    expected_input: &NormNumTerm,
    certificate: &NormNumCertificate,
    limits: NormNumLimits,
) -> Checked<NormNumValue> {
    let mut never_cancel = || false;
    check_certificate_with_cancel(expected_input, certificate, limits, &mut never_cancel)
}

/// Like [`check_certificate`], with cooperative cancellation checked at every step.
// FLN-FL-INV-06-CERTIFICATE-ALIAS: norm-num-certificate-check
pub fn check_certificate_with_cancel(
    expected_input: &NormNumTerm,
    certificate: &NormNumCertificate,
    limits: NormNumLimits,
    cancelled: &mut dyn FnMut() -> bool,
) -> Checked<NormNumValue> {
    let mut meter = Meter {
        limits,
        used: 0,
        bytes: 0,
        cancelled,
    };
    check(expected_input, certificate, &mut meter)
}

// ---------------------------------------------------------------------------
// Canonical bounded V1 binary codec (`FLNNORMN`)
// ---------------------------------------------------------------------------

fn unary_tag(op: NormNumUnaryOp) -> u8 {
    match op {
        NormNumUnaryOp::NatSucc => 0,
        NormNumUnaryOp::IntOfNat => 1,
        NormNumUnaryOp::IntNegSucc => 2,
        NormNumUnaryOp::IntNeg => 3,
        NormNumUnaryOp::IntNatAbs => 4,
        NormNumUnaryOp::RatOfInt => 5,
        NormNumUnaryOp::RatNeg => 6,
        NormNumUnaryOp::RatInv => 7,
        NormNumUnaryOp::BoolNot => 8,
        NormNumUnaryOp::PropNot => 9,
    }
}

fn unary_from_tag(tag: u8) -> Checked<NormNumUnaryOp> {
    match tag {
        0 => Ok(NormNumUnaryOp::NatSucc),
        1 => Ok(NormNumUnaryOp::IntOfNat),
        2 => Ok(NormNumUnaryOp::IntNegSucc),
        3 => Ok(NormNumUnaryOp::IntNeg),
        4 => Ok(NormNumUnaryOp::IntNatAbs),
        5 => Ok(NormNumUnaryOp::RatOfInt),
        6 => Ok(NormNumUnaryOp::RatNeg),
        7 => Ok(NormNumUnaryOp::RatInv),
        8 => Ok(NormNumUnaryOp::BoolNot),
        9 => Ok(NormNumUnaryOp::PropNot),
        _ => Err(NormNumCertificateError::Encoding("unknown unary op tag")),
    }
}

fn binary_tag(op: NormNumBinaryOp) -> u8 {
    match op {
        NormNumBinaryOp::NatAdd => 0,
        NormNumBinaryOp::NatSub => 1,
        NormNumBinaryOp::NatMul => 2,
        NormNumBinaryOp::NatDiv => 3,
        NormNumBinaryOp::NatMod => 4,
        NormNumBinaryOp::NatPow => 5,
        NormNumBinaryOp::NatGcd => 6,
        NormNumBinaryOp::NatMin => 7,
        NormNumBinaryOp::NatMax => 8,
        NormNumBinaryOp::NatBeq => 9,
        NormNumBinaryOp::NatBle => 10,
        NormNumBinaryOp::IntAdd => 11,
        NormNumBinaryOp::IntSub => 12,
        NormNumBinaryOp::IntMul => 13,
        NormNumBinaryOp::IntTdiv => 14,
        NormNumBinaryOp::IntTmod => 15,
        NormNumBinaryOp::IntEdiv => 16,
        NormNumBinaryOp::IntEmod => 17,
        NormNumBinaryOp::IntFdiv => 18,
        NormNumBinaryOp::IntFmod => 19,
        NormNumBinaryOp::IntPow => 20,
        NormNumBinaryOp::IntGcd => 21,
        NormNumBinaryOp::IntBeq => 22,
        NormNumBinaryOp::IntBle => 23,
        NormNumBinaryOp::RatDivInt => 24,
        NormNumBinaryOp::RatAdd => 25,
        NormNumBinaryOp::RatSub => 26,
        NormNumBinaryOp::RatMul => 27,
        NormNumBinaryOp::RatDiv => 28,
        NormNumBinaryOp::RatPowNat => 29,
        NormNumBinaryOp::RatPowInt => 30,
        NormNumBinaryOp::BoolAnd => 31,
        NormNumBinaryOp::BoolOr => 32,
        NormNumBinaryOp::BoolBeq => 33,
    }
}

fn binary_from_tag(tag: u8) -> Checked<NormNumBinaryOp> {
    match tag {
        0 => Ok(NormNumBinaryOp::NatAdd),
        1 => Ok(NormNumBinaryOp::NatSub),
        2 => Ok(NormNumBinaryOp::NatMul),
        3 => Ok(NormNumBinaryOp::NatDiv),
        4 => Ok(NormNumBinaryOp::NatMod),
        5 => Ok(NormNumBinaryOp::NatPow),
        6 => Ok(NormNumBinaryOp::NatGcd),
        7 => Ok(NormNumBinaryOp::NatMin),
        8 => Ok(NormNumBinaryOp::NatMax),
        9 => Ok(NormNumBinaryOp::NatBeq),
        10 => Ok(NormNumBinaryOp::NatBle),
        11 => Ok(NormNumBinaryOp::IntAdd),
        12 => Ok(NormNumBinaryOp::IntSub),
        13 => Ok(NormNumBinaryOp::IntMul),
        14 => Ok(NormNumBinaryOp::IntTdiv),
        15 => Ok(NormNumBinaryOp::IntTmod),
        16 => Ok(NormNumBinaryOp::IntEdiv),
        17 => Ok(NormNumBinaryOp::IntEmod),
        18 => Ok(NormNumBinaryOp::IntFdiv),
        19 => Ok(NormNumBinaryOp::IntFmod),
        20 => Ok(NormNumBinaryOp::IntPow),
        21 => Ok(NormNumBinaryOp::IntGcd),
        22 => Ok(NormNumBinaryOp::IntBeq),
        23 => Ok(NormNumBinaryOp::IntBle),
        24 => Ok(NormNumBinaryOp::RatDivInt),
        25 => Ok(NormNumBinaryOp::RatAdd),
        26 => Ok(NormNumBinaryOp::RatSub),
        27 => Ok(NormNumBinaryOp::RatMul),
        28 => Ok(NormNumBinaryOp::RatDiv),
        29 => Ok(NormNumBinaryOp::RatPowNat),
        30 => Ok(NormNumBinaryOp::RatPowInt),
        31 => Ok(NormNumBinaryOp::BoolAnd),
        32 => Ok(NormNumBinaryOp::BoolOr),
        33 => Ok(NormNumBinaryOp::BoolBeq),
        _ => Err(NormNumCertificateError::Encoding("unknown binary op tag")),
    }
}

fn rel_tag(op: NormNumRelOp) -> u8 {
    match op {
        NormNumRelOp::NatEq => 0,
        NormNumRelOp::NatNe => 1,
        NormNumRelOp::NatLe => 2,
        NormNumRelOp::NatLt => 3,
        NormNumRelOp::NatDvd => 4,
        NormNumRelOp::IntEq => 5,
        NormNumRelOp::IntNe => 6,
        NormNumRelOp::IntLe => 7,
        NormNumRelOp::IntLt => 8,
        NormNumRelOp::IntDvd => 9,
        NormNumRelOp::RatEq => 10,
        NormNumRelOp::RatNe => 11,
        NormNumRelOp::RatLe => 12,
        NormNumRelOp::RatLt => 13,
        NormNumRelOp::BoolEq => 14,
        NormNumRelOp::BoolNe => 15,
    }
}

fn rel_from_tag(tag: u8) -> Checked<NormNumRelOp> {
    match tag {
        0 => Ok(NormNumRelOp::NatEq),
        1 => Ok(NormNumRelOp::NatNe),
        2 => Ok(NormNumRelOp::NatLe),
        3 => Ok(NormNumRelOp::NatLt),
        4 => Ok(NormNumRelOp::NatDvd),
        5 => Ok(NormNumRelOp::IntEq),
        6 => Ok(NormNumRelOp::IntNe),
        7 => Ok(NormNumRelOp::IntLe),
        8 => Ok(NormNumRelOp::IntLt),
        9 => Ok(NormNumRelOp::IntDvd),
        10 => Ok(NormNumRelOp::RatEq),
        11 => Ok(NormNumRelOp::RatNe),
        12 => Ok(NormNumRelOp::RatLe),
        13 => Ok(NormNumRelOp::RatLt),
        14 => Ok(NormNumRelOp::BoolEq),
        15 => Ok(NormNumRelOp::BoolNe),
        _ => Err(NormNumCertificateError::Encoding("unknown rel op tag")),
    }
}

struct Encoder<'a, 'b> {
    output: Vec<u8>,
    meter: &'a mut Meter<'b>,
}

impl Encoder<'_, '_> {
    fn bytes(&mut self, bytes: &[u8]) -> Checked<()> {
        self.meter.reserve(&mut self.output, bytes.len())?;
        self.output.extend_from_slice(bytes);
        Ok(())
    }

    fn u8(&mut self, b: u8) -> Checked<()> {
        self.bytes(&[b])
    }

    fn u32(&mut self, n: u32) -> Checked<()> {
        self.bytes(&n.to_le_bytes())
    }

    fn bool(&mut self, b: bool) -> Checked<()> {
        self.u8(u8::from(b))
    }

    fn nat(&mut self, n: &BigNat) -> Checked<()> {
        let limbs = n.limbs_le();
        self.meter.check_limbs(limbs.len())?;
        let len = u32::try_from(limbs.len())
            .map_err(|_| NormNumCertificateError::Encoding("limb count overflow"))?;
        self.u32(len)?;
        for limb in limbs {
            self.bytes(&limb.to_le_bytes())?;
        }
        Ok(())
    }

    fn int(&mut self, i: &BigInt) -> Checked<()> {
        self.bool(i.is_negative())?;
        self.nat(i.magnitude())
    }

    fn rat(&mut self, r: &BigRat) -> Checked<()> {
        self.int(r.num())?;
        self.nat(r.den())
    }

    fn value(&mut self, value: &NormNumValue) -> Checked<()> {
        match value {
            NormNumValue::Nat(n) => {
                self.u8(0)?;
                self.nat(n)
            }
            NormNumValue::Int(i) => {
                self.u8(1)?;
                self.int(i)
            }
            NormNumValue::Rat(r) => {
                self.u8(2)?;
                self.rat(r)
            }
            NormNumValue::Bool(b) => {
                self.u8(3)?;
                self.bool(*b)
            }
            NormNumValue::Prop(p) => {
                self.u8(4)?;
                self.bool(*p)
            }
        }
    }

    /// Encode a [`NormNumTerm`] in preorder iteratively (zero recursion).
    fn term(&mut self, root: &NormNumTerm) -> Checked<()> {
        let mut stack: Vec<(&NormNumTerm, usize)> = vec![(root, 0)];
        let mut nodes = 0usize;
        while let Some((term, depth)) = stack.pop() {
            nodes += 1;
            self.meter.check_depth(depth)?;
            self.meter.check_nodes(nodes)?;
            match term {
                NormNumTerm::NatLit(n) => {
                    self.u8(0)?;
                    self.nat(n)?;
                }
                NormNumTerm::IntLit(i) => {
                    self.u8(1)?;
                    self.int(i)?;
                }
                NormNumTerm::RatLit(r) => {
                    self.u8(2)?;
                    self.rat(r)?;
                }
                NormNumTerm::BoolLit(b) => {
                    self.u8(3)?;
                    self.bool(*b)?;
                }
                NormNumTerm::Unary { op, arg } => {
                    self.u8(4)?;
                    self.u8(unary_tag(*op))?;
                    stack.push((arg, depth + 1));
                }
                NormNumTerm::Binary { op, lhs, rhs } => {
                    self.u8(5)?;
                    self.u8(binary_tag(*op))?;
                    stack.push((rhs, depth + 1));
                    stack.push((lhs, depth + 1));
                }
                NormNumTerm::Rel { op, lhs, rhs } => {
                    self.u8(6)?;
                    self.u8(rel_tag(*op))?;
                    stack.push((rhs, depth + 1));
                    stack.push((lhs, depth + 1));
                }
            }
        }
        Ok(())
    }
}

/// Encode a [`NormNumCertificate`] to canonical V1 `FLNNORMN` bytes.
/// Encoding preserves data only and does not verify arithmetic soundness.
// FLN-FL-INV-06-CERTIFICATE-ALIAS: norm-num-certificate-encode
pub fn encode_certificate(
    certificate: &NormNumCertificate,
    limits: NormNumLimits,
) -> Checked<Vec<u8>> {
    let mut never_cancel = || false;
    let mut meter = Meter {
        limits,
        used: 0,
        bytes: 0,
        cancelled: &mut never_cancel,
    };
    encode(certificate, &mut meter)
}

// FLN-FL-INV-06-CERTIFICATE-BOUNDARY: norm-num-certificate-encode
pub(super) fn encode(certificate: &NormNumCertificate, meter: &mut Meter<'_>) -> Checked<Vec<u8>> {
    if certificate.version != NORM_NUM_CERTIFICATE_VERSION {
        return Err(NormNumCertificateError::UnsupportedVersion(
            certificate.version,
        ));
    }
    meter.check_nodes(certificate.steps.len())?;
    let step_count = u32::try_from(certificate.steps.len())
        .map_err(|_| NormNumCertificateError::Encoding("step count overflow"))?;
    let mut encoder = Encoder {
        output: Vec::new(),
        meter,
    };
    encoder.bytes(MAGIC)?;
    encoder.u32(certificate.version)?;
    encoder.term(&certificate.root_input)?;
    encoder.u32(step_count)?;
    for step in &certificate.steps {
        match step {
            NormNumStep::NatLit { value } => {
                encoder.u8(0)?;
                encoder.nat(value)?;
            }
            NormNumStep::IntLit { value } => {
                encoder.u8(1)?;
                encoder.int(value)?;
            }
            NormNumStep::RatLit { value } => {
                encoder.u8(2)?;
                encoder.rat(value)?;
            }
            NormNumStep::BoolLit { value } => {
                encoder.u8(3)?;
                encoder.bool(*value)?;
            }
            NormNumStep::Unary { op, arg, result } => {
                encoder.u8(4)?;
                encoder.u8(unary_tag(*op))?;
                encoder.u32(*arg)?;
                encoder.value(result)?;
            }
            NormNumStep::Binary {
                op,
                lhs,
                rhs,
                result,
            } => {
                encoder.u8(5)?;
                encoder.u8(binary_tag(*op))?;
                encoder.u32(*lhs)?;
                encoder.u32(*rhs)?;
                encoder.value(result)?;
            }
            NormNumStep::Rel {
                op,
                lhs,
                rhs,
                result,
            } => {
                encoder.u8(6)?;
                encoder.u8(rel_tag(*op))?;
                encoder.u32(*lhs)?;
                encoder.u32(*rhs)?;
                encoder.value(result)?;
            }
        }
    }
    encoder.u32(certificate.conclusion)?;
    Ok(encoder.output)
}

struct Decoder<'a, 'b, 'c> {
    input: &'a [u8],
    position: usize,
    meter: &'b mut Meter<'c>,
}

impl<'a> Decoder<'a, '_, '_> {
    fn bytes(&mut self, count: usize) -> Checked<&'a [u8]> {
        let end = self
            .position
            .checked_add(count)
            .ok_or(NormNumCertificateError::Encoding("length overflow"))?;
        let slice = self
            .input
            .get(self.position..end)
            .ok_or(NormNumCertificateError::Encoding("truncated"))?;
        self.meter.tick(count as u64 + 1)?;
        self.position = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Checked<u8> {
        Ok(self.bytes(1)?[0])
    }

    fn u32(&mut self) -> Checked<u32> {
        Ok(u32::from_le_bytes(
            self.bytes(4)?
                .try_into()
                .expect("four bytes for little-endian u32"),
        ))
    }

    fn bool(&mut self) -> Checked<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(NormNumCertificateError::Encoding("non-boolean flag byte")),
        }
    }

    fn nat(&mut self) -> Checked<BigNat> {
        let len = self.u32()? as usize;
        let byte_len = len
            .checked_mul(8)
            .ok_or(NormNumCertificateError::Encoding("limb byte overflow"))?;
        if byte_len > self.input.len().saturating_sub(self.position) {
            return Err(NormNumCertificateError::Encoding("truncated"));
        }
        self.meter.check_limbs(len)?;
        let raw = self.bytes(byte_len)?;
        let mut limbs = Vec::new();
        self.meter.reserve(&mut limbs, len)?;
        for chunk in raw.as_chunks::<8>().0 {
            limbs.push(u64::from_le_bytes(*chunk));
        }
        if limbs.last().copied() == Some(0) {
            return Err(NormNumCertificateError::Encoding("noncanonical zero limb"));
        }
        Ok(BigNat::from_limbs_le(limbs))
    }

    fn int(&mut self) -> Checked<BigInt> {
        let negative = self.bool()?;
        let magnitude = self.nat()?;
        if negative && magnitude.is_zero() {
            return Err(NormNumCertificateError::Encoding("negative zero"));
        }
        Ok(BigInt::from_sign_magnitude(negative, magnitude))
    }

    fn rat(&mut self) -> Checked<BigRat> {
        let num = self.int()?;
        let den = self.nat()?;
        if den.is_zero() {
            return Err(NormNumCertificateError::Encoding(
                "zero rational denominator",
            ));
        }
        if num.is_zero() {
            if den != BigNat::from_u64(1) {
                return Err(NormNumCertificateError::Encoding(
                    "noncanonical zero rational",
                ));
            }
        } else {
            let g = self.meter.nat_gcd(num.magnitude(), &den)?;
            if g != BigNat::from_u64(1) {
                return Err(NormNumCertificateError::Encoding(
                    "unreduced rational fraction",
                ));
            }
        }
        Ok(BigRat::from_canonical(num, den).expect("canonicalized and checked above"))
    }

    fn value(&mut self) -> Checked<NormNumValue> {
        match self.u8()? {
            0 => Ok(NormNumValue::Nat(self.nat()?)),
            1 => Ok(NormNumValue::Int(self.int()?)),
            2 => Ok(NormNumValue::Rat(self.rat()?)),
            3 => Ok(NormNumValue::Bool(self.bool()?)),
            4 => Ok(NormNumValue::Prop(self.bool()?)),
            _ => Err(NormNumCertificateError::Encoding("unknown value tag")),
        }
    }

    /// Decode a preorder [`NormNumTerm`] iteratively (zero recursion).
    fn term(&mut self) -> Checked<NormNumTerm> {
        enum Build {
            Read(usize),
            Unary(NormNumUnaryOp),
            Binary(NormNumBinaryOp),
            Rel(NormNumRelOp),
        }

        let mut work = vec![Build::Read(0)];
        let mut out: Vec<NormNumTerm> = Vec::new();
        let mut nodes = 0usize;

        while let Some(item) = work.pop() {
            match item {
                Build::Read(depth) => {
                    nodes += 1;
                    self.meter.check_depth(depth)?;
                    self.meter.check_nodes(nodes)?;
                    match self.u8()? {
                        0 => out.push(NormNumTerm::NatLit(self.nat()?)),
                        1 => out.push(NormNumTerm::IntLit(self.int()?)),
                        2 => out.push(NormNumTerm::RatLit(self.rat()?)),
                        3 => out.push(NormNumTerm::BoolLit(self.bool()?)),
                        4 => {
                            let op = unary_from_tag(self.u8()?)?;
                            work.push(Build::Unary(op));
                            work.push(Build::Read(depth + 1));
                        }
                        5 => {
                            let op = binary_from_tag(self.u8()?)?;
                            work.push(Build::Binary(op));
                            work.push(Build::Read(depth + 1));
                            work.push(Build::Read(depth + 1));
                        }
                        6 => {
                            let op = rel_from_tag(self.u8()?)?;
                            work.push(Build::Rel(op));
                            work.push(Build::Read(depth + 1));
                            work.push(Build::Read(depth + 1));
                        }
                        _ => {
                            return Err(NormNumCertificateError::Encoding("unknown term tag"));
                        }
                    }
                }
                Build::Unary(op) => {
                    let arg = out.pop().expect("decoded unary operand");
                    out.push(NormNumTerm::Unary {
                        op,
                        arg: Box::new(arg),
                    });
                }
                Build::Binary(op) => {
                    let rhs = out.pop().expect("decoded binary rhs");
                    let lhs = out.pop().expect("decoded binary lhs");
                    out.push(NormNumTerm::Binary {
                        op,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    });
                }
                Build::Rel(op) => {
                    let rhs = out.pop().expect("decoded rel rhs");
                    let lhs = out.pop().expect("decoded rel lhs");
                    out.push(NormNumTerm::Rel {
                        op,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    });
                }
            }
        }
        Ok(out.pop().expect("decoded root term"))
    }
}

/// Decode a canonical V1 `FLNNORMN` certificate without verifying arithmetic
/// validity (semantic replay requires [`check_certificate`]).
// FLN-FL-INV-06-CERTIFICATE-ALIAS: norm-num-certificate-decode
pub fn decode_certificate(bytes: &[u8], limits: NormNumLimits) -> Checked<NormNumCertificate> {
    let mut never_cancel = || false;
    let mut meter = Meter {
        limits,
        used: 0,
        bytes: 0,
        cancelled: &mut never_cancel,
    };
    decode(bytes, &mut meter)
}

// FLN-FL-INV-06-CERTIFICATE-BOUNDARY: norm-num-certificate-decode
pub(super) fn decode(bytes: &[u8], meter: &mut Meter<'_>) -> Checked<NormNumCertificate> {
    if bytes.len() > meter.limits.max_certificate_bytes {
        return Err(Meter::limit(
            NormNumResource::CertificateBytes,
            meter.limits.max_certificate_bytes,
            bytes.len(),
        )
        .into());
    }
    let mut decoder = Decoder {
        input: bytes,
        position: 0,
        meter,
    };
    if decoder.bytes(MAGIC.len())? != MAGIC {
        return Err(NormNumCertificateError::Encoding("certificate magic"));
    }
    let version = decoder.u32()?;
    if version != NORM_NUM_CERTIFICATE_VERSION {
        return Err(NormNumCertificateError::UnsupportedVersion(version));
    }
    let root_input = decoder.term()?;
    let step_count = decoder.u32()? as usize;
    // Reject impossible step counts before charging or reserving capacity:
    // every encoded step requires at least its 1-byte tag.
    if step_count > bytes.len().saturating_sub(decoder.position) {
        return Err(NormNumCertificateError::Encoding("truncated"));
    }
    decoder.meter.check_nodes(step_count)?;
    let mut steps = Vec::new();
    decoder.meter.reserve(&mut steps, step_count)?;
    for _ in 0..step_count {
        let step = match decoder.u8()? {
            0 => NormNumStep::NatLit {
                value: decoder.nat()?,
            },
            1 => NormNumStep::IntLit {
                value: decoder.int()?,
            },
            2 => NormNumStep::RatLit {
                value: decoder.rat()?,
            },
            3 => NormNumStep::BoolLit {
                value: decoder.bool()?,
            },
            4 => NormNumStep::Unary {
                op: unary_from_tag(decoder.u8()?)?,
                arg: decoder.u32()?,
                result: decoder.value()?,
            },
            5 => NormNumStep::Binary {
                op: binary_from_tag(decoder.u8()?)?,
                lhs: decoder.u32()?,
                rhs: decoder.u32()?,
                result: decoder.value()?,
            },
            6 => NormNumStep::Rel {
                op: rel_from_tag(decoder.u8()?)?,
                lhs: decoder.u32()?,
                rhs: decoder.u32()?,
                result: decoder.value()?,
            },
            _ => return Err(NormNumCertificateError::Encoding("unknown step tag")),
        };
        steps.push(step);
    }
    let conclusion = decoder.u32()?;
    if decoder.position != bytes.len() {
        return Err(NormNumCertificateError::Encoding("trailing bytes"));
    }
    Ok(NormNumCertificate {
        version,
        root_input,
        steps,
        conclusion,
    })
}
