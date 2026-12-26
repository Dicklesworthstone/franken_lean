//! The fixed-width unsigned integers, on plain words.
//!
//! The general loop keeps a narrow integer as a small number and puts one of 64 bits
//! into a box. Here both are the word itself, so an operation is one of the machine's
//! and a mask. An operand too large for its width, or one that is no box where a box
//! is due, exists in ill-typed code only and is left to the general loop.

use super::super::fast_loop::FastNatBinOp;
use fln_core::lean_hash::mix_hash;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum Width {
    Eight,
    Sixteen,
    ThirtyTwo,
    SixtyFour,
}

impl Width {
    fn of(family: &str) -> Option<Self> {
        Some(match family {
            "UInt8" => Self::Eight,
            "UInt16" => Self::Sixteen,
            "UInt32" => Self::ThirtyTwo,
            "UInt64" | "USize" => Self::SixtyFour,
            _ => return None,
        })
    }

    const fn bits(self) -> u32 {
        match self {
            Self::Eight => 8,
            Self::Sixteen => 16,
            Self::ThirtyTwo => 32,
            Self::SixtyFour => 64,
        }
    }

    /// The largest integer of this width.
    pub(in super::super) const fn largest(self) -> usize {
        (u64::MAX >> (u64::BITS - self.bits())) as usize
    }

    /// Whether the general loop puts such an integer into a box.
    pub(in super::super) const fn is_boxed(self) -> bool {
        matches!(self, Self::SixtyFour)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    And,
    Or,
    Xor,
    ShiftLeft,
    ShiftRight,
    MixHash,
}

impl Arithmetic {
    pub(super) const fn commutes(self) -> bool {
        matches!(
            self,
            Self::Add | Self::Mul | Self::And | Self::Or | Self::Xor
        )
    }

    /// Both operands are integers of this width, and so is the answer.
    #[inline(always)]
    pub(super) fn on(self, width: Width, a: usize, b: usize) -> usize {
        let largest = width.largest();
        // Every width is a power of two.
        let distance = |b: usize| b as u32 & (width.bits() - 1);
        match self {
            Self::Add => a.wrapping_add(b) & largest,
            Self::Sub => a.wrapping_sub(b) & largest,
            Self::Mul => a.wrapping_mul(b) & largest,
            Self::Div => a.checked_div(b).unwrap_or(0),
            Self::Mod => a.checked_rem(b).unwrap_or(a),
            Self::And => a & b,
            Self::Or => a | b,
            Self::Xor => a ^ b,
            Self::ShiftLeft => a.wrapping_shl(distance(b)) & largest,
            Self::ShiftRight => a.wrapping_shr(distance(b)),
            Self::MixHash => mix_hash(a as u64, b as u64) as usize,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum Alone {
    Complement,
    Negate,
    Log2,
}

impl Alone {
    #[inline(always)]
    pub(super) fn on(self, width: Width, a: usize) -> usize {
        match self {
            Self::Complement => !a & width.largest(),
            Self::Negate => a.wrapping_neg() & width.largest(),
            Self::Log2 => a.checked_ilog2().unwrap_or(0) as usize,
        }
    }
}

/// What a native operation on fixed-width integers does.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum Fixed {
    Binary(Arithmetic, Width),
    Unary(Alone, Width),
    Compare(FastNatBinOp, Width),
    /// The low bits of a number.
    FromNumber(Width),
    ToNumber(Width),
    Convert {
        from: Width,
        to: Width,
    },
}

impl Fixed {
    pub(in super::super) fn of(row: &str) -> Option<Self> {
        // Where a word has fewer bits, it cannot stand for the larger integers.
        if usize::BITS < u64::BITS {
            return None;
        }
        if matches!(row, "extern:mixHash" | "extern:UInt64.mixHash") {
            return Some(Self::Binary(Arithmetic::MixHash, Width::SixtyFour));
        }
        let (family, method) = row.strip_prefix("extern:")?.split_once('.')?;
        let from = Width::of(family)?;
        if let Some(to) = method.strip_prefix("to").and_then(Width::of) {
            return Some(Self::Convert { from, to });
        }
        let binary = |operation| Self::Binary(operation, from);
        Some(match method {
            "add" => binary(Arithmetic::Add),
            "sub" => binary(Arithmetic::Sub),
            "mul" => binary(Arithmetic::Mul),
            "div" => binary(Arithmetic::Div),
            "mod" => binary(Arithmetic::Mod),
            "land" => binary(Arithmetic::And),
            "lor" => binary(Arithmetic::Or),
            "xor" => binary(Arithmetic::Xor),
            "shiftLeft" => binary(Arithmetic::ShiftLeft),
            "shiftRight" => binary(Arithmetic::ShiftRight),
            "complement" => Self::Unary(Alone::Complement, from),
            "neg" => Self::Unary(Alone::Negate, from),
            "log2" => Self::Unary(Alone::Log2, from),
            "decEq" => Self::Compare(FastNatBinOp::Beq, from),
            "decLe" => Self::Compare(FastNatBinOp::Ble, from),
            "decLt" => Self::Compare(FastNatBinOp::Lt, from),
            "ofNat" | "ofNatLT" | "ofBitVec" => Self::FromNumber(from),
            "toNat" | "toBitVec" => Self::ToNumber(from),
            _ => return None,
        })
    }

    /// The same for the operations that the fast loop has decoded already.
    pub(super) const fn of_decoded(op: FastNatBinOp) -> Option<Self> {
        use FastNatBinOp as Op;
        if usize::BITS < u64::BITS {
            return None;
        }
        Some(match op {
            Op::UInt8Add => Self::Binary(Arithmetic::Add, Width::Eight),
            Op::UInt8Sub => Self::Binary(Arithmetic::Sub, Width::Eight),
            Op::UInt8Mul => Self::Binary(Arithmetic::Mul, Width::Eight),
            Op::UInt8DecEq => Self::Compare(Op::Beq, Width::Eight),
            Op::UInt8DecLe => Self::Compare(Op::Ble, Width::Eight),
            Op::UInt8DecLt => Self::Compare(Op::Lt, Width::Eight),
            Op::UInt32Add => Self::Binary(Arithmetic::Add, Width::ThirtyTwo),
            Op::UInt32Sub => Self::Binary(Arithmetic::Sub, Width::ThirtyTwo),
            Op::UInt32Mul => Self::Binary(Arithmetic::Mul, Width::ThirtyTwo),
            Op::UInt32DecEq => Self::Compare(Op::Beq, Width::ThirtyTwo),
            Op::UInt32DecLe => Self::Compare(Op::Ble, Width::ThirtyTwo),
            Op::UInt32DecLt => Self::Compare(Op::Lt, Width::ThirtyTwo),
            _ => return None,
        })
    }

    /// The width of its operands, unless that is a number.
    pub(in super::super) const fn takes(self) -> Option<Width> {
        match self {
            Self::Binary(_, width)
            | Self::Unary(_, width)
            | Self::Compare(_, width)
            | Self::ToNumber(width)
            | Self::Convert { from: width, .. } => Some(width),
            Self::FromNumber(_) => None,
        }
    }

    /// The width of its answer, unless that is a number or a truth value.
    pub(super) const fn gives(self) -> Option<Width> {
        match self {
            Self::Binary(_, width)
            | Self::Unary(_, width)
            | Self::FromNumber(width)
            | Self::Convert { to: width, .. } => Some(width),
            Self::Compare(..) | Self::ToNumber(_) => None,
        }
    }
}
