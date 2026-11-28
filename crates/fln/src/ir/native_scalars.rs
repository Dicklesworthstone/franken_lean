//! Bridges between Golem's boxed words and the pin's native scalar entries.
//!
//! This does not classify logical source UInt records as runtime scalars. The
//! source preparation layer must first validate their model and explicitly
//! adapt UInt/BitVec/Fin values to the private native representation.

use fln_comp::fir::ValueType;
use fln_olean::ir::IrType;

/// LCNF/Types.lean `Expr.boxed` and ExplicitBoxing.lean at the pinned compiler.
/// UInt64 always owns a heap box; UInt32 uses the portable `tobject` carrier.
/// A native call borrows these boxes while unboxing its value operands. Its
/// result is boxed again before any FIR register can contain it.
pub(super) fn representation(value: ValueType) -> Option<(IrType, IrType)> {
    match value {
        ValueType::Bool => Some((IrType::UInt8, IrType::Tagged)),
        ValueType::UInt32 => Some((IrType::UInt32, IrType::TObject)),
        ValueType::UInt64 => Some((IrType::UInt64, IrType::Object)),
        _ => None,
    }
}

/// Exact value contracts for the pure unsigned-word and hash entries used by
/// source preparation. The generated census separately checks the entry,
/// effect and ownership. In particular, a familiar extern name cannot turn
/// an arbitrary Nat or logical constructor into a native word.
pub(super) fn signature(row: &str) -> Option<(&'static [ValueType], ValueType)> {
    use ValueType::{Bool, Nat, String as Text, UInt32, UInt64};
    match row {
        "extern:UInt32.add"
        | "extern:UInt32.sub"
        | "extern:UInt32.mul"
        | "extern:UInt32.div"
        | "extern:UInt32.mod"
        | "extern:UInt32.land"
        | "extern:UInt32.lor"
        | "extern:UInt32.xor"
        | "extern:UInt32.shiftLeft"
        | "extern:UInt32.shiftRight" => Some((&[UInt32, UInt32], UInt32)),
        "extern:UInt32.complement" | "extern:UInt32.neg" | "extern:UInt32.log2" => {
            Some((&[UInt32], UInt32))
        }
        "extern:UInt32.decEq" | "extern:UInt32.decLe" | "extern:UInt32.decLt" => {
            Some((&[UInt32, UInt32], Bool))
        }
        "extern:UInt32.ofNat" => Some((&[Nat], UInt32)),
        "extern:UInt32.toNat" => Some((&[UInt32], Nat)),
        "extern:UInt32.toUInt64" => Some((&[UInt32], UInt64)),
        "extern:UInt64.add"
        | "extern:UInt64.sub"
        | "extern:UInt64.mul"
        | "extern:UInt64.div"
        | "extern:UInt64.mod"
        | "extern:UInt64.land"
        | "extern:UInt64.lor"
        | "extern:UInt64.xor"
        | "extern:UInt64.shiftLeft"
        | "extern:UInt64.shiftRight"
        | "extern:mixHash" => Some((&[UInt64, UInt64], UInt64)),
        "extern:UInt64.complement" | "extern:UInt64.neg" | "extern:UInt64.log2" => {
            Some((&[UInt64], UInt64))
        }
        "extern:UInt64.decEq" | "extern:UInt64.decLe" | "extern:UInt64.decLt" => {
            Some((&[UInt64, UInt64], Bool))
        }
        "extern:UInt64.ofNat" => Some((&[Nat], UInt64)),
        "extern:UInt64.toNat" => Some((&[UInt64], Nat)),
        "extern:UInt64.toUInt32" => Some((&[UInt64], UInt32)),
        "extern:String.hash" => Some((&[Text], UInt64)),
        _ => None,
    }
}
