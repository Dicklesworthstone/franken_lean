//! Bridges between Golem's boxed numbers and the pin's native scalar entries.
//!
//! This does not classify logical source UInt records as runtime scalars. The
//! source preparation layer must first validate their model and explicitly
//! adapt UInt/BitVec/Fin values to the private native representation.

use fln_comp::fir::ValueType;
use fln_olean::ir::IrType;

/// LCNF/Types.lean `Expr.boxed` and ExplicitBoxing.lean at the pinned compiler.
/// Float, Float32 and UInt64 own heap boxes; UInt32 uses the portable `tobject`
/// carrier. Float32 is never a tagged immediate despite its 32-bit payload.
/// A native call borrows these boxes while unboxing its value operands. Its
/// result is boxed again before any FIR register can contain it.
pub(super) fn representation(value: ValueType) -> Option<(IrType, IrType)> {
    match value {
        ValueType::Bool => Some((IrType::UInt8, IrType::Tagged)),
        ValueType::Float => Some((IrType::Float, IrType::Object)),
        ValueType::Float32 => Some((IrType::Float32, IrType::Object)),
        ValueType::UInt32 => Some((IrType::UInt32, IrType::TObject)),
        ValueType::UInt64 => Some((IrType::UInt64, IrType::Object)),
        _ => None,
    }
}

/// Exact value contracts for the pure word, floating-point and hash entries used by
/// source preparation. The generated census separately checks the entry,
/// effect and ownership. In particular, a familiar extern name cannot turn
/// an arbitrary Nat or logical constructor into a native word.
pub(super) fn signature(row: &str) -> Option<(&'static [ValueType], ValueType)> {
    use ValueType::{Bool, Float, Float32, Nat, String as Text, UInt32, UInt64};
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
        // These are the pin's scalar arithmetic entries, not host-libm
        // transcendentals. The native call determines NaN results; the public
        // ofBits/toBits boundary canonicalizes NaNs exactly as object.cpp does.
        "extern:Float.add" | "extern:Float.sub" | "extern:Float.mul" | "extern:Float.div" => {
            Some((&[Float, Float], Float))
        }
        "extern:Float.neg" => Some((&[Float], Float)),
        "extern:Float.beq" | "extern:Float.le" | "extern:Float.lt" | "extern:Float.decLe"
        | "extern:Float.decLt" => Some((&[Float, Float], Bool)),
        "extern:Float.ofBits" => Some((&[UInt64], Float)),
        "extern:Float.toBits" => Some((&[Float], UInt64)),
        "extern:Float32.add" | "extern:Float32.sub" | "extern:Float32.mul"
        | "extern:Float32.div" => Some((&[Float32, Float32], Float32)),
        "extern:Float32.neg" => Some((&[Float32], Float32)),
        "extern:Float32.beq"
        | "extern:Float32.le"
        | "extern:Float32.lt"
        | "extern:Float32.decLe"
        | "extern:Float32.decLt" => Some((&[Float32, Float32], Bool)),
        "extern:Float32.ofBits" => Some((&[UInt32], Float32)),
        "extern:Float32.toBits" => Some((&[Float32], UInt32)),
        "extern:Float.toUInt32" => Some((&[Float], UInt32)),
        "extern:Float.toUInt64" => Some((&[Float], UInt64)),
        "extern:Float32.toUInt32" => Some((&[Float32], UInt32)),
        "extern:Float32.toUInt64" => Some((&[Float32], UInt64)),
        "extern:UInt32.toFloat" => Some((&[UInt32], Float)),
        "extern:UInt64.toFloat" => Some((&[UInt64], Float)),
        "extern:UInt32.toFloat32" => Some((&[UInt32], Float32)),
        "extern:UInt64.toFloat32" => Some((&[UInt64], Float32)),
        "extern:Float.toFloat32" => Some((&[Float], Float32)),
        "extern:Float32.toFloat" => Some((&[Float32], Float)),
        _ => {
            let (family, operation) = row.strip_prefix("extern:")?.split_once('.')?;
            crate::source_intrinsics::float::scalar_math_signature(family, operation)
        }
    }
}
