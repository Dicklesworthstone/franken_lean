//! Exact pin-derived native telescopes for higher-order primitive code.
//! The generated census remains the ABI authority. These reviewed signatures
//! supply the compiler's IR representations; input declarations cannot supply
//! their own arity, ownership, scalar boxing, or implementation.

use super::{GeneratedExternRow, IrExecutionError, IrType, Name, inferred_arity};

mod expressions;
mod levels;
mod names;
mod signed_words;
mod string_views;

#[derive(Clone, Copy)]
pub(super) struct PrimitiveSignature {
    pub(super) parameters: &'static [IrType],
    pub(super) result: &'static IrType,
    /// Raw Reference IR borrowing, when the census has a generic VM ownership
    /// rule rather than the native scalar/borrowed telescope.
    pub(super) exact_borrowed: Option<&'static [bool]>,
}

struct Review {
    name: &'static str,
    symbol: &'static str,
    module: &'static str,
    kind: &'static str,
    ownership: &'static str,
    signature: PrimitiveSignature,
}

pub(super) fn signature(
    row: &GeneratedExternRow,
) -> Result<Option<PrimitiveSignature>, IrExecutionError> {
    let Some(review) = natural(row)
        .or_else(|| integer(row))
        .or_else(|| string(row))
        .or_else(|| string_views::review(row))
        .or_else(|| word(row))
        .or_else(|| signed_words::review(row))
        .or_else(|| float_word_conversion(row))
        .or_else(|| floating(row))
        .or_else(|| floating_math(row))
        .or_else(|| float_array(row))
        .or_else(|| byte_array(row))
        .or_else(|| expressions::review(row))
        .or_else(|| levels::review(row))
        .or_else(|| names::review(row))
    else {
        return Ok(None);
    };
    if row.name != review.name
        || row.symbol != review.symbol
        || row.module != review.module
        || row.kind != review.kind
        || row.ownership != review.ownership
        || row.levels != 0
        || row.arity as usize != review.signature.parameters.len()
        || review
            .signature
            .exact_borrowed
            .is_some_and(|borrowed| borrowed.len() != review.signature.parameters.len())
        || row.effect != "pure"
        || row.safety != "safe"
        || row.entry_class != "standard"
        || row.entry_scope != "all"
        || row.partition != "toolchain-api"
        || row.mode != "all"
        || row.profile != "faithful,sound"
        || inferred_arity(row)? != review.signature.parameters.len()
    {
        return Err(IrExecutionError::NativeContract {
            declaration: Name::from_components(row.name.split('.')),
            detail: "primitive differs from its reviewed native IR signature".to_owned(),
        });
    }
    Ok(Some(review.signature))
}

/// ByteArray's ordinary externs use both boxed arrays and scalar bytes, words
/// and Booleans. Proof-bearing get/set/uget/uset remain in array_proofs. The
/// source telescopes are pinned by Init.Prelude, Init.Data.ByteArray.Basic and
/// Init.Data.String.Basic; the generic copySlice ownership row does not encode
/// the source compiler's separate borrowed/consumed parameter annotations.
fn byte_array(row: &GeneratedExternRow) -> Option<Review> {
    let (name, symbol, module, kind, ownership, parameters, result): (
        _,
        _,
        _,
        _,
        _,
        &'static [IrType],
        &'static IrType,
    ) = match row.id {
        "extern:ByteArray.mk" => (
            "ByteArray.mk",
            "lean_byte_array_mk",
            "Init.Prelude",
            "ctor",
            "abi((a: owned_arg) -> owned_res)",
            &[IrType::Object],
            &IrType::Object,
        ),
        "extern:ByteArray.data" => (
            "ByteArray.data",
            "lean_byte_array_data",
            "Init.Prelude",
            "defn",
            "abi((a: owned_arg) -> owned_res)",
            &[IrType::Object],
            &IrType::Object,
        ),
        "extern:ByteArray.emptyWithCapacity" => (
            "ByteArray.emptyWithCapacity",
            "lean_mk_empty_byte_array",
            "Init.Prelude",
            "defn",
            "abi((capacity: borrowed_arg) -> owned_res)",
            &[IrType::TObject],
            &IrType::Object,
        ),
        "extern:ByteArray.push" => (
            "ByteArray.push",
            "lean_byte_array_push",
            "Init.Prelude",
            "defn",
            "abi((a: owned_arg, b: value) -> owned_res)",
            &[IrType::Object, IrType::UInt8],
            &IrType::Object,
        ),
        "extern:ByteArray.size" => (
            "ByteArray.size",
            "lean_byte_array_size",
            "Init.Prelude",
            "defn",
            "abi((a: borrowed_arg) -> owned_res)",
            &[IrType::Object],
            &IrType::Tagged,
        ),
        "extern:ByteArray.usize" => (
            "ByteArray.usize",
            "lean_sarray_size",
            "Init.Data.ByteArray.Basic",
            "defn",
            "abi((o: borrowed_arg) -> value)",
            &[IrType::Object],
            &IrType::USize,
        ),
        "extern:ByteArray.get!" => (
            "ByteArray.get!",
            "lean_byte_array_get",
            "Init.Data.ByteArray.Basic",
            "defn",
            "abi((a: borrowed_arg, i: borrowed_arg) -> value)",
            &[IrType::Object, IrType::TObject],
            &IrType::UInt8,
        ),
        "extern:ByteArray.set!" => (
            "ByteArray.set!",
            "lean_byte_array_set",
            "Init.Data.ByteArray.Basic",
            "defn",
            "abi((a: owned_arg, i: borrowed_arg, b: value) -> owned_res)",
            &[IrType::Object, IrType::TObject, IrType::UInt8],
            &IrType::Object,
        ),
        "extern:ByteArray.beq" => (
            "ByteArray.beq",
            "lean_sarray_dec_eq",
            "Init.Data.ByteArray.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> value)",
            &[IrType::Object, IrType::Object],
            &IrType::UInt8,
        ),
        "extern:ByteArray.decEq" => (
            "ByteArray.decEq",
            "lean_sarray_dec_eq",
            "Init.Data.ByteArray.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> value)",
            &[IrType::Object, IrType::Object],
            &IrType::UInt8,
        ),
        "extern:ByteArray.hash" => (
            "ByteArray.hash",
            "lean_byte_array_hash",
            "Init.Data.ByteArray.Basic",
            "opaque",
            "abi((a: borrowed_arg) -> value)",
            &[IrType::Object],
            &IrType::UInt64,
        ),
        "extern:ByteArray.copySlice" => (
            "ByteArray.copySlice",
            "lean_byte_array_copy_slice",
            "Init.Data.ByteArray.Basic",
            "defn",
            "rule(borrowed-args,owned-result)",
            &[
                IrType::Object,
                IrType::TObject,
                IrType::Object,
                IrType::TObject,
                IrType::TObject,
                IrType::UInt8,
            ],
            &IrType::Object,
        ),
        "extern:ByteArray.validateUTF8" => (
            "ByteArray.validateUTF8",
            "lean_string_validate_utf8",
            "Init.Data.String.Basic",
            "defn",
            "rule(borrowed-args,owned-result)",
            &[IrType::Object],
            &IrType::UInt8,
        ),
        _ => return None,
    };
    Some(Review {
        name,
        symbol,
        module,
        kind,
        ownership,
        signature: PrimitiveSignature {
            parameters,
            result,
            exact_borrowed: if row.id == "extern:ByteArray.copySlice" {
                Some(&[true, false, false, false, false, false])
            } else {
                None
            },
        },
    })
}

/// FloatArray is an opaque packed object in native IR, while every element
/// crosses its scalar ABI as Float. The proof-bearing methods are covered by
/// array_proofs so their erased suffix remains in first-class boxed calls.
fn float_array(row: &GeneratedExternRow) -> Option<Review> {
    let (name, symbol, kind, ownership, parameters, result): (
        _,
        _,
        _,
        _,
        &'static [IrType],
        &'static IrType,
    ) = match row.id {
        "extern:FloatArray.mk" => (
            "FloatArray.mk",
            "lean_float_array_mk",
            "ctor",
            "abi((a: owned_arg) -> owned_res)",
            &[IrType::Object],
            &IrType::Object,
        ),
        "extern:FloatArray.data" => (
            "FloatArray.data",
            "lean_float_array_data",
            "defn",
            "abi((a: owned_arg) -> owned_res)",
            &[IrType::Object],
            &IrType::Object,
        ),
        "extern:FloatArray.emptyWithCapacity" => (
            "FloatArray.emptyWithCapacity",
            "lean_mk_empty_float_array",
            "defn",
            "abi((capacity: borrowed_arg) -> owned_res)",
            &[IrType::TObject],
            &IrType::Object,
        ),
        "extern:FloatArray.push" => (
            "FloatArray.push",
            "lean_float_array_push",
            "defn",
            "abi((a: owned_arg, d: value) -> owned_res)",
            &[IrType::Object, IrType::Float],
            &IrType::Object,
        ),
        "extern:FloatArray.get!" => (
            "FloatArray.get!",
            "lean_float_array_get",
            "defn",
            "abi((a: borrowed_arg, i: borrowed_arg) -> value)",
            &[IrType::Object, IrType::TObject],
            &IrType::Float,
        ),
        "extern:FloatArray.set!" => (
            "FloatArray.set!",
            "lean_float_array_set",
            "defn",
            "abi((a: owned_arg, i: borrowed_arg, d: value) -> owned_res)",
            &[IrType::Object, IrType::TObject, IrType::Float],
            &IrType::Object,
        ),
        "extern:FloatArray.size" => (
            "FloatArray.size",
            "lean_float_array_size",
            "defn",
            "abi((a: borrowed_arg) -> owned_res)",
            &[IrType::Object],
            &IrType::Tagged,
        ),
        "extern:FloatArray.usize" => (
            "FloatArray.usize",
            "lean_sarray_size",
            "defn",
            "abi((o: borrowed_arg) -> value)",
            &[IrType::Object],
            &IrType::USize,
        ),
        _ => return None,
    };
    Some(Review {
        name,
        symbol,
        module: "Init.Data.FloatArray.Basic",
        kind,
        ownership,
        signature: PrimitiveSignature {
            parameters,
            result,
            exact_borrowed: None,
        },
    })
}

/// Float and SInt modules both publish conversions. Signed word results use
/// the matching unsigned IR type to carry their two's-complement bits.
fn float_word_conversion(row: &GeneratedExternRow) -> Option<Review> {
    macro_rules! conversion {
        ($source:ident, $target:ident, $symbol:literal, $module:ident) => {
            conversion!(
                $source,
                $target,
                $symbol,
                $target,
                concat!("Init.Data.Float.", stringify!($module))
            )
        };
        ($source:ident, $target:ident, $symbol:literal, signed $carrier:ident) => {
            conversion!(
                $source,
                $target,
                $symbol,
                $carrier,
                concat!("Init.Data.SInt.", stringify!($source))
            )
        };
        ($source:ident, $target:ident, $symbol:literal, $carrier:ident, $module:expr) => {
            Review {
                name: concat!(stringify!($source), ".to", stringify!($target)),
                symbol: concat!("lean_", $symbol),
                module: $module,
                kind: "defn",
                ownership: "abi((a: value) -> value)",
                signature: PrimitiveSignature {
                    parameters: &[IrType::$source],
                    result: &IrType::$carrier,
                    exact_borrowed: None,
                },
            }
        };
    }
    Some(match row.id {
        "extern:Float.toUInt8" => conversion!(Float, UInt8, "float_to_uint8", Float),
        "extern:UInt8.toFloat" => conversion!(UInt8, Float, "uint8_to_float", Float),
        "extern:Float.toUInt16" => conversion!(Float, UInt16, "float_to_uint16", Float),
        "extern:UInt16.toFloat" => conversion!(UInt16, Float, "uint16_to_float", Float),
        "extern:Float.toUInt32" => conversion!(Float, UInt32, "float_to_uint32", Float),
        "extern:UInt32.toFloat" => conversion!(UInt32, Float, "uint32_to_float", Float),
        "extern:Float.toUInt64" => conversion!(Float, UInt64, "float_to_uint64", Float),
        "extern:UInt64.toFloat" => conversion!(UInt64, Float, "uint64_to_float", Float),
        "extern:Float.toUSize" => conversion!(Float, USize, "float_to_usize", Float),
        "extern:USize.toFloat" => conversion!(USize, Float, "usize_to_float", Float),
        "extern:Float32.toUInt8" => conversion!(Float32, UInt8, "float32_to_uint8", Float32),
        "extern:UInt8.toFloat32" => conversion!(UInt8, Float32, "uint8_to_float32", Float32),
        "extern:Float32.toUInt16" => conversion!(Float32, UInt16, "float32_to_uint16", Float32),
        "extern:UInt16.toFloat32" => conversion!(UInt16, Float32, "uint16_to_float32", Float32),
        "extern:Float32.toUInt32" => conversion!(Float32, UInt32, "float32_to_uint32", Float32),
        "extern:UInt32.toFloat32" => conversion!(UInt32, Float32, "uint32_to_float32", Float32),
        "extern:Float32.toUInt64" => conversion!(Float32, UInt64, "float32_to_uint64", Float32),
        "extern:UInt64.toFloat32" => conversion!(UInt64, Float32, "uint64_to_float32", Float32),
        "extern:Float32.toUSize" => conversion!(Float32, USize, "float32_to_usize", Float32),
        "extern:USize.toFloat32" => conversion!(USize, Float32, "usize_to_float32", Float32),
        "extern:Float.toInt8" => conversion!(Float, Int8, "float_to_int8", signed UInt8),
        "extern:Float.toInt16" => conversion!(Float, Int16, "float_to_int16", signed UInt16),
        "extern:Float.toInt32" => conversion!(Float, Int32, "float_to_int32", signed UInt32),
        "extern:Float.toInt64" => conversion!(Float, Int64, "float_to_int64", signed UInt64),
        "extern:Float.toISize" => conversion!(Float, ISize, "float_to_isize", signed USize),
        "extern:Float32.toInt8" => conversion!(Float32, Int8, "float32_to_int8", signed UInt8),
        "extern:Float32.toInt16" => conversion!(Float32, Int16, "float32_to_int16", signed UInt16),
        "extern:Float32.toInt32" => conversion!(Float32, Int32, "float32_to_int32", signed UInt32),
        "extern:Float32.toInt64" => conversion!(Float32, Int64, "float32_to_int64", signed UInt64),
        "extern:Float32.toISize" => conversion!(Float32, ISize, "float32_to_isize", signed USize),
        _ => return None,
    })
}

/// The pin boxes Float/Float32 closures as constructor objects, including
/// Float32 even though its bit-conversion partner UInt32 boxes as TObject.
/// Keep the bit boundary explicit: ofBits/toBits retain the native public
/// NaN normalization contract rather than acting as unchecked casts.
fn floating(row: &GeneratedExternRow) -> Option<Review> {
    let (family, operation) = row.id.strip_prefix("extern:")?.split_once('.')?;
    // The pinned formatter repeatedly indents nested macro matchers.
    #[rustfmt::skip]
    macro_rules! family {
        ($family:literal, $c:literal, $float:ident, $word:ident) => {{
            macro_rules! review {
                (
                    $operation:literal,
                    $symbol:literal,
                    $parameters:expr,
                    $result:expr,
                    $ownership:literal
                ) => {
                    Some(Review {
                        name: concat!($family, ".", $operation),
                        symbol: concat!($c, "_", $symbol),
                        module: concat!("Init.Data.Float.", $family),
                        kind: "defn",
                        ownership: $ownership,
                        signature: PrimitiveSignature {
                            parameters: $parameters,
                            result: $result,
                            exact_borrowed: None,
                        },
                    })
                };
            }
            match operation {
                "add" => review!(
                    "add",
                    "add",
                    &[IrType::$float, IrType::$float],
                    &IrType::$float,
                    "abi((a: value, b: value) -> value)"
                ),
                "sub" => review!(
                    "sub",
                    "sub",
                    &[IrType::$float, IrType::$float],
                    &IrType::$float,
                    "abi((a: value, b: value) -> value)"
                ),
                "mul" => review!(
                    "mul",
                    "mul",
                    &[IrType::$float, IrType::$float],
                    &IrType::$float,
                    "abi((a: value, b: value) -> value)"
                ),
                "div" => review!(
                    "div",
                    "div",
                    &[IrType::$float, IrType::$float],
                    &IrType::$float,
                    "abi((a: value, b: value) -> value)"
                ),
                "neg" => review!(
                    "neg",
                    "negate",
                    &[IrType::$float],
                    &IrType::$float,
                    "abi((a: value) -> value)"
                ),
                "beq" => review!(
                    "beq",
                    "beq",
                    &[IrType::$float, IrType::$float],
                    &IrType::UInt8,
                    "abi((a: value, b: value) -> value)"
                ),
                "le" => review!(
                    "le",
                    "decLe",
                    &[IrType::$float, IrType::$float],
                    &IrType::UInt8,
                    "abi((a: value, b: value) -> value)"
                ),
                "lt" => review!(
                    "lt",
                    "decLt",
                    &[IrType::$float, IrType::$float],
                    &IrType::UInt8,
                    "abi((a: value, b: value) -> value)"
                ),
                "decLe" => review!(
                    "decLe",
                    "decLe",
                    &[IrType::$float, IrType::$float],
                    &IrType::UInt8,
                    "abi((a: value, b: value) -> value)"
                ),
                "decLt" => review!(
                    "decLt",
                    "decLt",
                    &[IrType::$float, IrType::$float],
                    &IrType::UInt8,
                    "abi((a: value, b: value) -> value)"
                ),
                "ofBits" => review!(
                    "ofBits",
                    "of_bits",
                    &[IrType::$word],
                    &IrType::$float,
                    "abi((u: value) -> value)"
                ),
                "toBits" => review!(
                    "toBits",
                    "to_bits",
                    &[IrType::$float],
                    &IrType::$word,
                    "abi((d: value) -> value)"
                ),
                _ => None,
            }
        }};
    }
    match family {
        "Float" => family!("Float", "lean_float", Float, UInt64),
        "Float32" => family!("Float32", "lean_float32", Float32, UInt32),
        _ => None,
    }
}

/// The remaining scalar math rows name C libm symbols in the pin, but Golem
/// executes their existing owned fln-libm implementations. A symbol name is
/// contract data here, never permission to call the host math library.
fn floating_math(row: &GeneratedExternRow) -> Option<Review> {
    // Both width conversions are declared in Init.Data.Float32, including
    // Float.toFloat32. Do not infer a declaration's module from its namespace.
    let conversion = match row.id {
        "extern:Float.toFloat32" => Some((
            "Float.toFloat32",
            "lean_float_to_float32",
            &[IrType::Float] as &'static [IrType],
            &IrType::Float32,
        )),
        "extern:Float32.toFloat" => Some((
            "Float32.toFloat",
            "lean_float32_to_float",
            &[IrType::Float32] as &'static [IrType],
            &IrType::Float,
        )),
        _ => None,
    };
    if let Some((name, symbol, parameters, result)) = conversion {
        return Some(Review {
            name,
            symbol,
            module: "Init.Data.Float.Float32",
            kind: "opaque",
            ownership: "abi((a: value) -> value)",
            signature: PrimitiveSignature {
                parameters,
                result,
                exact_borrowed: None,
            },
        });
    }
    let (family, operation) = row.id.strip_prefix("extern:")?.split_once('.')?;
    #[rustfmt::skip]
    macro_rules! family {
        ($family:literal, $float:ident, $c:literal, $suffix:literal) => {{
            macro_rules! review {
                ($operation:literal, $symbol:expr, $parameters:expr,
                 $result:expr, $ownership:literal) => {
                    Some(Review {
                        name: concat!($family, ".", $operation),
                        symbol: $symbol,
                        module: concat!("Init.Data.Float.", $family),
                        kind: if matches!($operation, "abs" | "sqrt" | "isNaN" | "isFinite" | "isInf") {
                            "defn"
                        } else {
                            "opaque"
                        },
                        ownership: $ownership,
                        signature: PrimitiveSignature {
                            parameters: $parameters,
                            result: $result,
                            exact_borrowed: None,
                        },
                    })
                };
            }
            macro_rules! unary {
                ($operation:literal, $symbol:literal) => {
                    review!($operation, concat!($symbol, $suffix),
                        &[IrType::$float], &IrType::$float,
                        "rule(scalar-args,scalar-result)")
                };
            }
            match operation {
                "abs" => unary!("abs", "fabs"),
                "sqrt" => unary!("sqrt", "sqrt"),
                "ceil" => unary!("ceil", "ceil"),
                "floor" => unary!("floor", "floor"),
                "round" => unary!("round", "round"),
                "sin" => unary!("sin", "sin"),
                "cos" => unary!("cos", "cos"),
                "tan" => unary!("tan", "tan"),
                "asin" => unary!("asin", "asin"),
                "acos" => unary!("acos", "acos"),
                "atan" => unary!("atan", "atan"),
                "sinh" => unary!("sinh", "sinh"),
                "cosh" => unary!("cosh", "cosh"),
                "tanh" => unary!("tanh", "tanh"),
                "asinh" => unary!("asinh", "asinh"),
                "acosh" => unary!("acosh", "acosh"),
                "atanh" => unary!("atanh", "atanh"),
                "exp" => unary!("exp", "exp"),
                "exp2" => unary!("exp2", "exp2"),
                "log" => unary!("log", "log"),
                "log2" => unary!("log2", "log2"),
                "log10" => unary!("log10", "log10"),
                "cbrt" => unary!("cbrt", "cbrt"),
                "pow" => review!("pow", concat!("pow", $suffix),
                    &[IrType::$float, IrType::$float], &IrType::$float,
                    "rule(scalar-args,scalar-result)"),
                "atan2" => review!("atan2", concat!("atan2", $suffix),
                    &[IrType::$float, IrType::$float], &IrType::$float,
                    "rule(scalar-args,scalar-result)"),
                "isNaN" => review!("isNaN", concat!($c, "_isnan"),
                    &[IrType::$float], &IrType::UInt8,
                    "abi((a: value) -> value)"),
                "isFinite" => review!("isFinite", concat!($c, "_isfinite"),
                    &[IrType::$float], &IrType::UInt8,
                    "abi((a: value) -> value)"),
                "isInf" => review!("isInf", concat!($c, "_isinf"),
                    &[IrType::$float], &IrType::UInt8,
                    "abi((a: value) -> value)"),
                _ => None,
            }
        }};
    }
    match family {
        "Float" => family!("Float", Float, "lean_float", ""),
        "Float32" => family!("Float32", Float32, "lean_float32", "f"),
        _ => None,
    }
}

fn natural(row: &GeneratedExternRow) -> Option<Review> {
    if row.id == "extern:Nat.powMod" {
        return Some(Review {
            name: "Nat.powMod",
            symbol: "lean_nat_powmod",
            module: "Init.Data.Nat.PowMod",
            kind: "defn",
            ownership: "abi((b: borrowed_arg, e: borrowed_arg, m: borrowed_arg) -> owned_res)",
            signature: PrimitiveSignature {
                parameters: &[IrType::TObject, IrType::TObject, IrType::TObject],
                result: &IrType::TObject,
                exact_borrowed: None,
            },
        });
    }
    let (name, symbol, comparison, unary) = match row.id {
        "extern:Nat.add" => ("Nat.add", "lean_nat_add", false, false),
        "extern:Nat.sub" => ("Nat.sub", "lean_nat_sub", false, false),
        "extern:Nat.mul" => ("Nat.mul", "lean_nat_mul", false, false),
        "extern:Nat.div" => ("Nat.div", "lean_nat_div", false, false),
        "extern:Nat.mod" => ("Nat.mod", "lean_nat_mod", false, false),
        "extern:Nat.pow" => ("Nat.pow", "lean_nat_pow", false, false),
        "extern:Nat.pred" => ("Nat.pred", "lean_nat_pred", false, true),
        "extern:Nat.gcd" => ("Nat.gcd", "lean_nat_gcd", false, false),
        "extern:Nat.land" => ("Nat.land", "lean_nat_land", false, false),
        "extern:Nat.lor" => ("Nat.lor", "lean_nat_lor", false, false),
        "extern:Nat.xor" => ("Nat.xor", "lean_nat_lxor", false, false),
        "extern:Nat.shiftLeft" => ("Nat.shiftLeft", "lean_nat_shiftl", false, false),
        "extern:Nat.shiftRight" => ("Nat.shiftRight", "lean_nat_shiftr", false, false),
        "extern:Nat.log2" => ("Nat.log2", "lean_nat_log2", false, true),
        "extern:Nat.beq" => ("Nat.beq", "lean_nat_dec_eq", true, false),
        "extern:Nat.ble" => ("Nat.ble", "lean_nat_dec_le", true, false),
        "extern:Nat.decEq" => ("Nat.decEq", "lean_nat_dec_eq", true, false),
        "extern:Nat.decLe" => ("Nat.decLe", "lean_nat_dec_le", true, false),
        "extern:Nat.decLt" => ("Nat.decLt", "lean_nat_dec_lt", true, false),
        _ => return None,
    };
    Some(Review {
        name,
        symbol,
        module: match row.id {
            "extern:Nat.gcd" => "Init.Data.Nat.Gcd",
            "extern:Nat.log2" => "Init.Data.Nat.Log2",
            "extern:Nat.land"
            | "extern:Nat.lor"
            | "extern:Nat.xor"
            | "extern:Nat.shiftLeft"
            | "extern:Nat.shiftRight" => "Init.Data.Nat.Bitwise.Basic",
            _ => "Init.Prelude",
        },
        kind: "defn",
        ownership: if row.id == "extern:Nat.log2" {
            "abi((a: borrowed_arg) -> owned_res)"
        } else if unary {
            "abi((n: borrowed_arg) -> owned_res)"
        } else if comparison {
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> value)"
        } else {
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> owned_res)"
        },
        signature: PrimitiveSignature {
            exact_borrowed: None,
            parameters: if unary {
                &[IrType::TObject]
            } else {
                &[IrType::TObject, IrType::TObject]
            },
            result: if comparison {
                &IrType::UInt8
            } else {
                &IrType::TObject
            },
        },
    })
}

fn integer(row: &GeneratedExternRow) -> Option<Review> {
    let (name, symbol, module, kind, ownership, parameters, result): (
        _,
        _,
        _,
        _,
        _,
        &'static [IrType],
        &'static IrType,
    ) = match row.id {
        "extern:Int.add" => (
            "Int.add",
            "lean_int_add",
            "Init.Data.Int.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> owned_res)",
            &[IrType::TObject, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.sub" => (
            "Int.sub",
            "lean_int_sub",
            "Init.Data.Int.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> owned_res)",
            &[IrType::TObject, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.mul" => (
            "Int.mul",
            "lean_int_mul",
            "Init.Data.Int.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> owned_res)",
            &[IrType::TObject, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.ediv" => (
            "Int.ediv",
            "lean_int_ediv",
            "Init.Data.Int.DivMod.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> owned_res)",
            &[IrType::TObject, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.emod" => (
            "Int.emod",
            "lean_int_emod",
            "Init.Data.Int.DivMod.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> owned_res)",
            &[IrType::TObject, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.tdiv" => (
            "Int.tdiv",
            "lean_int_div",
            "Init.Data.Int.DivMod.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> owned_res)",
            &[IrType::TObject, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.tmod" => (
            "Int.tmod",
            "lean_int_mod",
            "Init.Data.Int.DivMod.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> owned_res)",
            &[IrType::TObject, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.neg" => (
            "Int.neg",
            "lean_int_neg",
            "Init.Data.Int.Basic",
            "defn",
            "abi((a: borrowed_arg) -> owned_res)",
            &[IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.natAbs" => (
            "Int.natAbs",
            "lean_nat_abs",
            "Init.Data.Int.Basic",
            "defn",
            "abi((i: borrowed_arg) -> owned_res)",
            &[IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.ofNat" => (
            "Int.ofNat",
            "lean_nat_to_int",
            "Init.Data.Int.Basic",
            "ctor",
            "abi((a: owned_arg) -> owned_res)",
            &[IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.negSucc" => (
            "Int.negSucc",
            "lean_int_neg_succ_of_nat",
            "Init.Data.Int.Basic",
            "ctor",
            "abi((a: owned_arg) -> owned_res)",
            &[IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Int.decEq" => (
            "Int.decEq",
            "lean_int_dec_eq",
            "Init.Data.Int.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> value)",
            &[IrType::TObject, IrType::TObject],
            &IrType::UInt8,
        ),
        "extern:Int.decLe" => (
            "Int.decLe",
            "lean_int_dec_le",
            "Init.Data.Int.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> value)",
            &[IrType::TObject, IrType::TObject],
            &IrType::UInt8,
        ),
        "extern:Int.decLt" => (
            "Int.decLt",
            "lean_int_dec_lt",
            "Init.Data.Int.Basic",
            "defn",
            "abi((a1: borrowed_arg, a2: borrowed_arg) -> value)",
            &[IrType::TObject, IrType::TObject],
            &IrType::UInt8,
        ),
        "extern:Int.decNonneg" => (
            "Int.decNonneg",
            "lean_int_dec_nonneg",
            "Init.Data.Int.Basic",
            "defn",
            "abi((a: borrowed_arg) -> value)",
            &[IrType::TObject],
            &IrType::UInt8,
        ),
        // divExact has an erased proof in its compiler telescope. Its native
        // closure requires a separate proof-slot bridge; never guess it from
        // the two-argument C ABI.
        _ => return None,
    };
    Some(Review {
        name,
        symbol,
        module,
        kind,
        ownership,
        signature: PrimitiveSignature {
            parameters,
            result,
            exact_borrowed: None,
        },
    })
}

fn string(row: &GeneratedExternRow) -> Option<Review> {
    let (name, symbol, module, kind, ownership, parameters, result): (
        _,
        _,
        _,
        _,
        _,
        &'static [IrType],
        &'static IrType,
    ) = match row.id {
        "extern:String.append" => (
            "String.append",
            "lean_string_append",
            "Init.Data.String.Defs",
            "defn",
            "abi((s1: owned_arg, s2: borrowed_arg) -> owned_res)",
            &[IrType::Object, IrType::Object],
            &IrType::Object,
        ),
        "extern:String.push" => (
            "String.push",
            "lean_string_push",
            "Init.Data.String.Bootstrap",
            "defn",
            "abi((s: owned_arg, c: value) -> owned_res)",
            &[IrType::Object, IrType::UInt32],
            &IrType::Object,
        ),
        "extern:String.length" => (
            "String.length",
            "lean_string_length",
            "Init.Data.String.Length",
            "defn",
            "abi((s: borrowed_arg) -> owned_res)",
            &[IrType::Object],
            &IrType::Tagged,
        ),
        "extern:String.utf8ByteSize" => (
            "String.utf8ByteSize",
            "lean_string_utf8_byte_size",
            "Init.Prelude",
            "defn",
            "abi((s: borrowed_arg) -> owned_res)",
            &[IrType::Object],
            &IrType::Tagged,
        ),
        "extern:String.decEq" => (
            "String.decEq",
            "lean_string_dec_eq",
            "Init.Prelude",
            "defn",
            "abi((s1: borrowed_arg, s2: borrowed_arg) -> value)",
            &[IrType::Object, IrType::Object],
            &IrType::UInt8,
        ),
        "extern:String.Internal.isEmpty" => (
            "String.Internal.isEmpty",
            "lean_string_isempty",
            "Init.Data.String.Bootstrap",
            "opaque",
            "rule(borrowed-args,owned-result)",
            &[IrType::Object],
            &IrType::UInt8,
        ),
        "extern:String.Internal.isPrefixOf" => (
            "String.Internal.isPrefixOf",
            "lean_string_isprefixof",
            "Init.Data.String.Bootstrap",
            "opaque",
            "rule(borrowed-args,owned-result)",
            &[IrType::Object, IrType::Object],
            &IrType::UInt8,
        ),
        "extern:String.Internal.foldl" => (
            "String.Internal.foldl",
            "lean_string_foldl",
            "Init.Data.String.Bootstrap",
            "opaque",
            "rule(borrowed-args,owned-result)",
            &[IrType::Object, IrType::Object, IrType::Object],
            &IrType::Object,
        ),
        "extern:String.Internal.any" => (
            "String.Internal.any",
            "lean_string_any",
            "Init.Data.String.Bootstrap",
            "opaque",
            "rule(borrowed-args,owned-result)",
            &[IrType::Object, IrType::Object],
            &IrType::UInt8,
        ),
        "extern:String.Internal.nextWhile" => (
            "String.Internal.nextWhile",
            "lean_string_nextwhile",
            "Init.Data.String.Bootstrap",
            "opaque",
            "rule(borrowed-args,owned-result)",
            &[IrType::Object, IrType::Object, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:Substring.Raw.Internal.all" => (
            "Substring.Raw.Internal.all",
            "lean_substring_all",
            "Init.Data.String.Bootstrap",
            "opaque",
            "rule(borrowed-args,owned-result)",
            &[IrType::Object, IrType::Object],
            &IrType::UInt8,
        ),
        "extern:Substring.Raw.Internal.takeWhile" => (
            "Substring.Raw.Internal.takeWhile",
            "lean_substring_takewhile",
            "Init.Data.String.Bootstrap",
            "opaque",
            "rule(borrowed-args,owned-result)",
            &[IrType::Object, IrType::Object],
            &IrType::Object,
        ),
        // String.Pos.Raw and the dependent String.Pos wrappers erase to
        // their Nat byte offsets. Keep those TObject carriers distinct from
        // the UInt32 Char and UInt8 Bool results of get and atEnd.
        "extern:String.Internal.get" => (
            "String.Internal.get",
            "lean_string_utf8_get",
            "Init.Data.String.Bootstrap",
            "opaque",
            "abi((s: borrowed_arg, i: borrowed_arg) -> value)",
            &[IrType::Object, IrType::TObject],
            &IrType::UInt32,
        ),
        "extern:String.Pos.Raw.get" => (
            "String.Pos.Raw.get",
            "lean_string_utf8_get",
            "Init.Data.String.Basic",
            "defn",
            "abi((s: borrowed_arg, i: borrowed_arg) -> value)",
            &[IrType::Object, IrType::TObject],
            &IrType::UInt32,
        ),
        "extern:String.get" => (
            "String.get",
            "lean_string_utf8_get",
            "Init.Data.String.Basic",
            "defn",
            "abi((s: borrowed_arg, i: borrowed_arg) -> value)",
            &[IrType::Object, IrType::TObject],
            &IrType::UInt32,
        ),
        "extern:String.Internal.next" => (
            "String.Internal.next",
            "lean_string_utf8_next",
            "Init.Data.String.Bootstrap",
            "opaque",
            "abi((s: borrowed_arg, i: borrowed_arg) -> owned_res)",
            &[IrType::Object, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:String.Pos.Raw.next" => (
            "String.Pos.Raw.next",
            "lean_string_utf8_next",
            "Init.Data.String.Basic",
            "defn",
            "abi((s: borrowed_arg, i: borrowed_arg) -> owned_res)",
            &[IrType::Object, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:String.next" => (
            "String.next",
            "lean_string_utf8_next",
            "Init.Data.String.Basic",
            "defn",
            "abi((s: borrowed_arg, i: borrowed_arg) -> owned_res)",
            &[IrType::Object, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:String.Pos.Raw.prev" => (
            "String.Pos.Raw.prev",
            "lean_string_utf8_prev",
            "Init.Data.String.Basic",
            "defn",
            "abi((s: borrowed_arg, i: borrowed_arg) -> owned_res)",
            &[IrType::Object, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:String.prev" => (
            "String.prev",
            "lean_string_utf8_prev",
            "Init.Data.String.Basic",
            "defn",
            "abi((s: borrowed_arg, i: borrowed_arg) -> owned_res)",
            &[IrType::Object, IrType::TObject],
            &IrType::TObject,
        ),
        "extern:String.Internal.extract" => (
            "String.Internal.extract",
            "lean_string_utf8_extract",
            "Init.Data.String.Bootstrap",
            "opaque",
            "abi((s: borrowed_arg, b: borrowed_arg, e: borrowed_arg) -> owned_res)",
            &[IrType::Object, IrType::TObject, IrType::TObject],
            &IrType::Object,
        ),
        "extern:String.Pos.Raw.extract" => (
            "String.Pos.Raw.extract",
            "lean_string_utf8_extract",
            "Init.Data.String.Basic",
            "defn",
            "abi((s: borrowed_arg, b: borrowed_arg, e: borrowed_arg) -> owned_res)",
            &[IrType::Object, IrType::TObject, IrType::TObject],
            &IrType::Object,
        ),
        "extern:String.extract" => (
            "String.extract",
            "lean_string_utf8_extract_fast",
            "Init.Data.String.Basic",
            "defn",
            "rule(borrowed-args,owned-result)",
            &[IrType::Object, IrType::TObject, IrType::TObject],
            &IrType::Object,
        ),
        "extern:String.Internal.atEnd" => (
            "String.Internal.atEnd",
            "lean_string_utf8_at_end",
            "Init.Data.String.Bootstrap",
            "opaque",
            "abi((s: borrowed_arg, i: borrowed_arg) -> value)",
            &[IrType::Object, IrType::TObject],
            &IrType::UInt8,
        ),
        "extern:String.Pos.Raw.atEnd" => (
            "String.Pos.Raw.atEnd",
            "lean_string_utf8_at_end",
            "Init.Data.String.Basic",
            "defn",
            "abi((s: borrowed_arg, i: borrowed_arg) -> value)",
            &[IrType::Object, IrType::TObject],
            &IrType::UInt8,
        ),
        "extern:String.atEnd" => (
            "String.atEnd",
            "lean_string_utf8_at_end",
            "Init.Data.String.Basic",
            "defn",
            "abi((s: borrowed_arg, i: borrowed_arg) -> value)",
            &[IrType::Object, IrType::TObject],
            &IrType::UInt8,
        ),
        "extern:String.hash" => (
            "String.hash",
            "lean_string_hash",
            "Init.Prelude",
            "opaque",
            "abi((borrowed_arg) -> value)",
            &[IrType::Object],
            &IrType::UInt64,
        ),
        _ => return None,
    };
    Some(Review {
        name,
        symbol,
        module,
        kind,
        ownership,
        signature: PrimitiveSignature {
            parameters,
            result,
            // Bootstrap's ignoreBorrowAnnotation declarations consume their
            // objects, including higher-order callbacks. Golem's generated
            // rows instead retain borrowed handles while its managed callback
            // continuation runs. Keep that runtime contract while validating
            // the pin's distinct raw IR telescope and scalar result types.
            exact_borrowed: match row.id {
                "extern:String.Internal.isEmpty" => Some(&[false]),
                "extern:String.Internal.isPrefixOf"
                | "extern:String.Internal.any"
                | "extern:Substring.Raw.Internal.all"
                | "extern:Substring.Raw.Internal.takeWhile" => Some(&[false, false]),
                "extern:String.Internal.foldl" | "extern:String.Internal.nextWhile" => {
                    Some(&[false, false, false])
                }
                _ => None,
            },
        },
    })
}

/// Machine integers already have native scalar operations. Their higher-order
/// entry points retain the exact compiler boxing convention rather than
/// interpreting the Reference's generated `_boxed` bodies. The source anchors
/// are Init.Prelude and Init.Data.UInt.{BasicAux,Basic,Log2}; in particular,
/// `tagged_return` distinguishes the small-word conversions to Nat.
fn word(row: &GeneratedExternRow) -> Option<Review> {
    let (family, operation) = row.id.strip_prefix("extern:")?.split_once('.')?;
    #[rustfmt::skip]
    macro_rules! family {
        ($family:literal, $c:literal, $ty:ident, $add_sub:literal, $order:literal,
         $from_nat:literal, $to_nat:literal, $nat_result:ident, $nat_ownership:literal) => {{
            macro_rules! review {
                (
                    $operation:literal,
                    $symbol:literal,
                    $module:expr,
                    $parameters:expr,
                    $result:expr,
                    $ownership:expr
                ) => {
                    Some(Review {
                        name: concat!($family, ".", $operation),
                        symbol: concat!($c, "_", $symbol),
                        module: $module,
                        kind: "defn",
                        ownership: $ownership,
                        signature: PrimitiveSignature {
                            parameters: $parameters,
                            result: $result,
                            exact_borrowed: None,
                        },
                    })
                };
            }
            match operation {
                "add" => review!(
                    "add",
                    "add",
                    $add_sub,
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a1: value, a2: value) -> value)"
                ),
                "sub" => review!(
                    "sub",
                    "sub",
                    $add_sub,
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a1: value, a2: value) -> value)"
                ),
                "mul" => review!(
                    "mul",
                    "mul",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a1: value, a2: value) -> value)"
                ),
                "div" => review!(
                    "div",
                    "div",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a1: value, a2: value) -> value)"
                ),
                "mod" => review!(
                    "mod",
                    "mod",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a1: value, a2: value) -> value)"
                ),
                "land" => review!(
                    "land",
                    "land",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a: value, b: value) -> value)"
                ),
                "lor" => review!(
                    "lor",
                    "lor",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a: value, b: value) -> value)"
                ),
                "xor" => review!(
                    "xor",
                    "xor",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a: value, b: value) -> value)"
                ),
                "shiftLeft" => review!(
                    "shiftLeft",
                    "shift_left",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a: value, b: value) -> value)"
                ),
                "shiftRight" => review!(
                    "shiftRight",
                    "shift_right",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty, IrType::$ty],
                    &IrType::$ty,
                    "abi((a: value, b: value) -> value)"
                ),
                "complement" => review!(
                    "complement",
                    "complement",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty],
                    &IrType::$ty,
                    "abi((a: value) -> value)"
                ),
                "neg" => review!(
                    "neg",
                    "neg",
                    "Init.Data.UInt.Basic",
                    &[IrType::$ty],
                    &IrType::$ty,
                    "abi((a: value) -> value)"
                ),
                "log2" => review!(
                    "log2",
                    "log2",
                    "Init.Data.UInt.Log2",
                    &[IrType::$ty],
                    &IrType::$ty,
                    "abi((a: value) -> value)"
                ),
                "decEq" => review!(
                    "decEq",
                    "dec_eq",
                    "Init.Prelude",
                    &[IrType::$ty, IrType::$ty],
                    &IrType::UInt8,
                    "abi((a1: value, a2: value) -> value)"
                ),
                "decLe" => review!(
                    "decLe",
                    "dec_le",
                    $order,
                    &[IrType::$ty, IrType::$ty],
                    &IrType::UInt8,
                    "abi((a1: value, a2: value) -> value)"
                ),
                "decLt" => review!(
                    "decLt",
                    "dec_lt",
                    $order,
                    &[IrType::$ty, IrType::$ty],
                    &IrType::UInt8,
                    "abi((a1: value, a2: value) -> value)"
                ),
                "ofNat" => review!(
                    "ofNat",
                    "of_nat",
                    $from_nat,
                    &[IrType::TObject],
                    &IrType::$ty,
                    "abi((a: borrowed_arg) -> value)"
                ),
                "toNat" => review!(
                    "toNat",
                    "to_nat",
                    $to_nat,
                    &[IrType::$ty],
                    &IrType::$nat_result,
                    $nat_ownership
                ),
                _ => None,
            }
        }};
    }
    match family {
        "UInt8" => family!(
            "UInt8",
            "lean_uint8",
            UInt8,
            "Init.Data.UInt.Basic",
            "Init.Prelude",
            "Init.Prelude",
            "Init.Data.UInt.BasicAux",
            Tagged,
            "abi((a: value) -> owned_res)"
        ),
        "UInt16" => family!(
            "UInt16",
            "lean_uint16",
            UInt16,
            "Init.Data.UInt.Basic",
            "Init.Data.UInt.Basic",
            "Init.Data.UInt.BasicAux",
            "Init.Data.UInt.BasicAux",
            Tagged,
            "abi((a: value) -> owned_res)"
        ),
        "UInt32" => family!(
            "UInt32",
            "lean_uint32",
            UInt32,
            "Init.Data.UInt.BasicAux",
            "Init.Prelude",
            "Init.Data.UInt.BasicAux",
            "Init.Prelude",
            TObject,
            "abi((a: value) -> owned_res)"
        ),
        "UInt64" => family!(
            "UInt64",
            "lean_uint64",
            UInt64,
            "Init.Data.UInt.Basic",
            "Init.Data.UInt.Basic",
            "Init.Data.UInt.BasicAux",
            "Init.Data.UInt.BasicAux",
            TObject,
            "abi((n: value) -> owned_res)"
        ),
        "USize" => family!(
            "USize",
            "lean_usize",
            USize,
            "Init.Data.UInt.BasicAux",
            "Init.Data.UInt.BasicAux",
            "Init.Data.UInt.BasicAux",
            "Init.Data.UInt.BasicAux",
            TObject,
            "abi((n: value) -> owned_res)"
        ),
        _ => None,
    }
}
