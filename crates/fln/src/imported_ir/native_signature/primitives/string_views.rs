//! First-class String.Slice and Substring.Raw operations from the pinned IR.
//! Slice's native ABI borrows its views. Bootstrap's Raw extern declarations
//! instead consume every source operand under ignoreBorrowAnnotation, while
//! the generated VM census retains borrowed handles. Record both contracts:
//! boxed wrappers must preserve captures and return the compiler's exact
//! Object, UInt32, UInt64 and Boolean carriers.

use super::{GeneratedExternRow, IrType, PrimitiveSignature, Review};

pub(super) fn review(row: &GeneratedExternRow) -> Option<Review> {
    match row.id {
        "extern:String.Slice.hash" => Some(Review {
            name: "String.Slice.hash",
            symbol: "lean_slice_hash",
            module: "Init.Data.String.Slice",
            kind: "defn",
            ownership: "abi((borrowed_arg) -> value)",
            signature: PrimitiveSignature {
                parameters: &[IrType::Object],
                result: &IrType::UInt64,
                exact_borrowed: None,
            },
        }),
        "extern:String.Slice.instDecidableLt" => Some(Review {
            name: "String.Slice.instDecidableLt",
            symbol: "lean_slice_dec_lt",
            module: "Init.Data.String.Slice",
            kind: "defn",
            ownership: "abi((s1: borrowed_arg, s2: borrowed_arg) -> value)",
            signature: PrimitiveSignature {
                parameters: &[IrType::Object, IrType::Object],
                result: &IrType::UInt8,
                exact_borrowed: None,
            },
        }),
        _ => substring(row),
    }
}

fn substring(row: &GeneratedExternRow) -> Option<Review> {
    let (name, symbol, parameters, result): (_, _, &'static [IrType], &'static IrType) =
        match row.id {
            "extern:Substring.Raw.Internal.toString" => (
                "Substring.Raw.Internal.toString",
                "lean_substring_tostring",
                &[IrType::Object],
                &IrType::Object,
            ),
            "extern:Substring.Raw.Internal.drop" => (
                "Substring.Raw.Internal.drop",
                "lean_substring_drop",
                &[IrType::Object, IrType::TObject],
                &IrType::Object,
            ),
            "extern:Substring.Raw.Internal.front" => (
                "Substring.Raw.Internal.front",
                "lean_substring_front",
                &[IrType::Object],
                &IrType::UInt32,
            ),
            "extern:Substring.Raw.Internal.extract" => (
                "Substring.Raw.Internal.extract",
                "lean_substring_extract",
                &[IrType::Object, IrType::TObject, IrType::TObject],
                &IrType::Object,
            ),
            "extern:Substring.Raw.Internal.beq" => (
                "Substring.Raw.Internal.beq",
                "lean_substring_beq",
                &[IrType::Object, IrType::Object],
                &IrType::UInt8,
            ),
            "extern:Substring.Raw.Internal.isEmpty" => (
                "Substring.Raw.Internal.isEmpty",
                "lean_substring_isempty",
                &[IrType::Object],
                &IrType::UInt8,
            ),
            "extern:Substring.Raw.Internal.get" => (
                "Substring.Raw.Internal.get",
                "lean_substring_get",
                &[IrType::Object, IrType::TObject],
                &IrType::UInt32,
            ),
            "extern:Substring.Raw.Internal.prev" => (
                "Substring.Raw.Internal.prev",
                "lean_substring_prev",
                &[IrType::Object, IrType::TObject],
                &IrType::TObject,
            ),
            _ => return None,
        };
    let borrowed: &'static [bool] = match parameters.len() {
        1 => &[false],
        2 => &[false, false],
        3 => &[false, false, false],
        _ => unreachable!("reviewed Raw externs have one to three operands"),
    };
    Some(Review {
        name,
        symbol,
        module: "Init.Data.String.Bootstrap",
        kind: "opaque",
        ownership: "rule(borrowed-args,owned-result)",
        signature: PrimitiveSignature {
            parameters,
            result,
            exact_borrowed: Some(borrowed),
        },
    })
}
