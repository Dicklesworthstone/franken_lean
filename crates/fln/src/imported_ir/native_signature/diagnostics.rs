//! The pin's recoverable panic and strict diagnostic continuation.
//!
//! Both declarations are logically pure, but their native implementations
//! print before returning the default or applying the continuation. The
//! imported executor grants that behavior only through captured output.
//! Their erased type remains in Reference IR and in boxed closures until
//! saturation; the native ABI receives exactly the two runtime operands.

use super::{GeneratedExternRow, IrExecutionError, IrParam, IrType, Name, extern_row};

#[derive(Clone, Copy)]
pub(super) struct DiagnosticSignature {
    pub(super) parameters: &'static [IrType],
    pub(super) borrowed: &'static [bool],
}

pub(super) fn signature(
    row: &GeneratedExternRow,
) -> Result<Option<DiagnosticSignature>, IrExecutionError> {
    let (name, symbol, module, ownership, parameters, borrowed): (
        _,
        _,
        _,
        _,
        &'static [IrType],
        &'static [bool],
    ) = match row.id {
        "extern:panicCore" => (
            "panicCore",
            "lean_panic_fn_borrowed",
            "Init.Prelude",
            "abi((default_val: borrowed_arg, msg: raw_object) -> raw_object)",
            &[IrType::TObject, IrType::Object],
            &[true, false],
        ),
        "extern:dbgTrace" => (
            "dbgTrace",
            "lean_dbg_trace",
            "Init.Util",
            "abi((s: owned_arg, fn: owned_arg) -> raw_object)",
            &[IrType::Object, IrType::TObject],
            &[false, false],
        ),
        _ => return Ok(None),
    };
    if row.name != name
        || row.symbol != symbol
        || row.module != module
        || row.kind != "defn"
        || row.levels != 1
        || row.arity != 3
        || row.effect != "pure"
        || row.safety != "safe"
        || row.ownership != ownership
        || row.entry_class != "standard"
        || row.entry_scope != "all"
        || row.partition != "toolchain-api"
        || row.mode != "all"
        || row.profile != "faithful,sound"
    {
        return Err(contract(
            row,
            "diagnostic differs from its reviewed native IR signature",
        ));
    }
    Ok(Some(DiagnosticSignature {
        parameters,
        borrowed,
    }))
}

/// The panic primitive is the only diagnostic whose generated argument
/// contract contains a raw C pointer. Its exact reviewed runtime consumes
/// that String and retains the borrowed default. Never reinterpret arbitrary
/// raw-pointer contracts as owned objects.
pub(super) fn argument_ownership(
    row: &GeneratedExternRow,
    arity: usize,
) -> Result<Option<Vec<extern_row::ArgumentOwnership>>, IrExecutionError> {
    let Some(signature) = signature(row)? else {
        return Ok(None);
    };
    if arity != signature.parameters.len() {
        return Err(contract(
            row,
            "diagnostic native ABI requires two runtime operands",
        ));
    }
    Ok(Some(
        signature
            .borrowed
            .iter()
            .map(|borrowed| {
                if *borrowed {
                    extern_row::ArgumentOwnership::Borrowed
                } else {
                    extern_row::ArgumentOwnership::Owned
                }
            })
            .collect(),
    ))
}

pub(super) fn validate_extern_signature(
    row: &GeneratedExternRow,
    params: &[IrParam],
    result: &IrType,
) -> Result<(), IrExecutionError> {
    let Some(signature) = signature(row)? else {
        return Ok(());
    };
    let prefix = usize::from(params.len() == 3);
    if params.len() != signature.parameters.len() + prefix
        || result != &IrType::TObject
        || params.iter().enumerate().any(|(index, parameter)| {
            if index < prefix {
                parameter.ty != IrType::Erased || parameter.borrow
            } else {
                parameter.ty != signature.parameters[index - prefix]
                    || parameter.borrow != signature.borrowed[index - prefix]
            }
        })
    {
        return Err(contract(
            row,
            "diagnostic extern differs from its reviewed IR telescope",
        ));
    }
    Ok(())
}

fn contract(row: &GeneratedExternRow, detail: &str) -> IrExecutionError {
    IrExecutionError::NativeContract {
        declaration: Name::from_components(row.name.split('.')),
        detail: detail.to_owned(),
    }
}
