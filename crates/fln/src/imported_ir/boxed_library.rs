//! Recognize the pin's ExplicitBoxing.mkBoxedVersion followed by ExplicitRC.
//! An unclassified adapter may only unbox its own parameters, call the
//! independently authorized owner once, and return that result (possibly boxed).

use super::native_signature::boxed_type;
use super::{IrBody, IrExecutionLimits, IrStmt, IrTerminal, IrType, Name, check_type};
use fln_olean::ir::{IrArg, IrExpr, IrParam};

fn scalar(ty: &IrType) -> bool {
    matches!(
        ty,
        IrType::UInt8
            | IrType::UInt16
            | IrType::UInt32
            | IrType::UInt64
            | IrType::USize
            | IrType::Float
            | IrType::Float32
    )
}

// ExplicitRC releases the owned boxed argument after its last use if its
// representation may be a heap object. The definite-reference fast path
// omits the scalar check; neither version is a persistent release.
fn release(statements: &mut std::slice::Iter<'_, IrStmt>, parameter: &IrParam) -> bool {
    match parameter.ty {
        IrType::Object | IrType::TObject => matches!(
            statements.next(),
            Some(IrStmt::Dec { x, n: 1, checked, persistent: false })
                if *x == parameter.x && *checked == (parameter.ty == IrType::TObject)
        ),
        _ => true,
    }
}

pub(super) fn matches(
    parameters: &[IrParam],
    result: &IrType,
    body: &IrBody,
    owner: &Name,
    original: &[IrParam],
    original_result: &IrType,
    limits: IrExecutionLimits,
) -> bool {
    if original.is_empty()
        || parameters.len() != original.len()
        || parameters.len() > limits.fir.max_operands
        || body.stmts.len().saturating_add(parameters.len()) as u64 > limits.ir.max_work
        || check_type(owner, original_result).is_err()
        || result != boxed_type(original_result)
    {
        return false;
    }
    // Check each formal against the actual call operand while scanning its
    // unboxing instructions. No second argument vector is needed.
    let Some((call_index, value, args)) =
        body.stmts
            .iter()
            .enumerate()
            .find_map(|(index, stmt)| match stmt {
                IrStmt::VDecl {
                    x,
                    ty,
                    expr: IrExpr::Fap { function, args },
                } if function == owner && ty == original_result => Some((index, *x, args)),
                _ => None,
            })
    else {
        return false;
    };
    if args.len() != parameters.len() {
        return false;
    }
    let mut statements = body.stmts[..call_index].iter();
    for ((parameter, source), argument) in parameters.iter().zip(original).zip(args) {
        if parameter.borrow
            || check_type(owner, &source.ty).is_err()
            || &parameter.ty != boxed_type(&source.ty)
        {
            return false;
        }
        let value = if scalar(&source.ty) {
            let Some(IrStmt::VDecl {
                x,
                ty,
                expr: IrExpr::Unbox { x: operand },
            }) = statements.next()
            else {
                return false;
            };
            if ty != &source.ty || *operand != parameter.x || !release(&mut statements, parameter) {
                return false;
            }
            *x
        } else {
            parameter.x
        };
        if *argument != IrArg::Var(value) {
            return false;
        }
    }
    if statements.next().is_some() {
        return false;
    }
    let mut statements = body.stmts[call_index + 1..].iter();
    // ExplicitRC inserts borrowed-argument releases right after the call in
    // reverse parameter order. Owned object arguments were consumed by it.
    for (parameter, source) in parameters.iter().zip(original).rev() {
        if source.borrow && !scalar(&source.ty) && !release(&mut statements, parameter) {
            return false;
        }
    }
    let returned = if scalar(original_result) {
        let Some(IrStmt::VDecl {
            x: boxed,
            ty,
            expr: IrExpr::Box {
                ty: from,
                x: operand,
            },
        }) = statements.next()
        else {
            return false;
        };
        if ty != result || from != original_result || *operand != value {
            return false;
        }
        *boxed
    } else {
        value
    };
    statements.next().is_none() && body.terminal.as_ref() == &IrTerminal::Ret(IrArg::Var(returned))
}
