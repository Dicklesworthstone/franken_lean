//! Export field access and calls through records and dictionaries. After erasure the
//! supported fragment includes projections, linear applications and closed
//! constructor conversions. Prove operand use order before emitting owned IR.
use super::*;
use crate::runtime::Preparation;
use fln_comp::ingress::IngressError;
use fln_core::expr::{Expr, ExprNode};
use fln_env::constants::{ConstantInfo, DefinitionVal};

struct Slot {
    ty: IrType,
    projection: Option<(Name, usize)>,
    callable: bool,
}

fn ingress(error: IngressError) -> CompileError {
    if error.is_resource_exhaustion() {
        CompileError::Limit
    } else {
        unsupported("source field representation")
    }
}

fn spine<'a>(mut term: &'a Expr, meter: &mut Budget) -> Result<(&'a Expr, Vec<&'a Expr>)> {
    let mut args = Vec::new();
    loop {
        term = source_without_metadata(term, meter)?;
        let ExprNode::App { f, a } = term.node() else {
            args.reverse();
            return Ok((term, args));
        };
        meter.charge(1)?;
        args.try_reserve(1).map_err(|_| CompileError::Allocation)?;
        args.push(source_without_metadata(a, meter)?);
        term = f;
    }
}

// Parameters to constructors and projections may include value indices.
// Refuse to drop a strict computation along with an index.
fn inert(args: &[&Expr], env: &crate::Environment, meter: &mut Budget) -> Result<bool> {
    for arg in args {
        meter.charge(1)?;
        match arg.node() {
            ExprNode::BVar { .. } | ExprNode::Lam { .. } | ExprNode::Sort { .. } => {}
            _ => {
                let (head, _) = spine(arg, meter)?;
                if !matches!(head.node(), ExprNode::Const { name, .. }
                    if matches!(env.find(name), Some(ConstantInfo::Induct(_))))
                {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

// A variable bound by a proposition has no runtime representation. Only a
// parameter ranging over a non-Prop sort justifies a generic object slot.
fn abstract_value(ty: &Expr, scope: &[&Expr], under: usize) -> bool {
    let Some(i) = local(ty, scope.len() + under) else {
        return false;
    };
    matches!(scope.get(i).map(|domain| domain.node()),
        Some(ExprNode::Sort { level }) if *level != fln_core::level::Level::zero())
}

fn slot(
    ty: &Expr,
    scope: &[&Expr],
    env: &crate::Environment,
    preparation: &mut Preparation<'_>,
    meter: &mut Budget,
) -> Result<Option<Slot>> {
    if abstract_value(ty, scope, 0) {
        return Ok(Some(Slot {
            ty: IrType::TObject,
            projection: None,
            callable: false,
        }));
    }
    let (field, work) = preparation.source_field(ty).map_err(ingress)?;
    meter.charge(work)?;
    let Some(field) = field else {
        return Ok(None);
    };
    let (ty, callable) = match field.ty.node() {
        ExprNode::BVar { .. } if abstract_value(&field.ty, scope, 0) => (IrType::TObject, false),
        ExprNode::ForallE {
            binder_type, body, ..
        } if abstract_value(binder_type, scope, 0) && abstract_value(body, scope, 1) => {
            (IrType::TObject, true)
        }
        ExprNode::Const { name, levels } if levels.is_empty() => {
            let Some(ConstantInfo::Induct(family)) = env.find(name) else {
                return Ok(None);
            };
            let layout = CompilerData::from_inductive_metadata(
                family,
                |name| env.find(name),
                |work| meter.charge(work),
            )?;
            if !layout.is_some_and(|data| data.carrier() == &IrType::UInt8) {
                return Ok(None);
            }
            (IrType::UInt8, false)
        }
        _ => return Ok(None),
    };
    Ok(Some(Slot {
        ty,
        projection: Some((field.family, field.parameters)),
        callable,
    }))
}

fn local(term: &Expr, count: usize) -> Option<usize> {
    let ExprNode::BVar { idx } = term.node() else {
        return None;
    };
    count.checked_sub(*idx as usize + 1)
}

/// Recognize only the linear application `fun r x => r.field x` and its
/// eta contractions. Neither receiver nor argument may contain other work.
fn forwarded_field<'a>(mut term: &'a Expr, meter: &mut Budget) -> Result<Option<&'a Expr>> {
    let mut count = 0;
    while let ExprNode::Lam { body, .. } = source_without_metadata(term, meter)?.node() {
        if count == 2 {
            return Ok(None);
        }
        count += 1;
        term = body;
    }
    for idx in 0..count {
        let ExprNode::App { f, a } = source_without_metadata(term, meter)?.node() else {
            return Ok(None);
        };
        if !matches!(source_without_metadata(a, meter)?.node(), ExprNode::BVar { idx: i } if *i == idx)
        {
            return Ok(None);
        }
        term = f;
    }
    Ok(Some(source_without_metadata(term, meter)?))
}

/// The closure application takes ownership of a boxed argument. For a
/// computed family revalidate the imported generation evidence in the
/// runtime overlay and compare both carriers. No payload is inspected.
fn forwarded_argument(
    argument: &Expr,
    name: &Name,
    env: &crate::Environment,
    preparation: &mut Preparation<'_>,
    meter: &mut Budget,
) -> Result<Option<IrType>> {
    if name == &Name::from_components(["Nat"]) {
        return Ok(Some(IrType::TObject));
    }
    if name == &Name::from_components(["String"]) {
        return Ok(Some(IrType::Object));
    }
    let before = preparation.compiler_work();
    let model = preparation
        .track_source_abi_computed_fields(argument)
        .map_err(ingress)?;
    meter.charge(preparation.compiler_work() - before)?;
    let Some(model) = model else { return Ok(None) };
    if model.family != *name {
        return Ok(None);
    }
    let (Some(ConstantInfo::Induct(logical)), Some(ConstantInfo::Induct(physical))) =
        (env.find(name), env.find(&model.implementation))
    else {
        return Ok(None);
    };
    let Some([logical, physical]) = CompilerData::from_computed_family(
        logical,
        physical,
        |n| env.find(n),
        |n| meter.charge(n),
    )?
    else {
        return Ok(None);
    };
    Ok((logical.unboxed_field().is_none()
        && physical.unboxed_field().is_none()
        && matches!(logical.carrier(), IrType::Object | IrType::TObject)
        && logical.carrier() == physical.carrier())
    .then(|| logical.carrier().clone()))
}

/// A projection index is an object offset only when every field occupies
/// one pointer. Check both the logical and runtime environments, even when
/// the producer was imported and its compilation journal is no longer local.
fn record_slots(
    name: &Name,
    env: &crate::Environment,
    meter: &mut Budget,
) -> Result<Option<Vec<IrType>>> {
    let Some(ConstantInfo::Induct(family)) = env.find(name) else {
        return Ok(None);
    };
    if family.num_params != 0 || family.is_rec || family.ctors.len() != 1 {
        return Ok(None);
    }
    let Some(data) =
        CompilerData::from_inductive_metadata(family, |n| env.find(n), |n| meter.charge(n))?
    else {
        return Ok(None);
    };
    let Some((_, fields)) = data.constructors().next() else {
        return Ok(None);
    };
    meter.charge(fields.len())?;
    Ok((data.unboxed_field().is_none()
        && data.carrier() == &IrType::Object
        && fields
            .iter()
            .all(|ty| matches!(ty, IrType::Object | IrType::TObject)))
    .then(|| fields.to_vec()))
}

pub(super) fn record_call(
    definition: &DefinitionVal,
    arity: usize,
    logical: &crate::Environment,
    runtime: &crate::runtime_imports::RuntimeEnvironment,
    limits: crate::EngineExecutionLimits,
    meter: &mut Budget,
) -> Result<Option<IrModule>> {
    if !definition.base.level_params.is_empty() {
        return Ok(None);
    }
    meter.charge(12)?;
    let Some(head) = forwarded_field(&definition.value, meter)? else {
        return Ok(None);
    };
    let ExprNode::Const { name, levels } = head.node() else {
        return Ok(None);
    };
    let env = &runtime.environment;
    let Some(ConstantInfo::Defn(projection)) = env.find(name) else {
        return Ok(None);
    };
    if !levels.is_empty()
        || runtime.runtime_initializers.contains(name)
        || fln_elab::records::generated_projection_parameters(env, projection, || meter.charge(1))?
            != Some(0)
    {
        return Ok(None);
    }
    // Inspect the original domains. Normalization erases explicit borrowing
    // metadata and this lowering consumes both operands.
    let ExprNode::ForallE {
        binder_type: receiver,
        body,
        ..
    } = definition.base.type_.node()
    else {
        return Ok(None);
    };
    let ExprNode::ForallE {
        binder_type: argument,
        body: result,
        ..
    } = body.node()
    else {
        return Ok(None);
    };
    let ExprNode::Const { name: key, levels } = argument.node() else {
        return Ok(None);
    };
    if !levels.is_empty() {
        return Ok(None);
    }
    let mut budget = limits.ingress;
    budget.max_nodes = budget
        .max_nodes
        .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
    let mut preparation = Preparation::new(env, budget)
        .with_kernel_budget(limits.kernel)
        .with_runtime_initializers(&runtime.runtime_initializers);
    let field = preparation.source_projection(head, 1).map_err(ingress)?;
    meter.charge(preparation.compiler_work())?;
    let Some((family, index)) = field else {
        return Ok(None);
    };
    if !matches!(receiver.node(), ExprNode::Const { name, levels } if levels.is_empty() && *name == family)
    {
        return Ok(None);
    }
    let Some(slots) = record_slots(&family, logical, meter)? else {
        return Ok(None);
    };
    if slots.get(usize::try_from(index).map_err(|_| CompileError::Limit)?) != Some(&IrType::Object)
        || record_slots(&family, env, meter)?.as_ref() != Some(&slots)
    {
        return Ok(None);
    }
    let Some(input) = forwarded_argument(argument, key, env, &mut preparation, meter)? else {
        return Ok(None);
    };
    let Some(output) = computed::callback_result(key, &input, result, env, |n| meter.charge(n))?
    else {
        return Ok(None);
    };
    // The raw projection and the caller must agree before expanding any
    // alias. A partially applied field can have different ownership.
    let ExprNode::ForallE {
        binder_type, body, ..
    } = projection.base.type_.node()
    else {
        return Ok(None);
    };
    if binder_type != receiver
        || !matches!(body.node(), ExprNode::ForallE { binder_type, body, .. }
        if binder_type == argument && body == result)
    {
        return Ok(None);
    }
    let mut params = vec![
        IrParam {
            x: 1,
            ty: IrType::Object,
            borrow: false,
        },
        IrParam {
            x: 2,
            ty: input,
            borrow: false,
        },
    ];
    let output = match output {
        computed::CallbackResult::Value(ty) if arity == 2 => ty,
        computed::CallbackResult::ReaderState if arity == 4 => {
            let (borrows, work) = preparation
                .source_parameter_borrowing(&definition.base.type_)
                .map_err(ingress)?;
            meter.charge(work)?;
            if borrows != [false, false, true, false] {
                return Ok(None);
            }
            params.push(IrParam {
                x: 3,
                ty: IrType::Object,
                borrow: true,
            });
            params.push(IrParam {
                x: 4,
                ty: IrType::Object,
                borrow: false,
            });
            IrType::Object
        }
        _ => return Ok(None),
    };
    meter.charge(20 + arity)?;
    let closure = arity as u64 + 1;
    let value = closure + 1;
    let mut calls = vec![
        IrStmt::VDecl {
            x: closure,
            ty: IrType::Object,
            expr: IrExpr::Proj { i: index, x: 1 },
        },
        retain(closure),
        IrStmt::Dec {
            x: 1,
            n: 1,
            checked: true,
            persistent: false,
        },
    ];
    // Boxed application consumes its arguments. Retain the caller's
    // borrowed context once before transferring the new reference.
    calls.extend(params.iter().filter(|p| p.borrow).map(|p| retain(p.x)));
    calls.push(IrStmt::VDecl {
        x: value,
        ty: if output == IrType::UInt8 {
            IrType::TObject
        } else {
            output.clone()
        },
        expr: IrExpr::Ap {
            x: closure,
            args: params[1..].iter().map(|p| IrArg::Var(p.x)).collect(),
        },
    });
    let returned = if output == IrType::UInt8 {
        calls.push(IrStmt::VDecl {
            x: value + 1,
            ty: output.clone(),
            expr: IrExpr::Unbox { x: value },
        });
        value + 1
    } else {
        value
    };
    let mut module = IrModule::default();
    push(
        &mut module,
        IrDecl::Function {
            name: definition.base.name.clone(),
            params,
            result: output,
            body: returning(calls, returned),
            sorry_dep: None,
        },
        meter,
    )?;
    module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    validate_module(&module, meter)?;
    Ok(Some(module))
}

/// A checked constructor `fun n : Nat => D.mk Nat n n` can be an
/// identity after monomorphization. Require a real trivial layout and the
/// actual constructor, including its index. An arbitrary inhabitant of the
/// same dictionary type need not return its index.
fn indexed_nat_constructor(
    def: &DefinitionVal,
    env: &crate::Environment,
    meter: &mut Budget,
) -> Result<Option<Name>> {
    use fln_env::constants::DefinitionSafety;

    if def.safety != DefinitionSafety::Safe || !def.base.level_params.is_empty() {
        return Ok(None);
    }
    let ExprNode::ForallE {
        binder_name,
        binder_type,
        body: result,
        ..
    } = def.base.type_.node()
    else {
        return Ok(None);
    };
    let nat_name = Name::from_components(["Nat"]);
    let nat = |e: &Expr| matches!(e.node(), ExprNode::Const { name, levels } if levels.is_empty() && name == &nat_name);
    if !nat(binder_type) || !matches!(result.node(), ExprNode::App { .. }) {
        return Ok(None);
    }
    meter.charge(1)?;
    let ExprNode::Lam {
        binder_type, body, ..
    } = source_without_metadata(&def.value, meter)?.node()
    else {
        return Ok(None);
    };
    let (ty, args) = spine(result, meter)?;
    let [parameter, index] = args.as_slice() else {
        return Ok(None);
    };
    let ExprNode::Const {
        name: family,
        levels,
    } = ty.node()
    else {
        return Ok(None);
    };
    if !nat(binder_type) || !nat(parameter) || local(index, 1) != Some(0) {
        return Ok(None);
    }
    let (head, fields) = spine(body, meter)?;
    let [parameter, index, field] = fields.as_slice() else {
        return Ok(None);
    };
    let ExprNode::Const {
        name,
        levels: ctor_levels,
    } = head.node()
    else {
        return Ok(None);
    };
    let Some(ConstantInfo::Ctor(ctor)) = env.find(name) else {
        return Ok(None);
    };
    if ctor.is_unsafe
        || ctor.num_params != 2
        || ctor.num_fields != 1
        || &ctor.induct != family
        || levels != ctor_levels
        || !nat(parameter)
        || local(index, 1) != Some(0)
        || local(field, 1) != Some(0)
    {
        return Ok(None);
    }
    let Some((owner, instantiated)) = source_result_projection(result, env, meter)? else {
        return Ok(None);
    };
    if owner != *family || !nat(&instantiated) {
        return Ok(None);
    }
    Ok(Some(binder_name.clone()))
}

fn emit_nat_identity(name: &Name, meter: &mut Budget) -> Result<IrModule> {
    meter.charge(12)?;
    let mut module = IrModule::default();
    push(
        &mut module,
        IrDecl::Function {
            name: name.clone(),
            params: vec![IrParam {
                x: 1,
                borrow: true,
                ty: IrType::TObject,
            }],
            result: IrType::TObject,
            body: returning(vec![retain(1)], 1),
            sorry_dep: None,
        },
        meter,
    )?;
    module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    Ok(module)
}

pub(crate) struct IndexedIdentity {
    pub binder: Name,
    pub module: IrModule,
}

/// Use the same checked lowering for the importable compiler interface
/// even when the module's other executable definitions are not requested.
pub(crate) fn indexed_nat_identity(
    def: &DefinitionVal,
    env: &crate::Environment,
    available: usize,
) -> Result<(Option<IndexedIdentity>, usize)> {
    let mut meter = Budget(available as u64);
    let result = match indexed_nat_constructor(def, env, &mut meter)? {
        None => None,
        Some(binder) => {
            let module = emit_nat_identity(&def.base.name, &mut meter)?;
            // Both functions are closed. Validate the pair without a
            // foreign symbol table and charge the aggregate module budget.
            let checked = fln_olean::ir_types::validate_ir_types(
                std::slice::from_ref(&module),
                &Default::default(),
                fln_olean::ir_validate::IrValidationLimits {
                    max_declarations: module.decls.len(),
                    max_work: meter.0,
                    one_based_variables: true,
                    ..Default::default()
                },
            )
            .map_err(|error| {
                if error.is_resource() {
                    CompileError::Limit
                } else {
                    CompileError::Validation(error)
                }
            })?;
            meter.charge(usize::try_from(checked.work).map_err(|_| CompileError::Limit)?)?;
            Some(IndexedIdentity { binder, module })
        }
    };
    Ok((result, available - meter.0 as usize))
}

/// A chain consumes each function and its input exactly once. A pure
/// projection or identity instead borrows its arguments and retains its result.
struct Chain {
    input: usize,
    calls: Vec<usize>,
    closure: bool,
}

fn analyze(
    mut term: &Expr,
    slots: &[Slot],
    closure: bool,
    env: &crate::Environment,
    preparation: &mut Preparation<'_>,
    meter: &mut Budget,
) -> Result<Option<Chain>> {
    let mut calls = Vec::new();
    let mut seen = vec![false; slots.len()];
    let input = loop {
        let (head, args) = spine(term, meter)?;
        if args.is_empty() {
            let Some(index) = local(head, slots.len()) else {
                return Ok(None);
            };
            if slots[index].callable || slots[index].projection.is_some() {
                return Ok(None);
            }
            break index;
        }
        let mut receiver = None;
        // The only admitted calls are exact projections, either returned
        // directly or applied to one argument. Never erase a trailing call.
        for extra in [0, 1] {
            let Some(position) = args.len().checked_sub(1 + extra) else {
                continue;
            };
            let Some(index) = local(args[position], slots.len()) else {
                continue;
            };
            let Some((family, arity)) = &slots[index].projection else {
                continue;
            };
            if *arity != position
                || slots[index].callable != (extra == 1)
                || !inert(&args[..position], env, meter)?
            {
                continue;
            }
            let before = preparation.compiler_work();
            let actual = preparation
                .source_projection(head, position + 1)
                .map_err(ingress)?;
            meter.charge(preparation.compiler_work() - before)?;
            if matches!(actual, Some((owner, 0)) if &owner == family) {
                receiver = Some((index, args.get(position + 1)));
                break;
            }
        }
        let Some((index, next)) = receiver else {
            return Ok(None);
        };
        let Some(next) = next else {
            break index;
        };
        if std::mem::replace(&mut seen[index], true) {
            return Ok(None);
        }
        calls.try_reserve(1).map_err(|_| CompileError::Allocation)?;
        calls.push(index);
        term = next;
    };
    if slots[input].ty == IrType::Erased
        || (closure && input + 1 != slots.len())
        || (!calls.is_empty() && slots[input].ty != IrType::TObject)
    {
        return Ok(None);
    }
    seen[input] = true;
    if !calls.is_empty()
        && slots
            .iter()
            .zip(seen)
            .any(|(s, used)| s.ty != IrType::Erased && !used)
    {
        return Ok(None);
    }
    calls.reverse();
    Ok(Some(Chain {
        input,
        calls,
        closure,
    }))
}

pub(super) fn compile<'env>(
    definition: &DefinitionVal,
    ty: &Expr,
    erased: &[bool],
    required: &mut Vec<IrDecl>,
    env: &'env crate::Environment,
    preparation: &mut Preparation<'env>,
    meter: &mut Budget,
) -> Result<Option<IrModule>> {
    let mut dependency = None;
    let Some(mut module) = lower(
        definition,
        ty,
        erased,
        &mut dependency,
        env,
        preparation,
        meter,
    )?
    else {
        return Ok(None);
    };
    // Validate a partial application together with the projected method
    // derived from its checked definition. Module assembly must match that
    // entry against the real output before permitting either to be written.
    if let Some(target) = dependency {
        let entry = emit_projected(&target, meter)?
            .decls
            .into_iter()
            .find(|decl| decl.name() == &target)
            .ok_or_else(|| invariant("projected method entry"))?;
        module.decls.push(entry);
        validate_module(&module, meter)?;
        required
            .try_reserve(1)
            .map_err(|_| CompileError::Allocation)?;
        required.push(
            module
                .decls
                .pop()
                .ok_or_else(|| invariant("projected method entry"))?,
        );
    } else {
        validate_module(&module, meter)?;
    }
    Ok(Some(module))
}

fn lower<'env>(
    definition: &DefinitionVal,
    ty: &Expr,
    erased: &[bool],
    dependency: &mut Option<Name>,
    env: &'env crate::Environment,
    preparation: &mut Preparation<'env>,
    meter: &mut Budget,
) -> Result<Option<IrModule>> {
    if erased == [false] && indexed_nat_constructor(definition, env, meter)?.is_some() {
        return emit_nat_identity(&definition.base.name, meter).map(Some);
    }
    // A definition returning a projected method can have one fewer
    // lambda than its public signature. Supply that argument at the call.
    if erased == [true, false, false] {
        let before = preparation.compiler_work();
        let direct = Methods {
            env,
            preparation,
            meter,
        }
        .projected_method(ty, &definition.value)?;
        meter.charge(preparation.compiler_work() - before)?;
        if direct {
            return emit_projected(&definition.base.name, meter).map(Some);
        }
    }
    let mut result = ty;
    let mut value = &definition.value;
    let mut domains = Vec::new();
    for _ in erased {
        meter.charge(1)?;
        let ExprNode::ForallE {
            binder_type, body, ..
        } = result.node()
        else {
            return Ok(None);
        };
        let ExprNode::Lam { body: inner, .. } = source_without_metadata(value, meter)?.node()
        else {
            return Ok(None);
        };
        domains
            .try_reserve(1)
            .map_err(|_| CompileError::Allocation)?;
        domains.push(binder_type);
        result = body;
        value = inner;
    }
    let ExprNode::App { f, .. } = result.node() else {
        return Ok(None);
    };
    if !erased.contains(&true) {
        let before = preparation.compiler_work();
        let plan = Methods {
            env,
            preparation,
            meter,
        }
        .concrete(&domains, result, value)?;
        meter.charge(preparation.compiler_work() - before)?;
        return plan
            .map(|plan| {
                let index = (!domains.is_empty()).then_some(IrType::TObject);
                plan.emit(&definition.base.name, index, meter)
            })
            .transpose();
    }
    if matches!(f.node(), ExprNode::BVar { .. }) {
        if erased == [true, true, false, false]
            && let Some(chain) = dependent_application(&domains, result, value, meter)?
        {
            let slots: [Slot; 4] = std::array::from_fn(|i| Slot {
                ty: if erased[i] {
                    IrType::Erased
                } else {
                    IrType::TObject
                },
                projection: None,
                callable: chain.calls.first() == Some(&i),
            });
            return emit(&definition.base.name, &slots, &chain, meter).map(Some);
        }
        let before = preparation.compiler_work();
        let methods = Methods {
            env,
            preparation,
            meter,
        };
        let plan = methods.recognize(&domains, erased, result, value)?;
        meter.charge(preparation.compiler_work() - before)?;
        return plan
            .map(|plan| plan.emit(&definition.base.name, meter))
            .transpose();
    }
    let (field, work) = preparation.source_field(result).map_err(ingress)?;
    meter.charge(work)?;
    let Some(field) = field else {
        return Ok(None);
    };
    let (head, args) = spine(value, meter)?;
    let Some((&term, parameters)) = args.split_last() else {
        return Ok(None);
    };
    if field.fields != 1
        || field.parameters != parameters.len()
        || !matches!(head.node(), ExprNode::Const { name, .. } if *name == field.constructor)
        || !inert(parameters, env, meter)?
    {
        return Ok(None);
    }
    if matches!(domains[0].node(), ExprNode::Sort { level } if level.is_never_zero()) {
        let before = preparation.compiler_work();
        let mut methods = Methods {
            env,
            preparation,
            meter,
        };
        if erased == [true] {
            let plan = methods.unary_constructor(&field.ty, term)?;
            meter.charge(preparation.compiler_work() - before)?;
            if let Some(plan) = plan {
                return plan
                    .emit(&definition.base.name, Some(IrType::Erased), meter)
                    .map(Some);
            }
        } else if erased == [true, false] && nat_method(&field.ty, 2) {
            let function = methods.partial_method(domains[1], term)?;
            meter.charge(preparation.compiler_work() - before)?;
            if let Some(function) = function {
                let module = emit_partial(&definition.base.name, &function, meter)?;
                *dependency = Some(function);
                return Ok(Some(module));
            }
        }
    }
    let mut slots = Vec::new();
    slots
        .try_reserve_exact(erased.len().saturating_add(1))
        .map_err(|_| CompileError::Allocation)?;
    for (i, (domain, erased)) in domains.iter().zip(erased).enumerate() {
        if *erased {
            slots.push(Slot {
                ty: IrType::Erased,
                projection: None,
                callable: false,
            });
        } else if let Some(slot) = slot(domain, &domains[..i], env, preparation, meter)? {
            slots.push(slot);
        } else {
            return Ok(None);
        }
    }
    let (term, closure) = match (field.ty.node(), term.node()) {
        (
            ExprNode::ForallE {
                binder_type, body, ..
            },
            ExprNode::Lam { body: inner, .. },
        ) if abstract_value(body, &domains, 1) => {
            let Some(input) = slot(binder_type, &domains, env, preparation, meter)? else {
                return Ok(None);
            };
            if input.ty != IrType::TObject || input.callable {
                return Ok(None);
            }
            slots.push(input);
            (inner, true)
        }
        (ExprNode::BVar { .. }, _) if abstract_value(&field.ty, &domains, 0) => (term, false),
        (ExprNode::Const { .. }, _) => (term, false),
        _ => return Ok(None),
    };
    let Some(chain) = analyze(term, &slots, closure, env, preparation, meter)? else {
        return Ok(None);
    };
    if closure {
        slots.pop();
    }
    if chain.calls.len().saturating_add(1) > fln_rt::abi::CLOSURE_MAX_ARGS {
        return Ok(None);
    }
    emit(&definition.base.name, &slots, &chain, meter).map(Some)
}

fn retain(x: u64) -> IrStmt {
    IrStmt::Inc {
        x,
        n: 1,
        checked: true,
        persistent: false,
    }
}

// A second linear form maps a dictionary conversion under a monad:
// bind (lift action) (fun x => pure ((convert x).field)). The lift is
// optional. Everything below is derived from the admitted projections,
// including the order of the parent dictionaries in the two records.
struct MethodPlan {
    parent: u64,
    bind: u64,
    pure: u64,
    lift: bool,
}

/// A closed conversion either preserves the argument's representation
/// through a trivial wrapper, or consumes it to construct a singleton.
enum Conversion {
    Identity,
    Unary(IrCtorInfo),
    Singleton { empty: IrCtorInfo, pair: IrCtorInfo },
}

struct Methods<'a, 'env> {
    env: &'env crate::Environment,
    preparation: &'a mut Preparation<'env>,
    meter: &'a mut Budget,
}

fn type_constructor(ty: &Expr) -> bool {
    matches!(ty.node(), ExprNode::ForallE { binder_type, body, .. }
        if matches!(binder_type.node(), ExprNode::Sort { level } if !level.is_zero())
            && matches!(body.node(), ExprNode::Sort { level } if !level.is_zero()))
}

fn applied_local(term: &Expr, count: usize, function: usize, argument: usize) -> bool {
    matches!(term.node(), ExprNode::App { f, a }
        if local(f, count) == Some(function) && local(a, count) == Some(argument))
}

// The argument and its dependent callback may occur in either order. The
// codomain must be precisely the erased family's application to this value.
// A more complex expression could require evaluation before the call.
fn dependent_application(
    domains: &[&Expr],
    result: &Expr,
    value: &Expr,
    meter: &mut Budget,
) -> Result<Option<Chain>> {
    let [ty, family, _, _] = domains else {
        return Ok(None);
    };
    let sort = |e: &Expr| matches!(e.node(), ExprNode::Sort { level } if !level.is_zero());
    if !sort(ty)
        || !matches!(family.node(), ExprNode::ForallE { binder_type, body, .. }
        if local(binder_type, 1) == Some(0) && sort(body))
    {
        return Ok(None);
    }
    let (callee, args) = spine(value, meter)?;
    let [arg] = args.as_slice() else {
        return Ok(None);
    };
    for (input, function) in [(2, 3), (3, 2)] {
        if local(arg, 4) == Some(input)
            && local(callee, 4) == Some(function)
            && local(domains[input], input) == Some(0)
            && applied_local(result, 4, 1, input)
            && let ExprNode::ForallE {
                binder_type, body, ..
            } = domains[function].node()
            && local(binder_type, function) == Some(0)
            && applied_local(body, function + 1, 1, function)
        {
            return Ok(Some(Chain {
                input,
                calls: vec![function],
                closure: false,
            }));
        }
    }
    Ok(None)
}

// Nat uses the tagged object calling convention, including for large
// naturals. The result parameter sits underneath the method's input.
fn nat_method(ty: &Expr, depth: u32) -> bool {
    matches!(ty.node(), ExprNode::ForallE { binder_type, body, .. }
        if matches!(binder_type.node(), ExprNode::Const { name, levels }
            if levels.is_empty() && name == &Name::from_components(["Nat"]))
        && matches!(body.node(), ExprNode::BVar { idx } if *idx == depth))
}

impl Methods<'_, '_> {
    // Recognize only a one-field dictionary D R whose runtime value is
    // itself the method. A second field would require a real projection.
    fn method_family(&mut self, domain: &Expr) -> Result<Option<Name>> {
        if !matches!(domain.node(), ExprNode::App { a, .. }
            if matches!(a.node(), ExprNode::BVar { idx: 0 }))
        {
            return Ok(None);
        }
        let (field, _) = self.preparation.source_field(domain).map_err(ingress)?;
        Ok(field
            .filter(|f| f.fields == 1 && f.parameters == 1 && nat_method(&f.ty, 1))
            .map(|f| f.family))
    }

    fn projected_method(&mut self, ty: &Expr, value: &Expr) -> Result<bool> {
        let ExprNode::ForallE {
            binder_type, body, ..
        } = ty.node()
        else {
            return Ok(false);
        };
        let ExprNode::ForallE {
            binder_type: domain,
            body: result,
            ..
        } = body.node()
        else {
            return Ok(false);
        };
        if !matches!(binder_type.node(), ExprNode::Sort { level } if level.is_never_zero())
            || !nat_method(result, 2)
        {
            return Ok(false);
        }
        let mut term = value;
        for _ in 0..2 {
            let ExprNode::Lam { body, .. } = source_without_metadata(term, self.meter)?.node()
            else {
                return Ok(false);
            };
            term = body;
        }
        let (head, args) = spine(term, self.meter)?;
        if !forwarded_pair(&args) {
            return Ok(false);
        }
        let Some(family) = self.method_family(domain)? else {
            return Ok(false);
        };
        Ok(self
            .preparation
            .source_projection(head, 2)
            .map_err(ingress)?
            == Some((family, 0)))
    }

    // Keep the public call edge, including its erased argument. Validate
    // the target with the same rule as its definition before selecting PAP.
    fn partial_method(&mut self, domain: &Expr, term: &Expr) -> Result<Option<Name>> {
        let (head, args) = spine(term, self.meter)?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Defn(def)) = self.env.find(name) else {
            return Ok(None);
        };
        let Some(body) = self.preparation.projection_body(head).map_err(ingress)? else {
            return Ok(None);
        };
        if !forwarded_pair(&args)
            || self.method_family(domain)?.is_none()
            || !self.projected_method(&def.base.type_, &body)?
        {
            return Ok(None);
        }
        Ok(Some(name.clone()))
    }

    fn unary_constructor(&mut self, ty: &Expr, term: &Expr) -> Result<Option<Conversion>> {
        let ExprNode::ForallE {
            binder_type, body, ..
        } = ty.node()
        else {
            return Ok(None);
        };
        let (head, params) = spine(term, self.meter)?;
        if !matches!(binder_type.node(), ExprNode::BVar { idx: 0 })
            || !matches!(body.node(), ExprNode::App { a, .. }
                if matches!(a.node(), ExprNode::BVar { idx: 1 }))
            || !matches!(params.as_slice(), [p] if matches!(p.node(), ExprNode::BVar { idx: 0 }))
        {
            return Ok(None);
        }
        let Some(layout) = self.layout(body)? else {
            return Ok(None);
        };
        if layout.unboxed_field().is_some() || layout.carrier() != &IrType::TObject {
            return Ok(None);
        }
        Ok(self
            .constructor(&layout, head, &params, 1)?
            .map(Conversion::Unary))
    }

    fn layout(&mut self, ty: &Expr) -> Result<Option<CompilerData>> {
        let (head, args) = spine(ty, self.meter)?;
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(ind)) = self.env.find(name) else {
            return Ok(None);
        };
        if args.len() != ind.num_params as usize {
            return Ok(None);
        }
        CompilerData::from_inductive_metadata(
            ind,
            |name| self.env.find(name),
            |work| self.meter.charge(work),
        )
    }

    fn tagged(&mut self, ty: &Expr) -> Result<bool> {
        // An unboxed generic field can specialize to a scalar. A generic
        // TObject cache alone does not establish its instantiated ABI.
        Ok(self.preparation.source_mixed_sum(ty).map_err(ingress)?
            || self.layout(ty)?.is_some_and(|data| {
                data.unboxed_field().is_none() && data.carrier() == &IrType::TObject
            }))
    }

    fn indices(&mut self, args: &[&Expr]) -> Result<bool> {
        for arg in args {
            if !self.preparation.source_inert_index(arg).map_err(ingress)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Constructor tags and field counts come from the admitted family's
    // compiler metadata. Only full object fields can use this allocation.
    fn constructor(
        &mut self,
        layout: &CompilerData,
        head: &Expr,
        params: &[&Expr],
        size: usize,
    ) -> Result<Option<IrCtorInfo>> {
        let ExprNode::Const { name, .. } = head.node() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.env.find(name) else {
            return Ok(None);
        };
        if &ctor.induct != layout.name()
            || ctor.num_fields as usize != size
            || ctor.num_params as usize != params.len()
            || !self.indices(params)?
        {
            return Ok(None);
        }
        self.meter.charge(layout.constructors().len())?;
        let Some((owner, fields)) = layout.constructors().nth(ctor.cidx as usize) else {
            return Ok(None);
        };
        if name != owner || fields.len() != size || !fields.iter().all(|t| *t == IrType::TObject) {
            return Ok(None);
        }
        Ok(Some(IrCtorInfo {
            name: name.clone(),
            cidx: ctor.cidx.into(),
            size: size as u64,
            usize: 0,
            ssize: 0,
        }))
    }

    fn concrete(
        &mut self,
        domains: &[&Expr],
        result: &Expr,
        value: &Expr,
    ) -> Result<Option<Conversion>> {
        let (ctor, args) = spine(value, self.meter)?;
        let Some((term, params)) = args.split_last() else {
            return Ok(None);
        };
        let ExprNode::Lam { body, .. } = term.node() else {
            return Ok(None);
        };
        let (field, _) = self.preparation.source_field(result).map_err(ingress)?;
        let Some(field) = field else { return Ok(None) };
        if field.fields != 1
            || field.parameters != params.len()
            || !matches!(ctor.node(), ExprNode::Const { name, .. } if name == &field.constructor)
            || !self.indices(params)?
        {
            return Ok(None);
        }
        match domains {
            [] => {}
            [index] if self.tagged(index)? => {}
            _ => return Ok(None),
        }
        let ExprNode::ForallE {
            binder_type: input,
            body: output,
            ..
        } = field.ty.node()
        else {
            return Ok(None);
        };
        self.meter.charge_expression(output)?;
        if output.has_loose_bvar(0) {
            return Ok(None);
        }
        let (head, args) = spine(body, self.meter)?;
        if domains.is_empty()
            && args.is_empty()
            && matches!(head.node(), ExprNode::BVar { idx: 0 })
            && matches!(input.node(), ExprNode::Const { name, levels }
                if levels.is_empty() && name == &Name::from_components(["Nat"]))
            && input == output
        {
            return Ok(Some(Conversion::Identity));
        }
        let Some((last, params)) = args.split_last() else {
            return Ok(None);
        };
        if matches!(last.node(), ExprNode::BVar { idx: 0 }) && self.indices(params)? {
            let (wrapped, _) = self.preparation.source_field(input).map_err(ingress)?;
            if let Some(w) = wrapped
                && w.fields == 1
                && self.tagged(output)?
                && self
                    .preparation
                    .source_projection(head, args.len())
                    .map_err(ingress)?
                    == Some((w.family, 0))
            {
                return Ok(Some(Conversion::Identity));
            }
            let (wrapped, _) = self.preparation.source_field(output).map_err(ingress)?;
            if let Some(w) = wrapped
                && w.fields == 1
                && w.parameters == params.len()
                && matches!(head.node(), ExprNode::Const { name, .. } if name == &w.constructor)
                && self.tagged(input)?
            {
                return Ok(Some(Conversion::Identity));
            }
        }
        let [params @ .., x, end] = args.as_slice() else {
            return Ok(None);
        };
        if !matches!(x.node(), ExprNode::BVar { idx: 0 }) || !self.tagged(input)? {
            return Ok(None);
        }
        let Some(layout) = self.layout(output)? else {
            return Ok(None);
        };
        if layout.carrier() != &IrType::TObject || layout.unboxed_field().is_some() {
            return Ok(None);
        }
        let (nil, parameters) = spine(end, self.meter)?;
        let Some(empty) = self.constructor(&layout, nil, &parameters, 0)? else {
            return Ok(None);
        };
        let Some(pair) = self.constructor(&layout, head, params, 2)? else {
            return Ok(None);
        };
        Ok(Some(Conversion::Singleton { empty, pair }))
    }

    /// A raw projection index is a runtime offset only for a record whose
    /// fields are all live objects, in constructor order. A trivial method
    /// wrapper has no heap slot at all and must be unboxed instead.
    fn method(
        &mut self,
        head: &Expr,
        arity: usize,
        result: IrType,
        unbox: bool,
    ) -> Result<Option<u64>> {
        let Some((family, field)) = self
            .preparation
            .source_projection(head, arity)
            .map_err(ingress)?
        else {
            return Ok(None);
        };
        let Some(ConstantInfo::Induct(ind)) = self.env.find(&family) else {
            return Ok(None);
        };
        let [ctor] = ind.ctors.as_slice() else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(ctor)) = self.env.find(ctor) else {
            return Ok(None);
        };
        let Some(layout) = CompilerData::from_inductive_metadata(
            ind,
            |name| self.env.find(name),
            |work| self.meter.charge(work),
        )?
        else {
            return Ok(None);
        };
        let Some((_, fields)) = layout.constructors().next() else {
            return Ok(None);
        };
        let valid = fields.len() == ctor.num_fields as usize
            && fields
                .iter()
                .all(|ty| matches!(ty, IrType::Object | IrType::TObject))
            && usize::try_from(field).ok().and_then(|i| fields.get(i)) == Some(&result)
            && if unbox {
                fields.len() == 1 && layout.unboxed_field() == Some(&result)
            } else {
                fields.len() > 1
                    && layout.unboxed_field().is_none()
                    && layout.carrier() == &IrType::Object
            };
        Ok(valid.then_some(field))
    }

    fn recognize(
        mut self,
        domains: &[&Expr],
        erased: &[bool],
        result: &Expr,
        body: &Expr,
    ) -> Result<Option<MethodPlan>> {
        // All type constructors and both element types occupy erased
        // parameters. The remaining slots are consumed exactly once.
        let lift = match erased {
            [true, true, true, false, false, false] => false,
            [true, true, true, true, false, false, false, false] => true,
            _ => return Ok(None),
        };
        let n = domains.len();
        let target = usize::from(lift);
        let a = target + 1;
        let b = a + 1;
        let convert = n - 3;
        let dictionary = n - 2;
        let input = n - 1;
        if !domains[..a].iter().all(|ty| type_constructor(ty))
            || !domains[a..=b]
                .iter()
                .all(|ty| matches!(ty.node(), ExprNode::Sort { level } if !level.is_zero()))
            || !applied_local(domains[input], input, 0, a)
            || !applied_local(result, n, target, b)
        {
            return Ok(None);
        }
        let (bind_fn, args) = spine(body, self.meter)?;
        let [m, bind_dict, from, to, action, continuation] = args.as_slice() else {
            return Ok(None);
        };
        let (get_bind, bind_args) = spine(bind_dict, self.meter)?;
        let [bind_m, bind_owner] = bind_args.as_slice() else {
            return Ok(None);
        };
        if local(m, n) != Some(target)
            || local(bind_m, n) != Some(target)
            || local(bind_owner, n) != Some(dictionary)
            || local(from, n) != Some(a)
            || local(to, n) != Some(b)
        {
            return Ok(None);
        }
        if lift {
            let (lift_fn, lift_args) = spine(action, self.meter)?;
            let [src, dst, lift_owner, element, x] = lift_args.as_slice() else {
                return Ok(None);
            };
            if local(src, n) != Some(0)
                || local(dst, n) != Some(target)
                || local(lift_owner, n) != Some(n - 4)
                || local(element, n) != Some(a)
                || local(x, n) != Some(input)
                || self.method(lift_fn, 3, IrType::TObject, true)?.is_none()
            {
                return Ok(None);
            }
        } else if local(action, n) != Some(input) {
            return Ok(None);
        }
        let ExprNode::Lam {
            binder_type, body, ..
        } = continuation.node()
        else {
            return Ok(None);
        };
        let (pure_fn, args) = spine(body, self.meter)?;
        let [pure_m, pure_dict, ty, mapped] = args.as_slice() else {
            return Ok(None);
        };
        let (get_pure, args) = spine(pure_dict, self.meter)?;
        let [pure_parent_m, parent] = args.as_slice() else {
            return Ok(None);
        };
        let (get_parent, args) = spine(parent, self.meter)?;
        let [parent_m, parent_owner] = args.as_slice() else {
            return Ok(None);
        };
        if local(binder_type, n) != Some(a)
            || local(ty, n + 1) != Some(b)
            || [pure_m, pure_parent_m, parent_m]
                .iter()
                .any(|v| local(v, n + 1) != Some(target))
            || local(parent_owner, n + 1) != Some(dictionary)
        {
            return Ok(None);
        }
        let (project, args) = spine(mapped, self.meter)?;
        let Some((application, parameters)) = args.split_last() else {
            return Ok(None);
        };
        let ExprNode::ForallE {
            binder_type, body, ..
        } = domains[convert].node()
        else {
            return Ok(None);
        };
        if local(binder_type, convert) != Some(a)
            || !applied_local(application, n + 1, convert, n)
            || !inert(parameters, self.env, self.meter)?
        {
            return Ok(None);
        }
        let (field, _) = self.preparation.source_field(body).map_err(ingress)?;
        let Some(field) = field else { return Ok(None) };
        if local(&field.ty, convert + 1) != Some(b)
            || self
                .preparation
                .source_projection(project, args.len())
                .map_err(ingress)?
                != Some((field.family, 0))
            || self.method(bind_fn, 2, IrType::TObject, true)?.is_none()
            || self.method(pure_fn, 2, IrType::TObject, true)?.is_none()
        {
            return Ok(None);
        }
        let Some(bind) = self.method(get_bind, 2, IrType::TObject, false)? else {
            return Ok(None);
        };
        let Some(parent) = self.method(get_parent, 2, IrType::Object, false)? else {
            return Ok(None);
        };
        let Some(pure) = self.method(get_pure, 2, IrType::TObject, false)? else {
            return Ok(None);
        };
        Ok(Some(MethodPlan {
            parent,
            bind,
            pure,
            lift,
        }))
    }
}

impl Conversion {
    fn emit(self, name: &Name, index: Option<IrType>, meter: &mut Budget) -> Result<IrModule> {
        meter.charge(48)?;
        let mut module = IrModule::default();
        let root = if index.is_some() {
            Name::str(name.clone(), "_redArg")
        } else {
            name.clone()
        };
        let lambda = Name::str(root.clone(), "_lam_0");
        let closed = Name::str(root.clone(), "_closed_0");
        let identity = matches!(self, Self::Identity);
        let body = match self {
            Self::Identity => returning(vec![retain(1)], 1),
            Self::Unary(info) => returning(
                vec![IrStmt::VDecl {
                    x: 2,
                    ty: IrType::Object,
                    expr: IrExpr::Ctor {
                        info,
                        args: vec![IrArg::Var(1)],
                    },
                }],
                2,
            ),
            Self::Singleton { empty, pair } => returning(
                vec![
                    IrStmt::VDecl {
                        x: 2,
                        ty: IrType::Tagged,
                        expr: IrExpr::Ctor {
                            info: empty,
                            args: Vec::new(),
                        },
                    },
                    IrStmt::VDecl {
                        x: 3,
                        ty: IrType::Object,
                        expr: IrExpr::Ctor {
                            info: pair,
                            args: vec![IrArg::Var(1), IrArg::Var(2)],
                        },
                    },
                ],
                3,
            ),
        };
        push(
            &mut module,
            IrDecl::Function {
                name: lambda.clone(),
                params: vec![IrParam {
                    x: 1,
                    borrow: identity,
                    ty: IrType::TObject,
                }],
                result: IrType::TObject,
                body,
                sorry_dep: None,
            },
            meter,
        )?;
        let function = if identity {
            Name::str(lambda, "_boxed")
        } else {
            lambda
        };
        module.decls.push(IrDecl::Function {
            name: closed.clone(),
            params: Vec::new(),
            result: IrType::Object,
            body: returning(
                vec![IrStmt::VDecl {
                    x: 1,
                    ty: IrType::Object,
                    expr: IrExpr::Pap {
                        function,
                        args: Vec::new(),
                    },
                }],
                1,
            ),
            sorry_dep: None,
        });
        // A runtime index which is unused by the method stays borrowed on
        // the public entry. Arity reduction uses the pin's void parameter.
        for reduced in [false, true]
            .into_iter()
            .take(1 + usize::from(index.is_some()))
        {
            let params = if let Some(ty) = &index {
                vec![IrParam {
                    x: 1,
                    borrow: !reduced && *ty == IrType::TObject,
                    ty: if reduced { IrType::Void } else { ty.clone() },
                }]
            } else {
                Vec::new()
            };
            let x = params.len() as u64 + 1;
            push(
                &mut module,
                IrDecl::Function {
                    name: if reduced { root.clone() } else { name.clone() },
                    params,
                    result: IrType::Object,
                    body: returning(
                        vec![
                            IrStmt::VDecl {
                                x,
                                ty: IrType::Object,
                                expr: IrExpr::Fap {
                                    function: closed.clone(),
                                    args: Vec::new(),
                                },
                            },
                            retain(x),
                        ],
                        x,
                    ),
                    sorry_dep: None,
                },
                meter,
            )?;
        }
        module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
        Ok(module)
    }
}

impl MethodPlan {
    fn emit(self, name: &Name, meter: &mut Budget) -> Result<IrModule> {
        use IrArg::{Erased, Var};
        let reduced = Name::str(name.clone(), "_redArg");
        let lambda = Name::str(reduced.clone(), "_lam_0");
        let parameter = |x, ty| IrParam {
            x,
            ty,
            borrow: false,
        };
        let bind = |x, ty, expr| IrStmt::VDecl { x, ty, expr };
        let call = |x, f, args| bind(x, IrType::TObject, IrExpr::Ap { x: f, args });
        let release = |x| IrStmt::Dec {
            x,
            n: 1,
            checked: true,
            persistent: false,
        };
        let mut module = IrModule::default();
        module.decls.push(IrDecl::Function {
            name: lambda.clone(),
            params: (1..=3).map(|x| parameter(x, IrType::TObject)).collect(),
            result: IrType::TObject,
            body: returning(
                vec![call(4, 1, vec![Var(3)]), call(5, 2, vec![Erased, Var(4)])],
                5,
            ),
            sorry_dep: None,
        });
        let count = 3 + u64::from(self.lift);
        for (owner, skipped) in [(name.clone(), count), (reduced, 0)] {
            let input = count + skipped;
            let dictionary = input - 1;
            let convert = dictionary - 1;
            let params = (1..=input)
                .map(|x| {
                    parameter(
                        x,
                        if x <= skipped {
                            IrType::Erased
                        } else if x == dictionary {
                            IrType::Object
                        } else {
                            IrType::TObject
                        },
                    )
                })
                .collect();
            // Hold a reference to both projections before releasing their
            // common owner. The continuation takes ownership of its captures.
            let parent = input + 1;
            let method = input + 2;
            let pure = input + 3;
            let mut stmts = vec![
                bind(
                    parent,
                    IrType::Object,
                    IrExpr::Proj {
                        x: dictionary,
                        i: self.parent,
                    },
                ),
                retain(parent),
                bind(
                    method,
                    IrType::TObject,
                    IrExpr::Proj {
                        x: dictionary,
                        i: self.bind,
                    },
                ),
                retain(method),
                release(dictionary),
                bind(
                    pure,
                    IrType::TObject,
                    IrExpr::Proj {
                        x: parent,
                        i: self.pure,
                    },
                ),
                retain(pure),
                release(parent),
            ];
            let argument = if self.lift {
                stmts.push(call(pure + 1, convert - 1, vec![Erased, Var(input)]));
                pure + 1
            } else {
                input
            };
            let k = pure + 1 + u64::from(self.lift);
            stmts.push(bind(
                k,
                IrType::Object,
                IrExpr::Pap {
                    function: lambda.clone(),
                    args: vec![Var(convert), Var(pure)],
                },
            ));
            stmts.push(call(
                k + 1,
                method,
                vec![Erased, Erased, Var(argument), Var(k)],
            ));
            meter.charge(stmts.len().saturating_mul(4))?;
            module.decls.push(IrDecl::Function {
                name: owner,
                params,
                result: IrType::TObject,
                body: returning(stmts, k + 1),
                sorry_dep: None,
            });
        }
        module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
        Ok(module)
    }
}

fn returning(stmts: Vec<IrStmt>, x: u64) -> IrBody {
    IrBody {
        stmts,
        terminal: Box::new(IrTerminal::Ret(IrArg::Var(x))),
    }
}

fn forwarded_pair(args: &[&Expr]) -> bool {
    matches!(args, [ty, dict] if matches!(ty.node(), ExprNode::BVar { idx: 1 })
        && matches!(dict.node(), ExprNode::BVar { idx: 0 }))
}

fn emit_projected(name: &Name, meter: &mut Budget) -> Result<IrModule> {
    let slots = [IrType::Erased, IrType::TObject, IrType::TObject].map(|ty| Slot {
        ty,
        projection: None,
        callable: false,
    });
    let chain = Chain {
        input: 2,
        calls: vec![1],
        closure: false,
    };
    emit(name, &slots, &chain, meter)
}

fn emit_partial(name: &Name, function: &Name, meter: &mut Budget) -> Result<IrModule> {
    meter.charge(24)?;
    let mut module = IrModule::default();
    for (entry, input) in [(name.clone(), 2), (Name::str(name.clone(), "_redArg"), 1)] {
        let params = (1..=input)
            .map(|x| IrParam {
                x,
                ty: if x == input {
                    IrType::TObject
                } else {
                    IrType::Erased
                },
                borrow: false,
            })
            .collect();
        let x = input + 1;
        push(
            &mut module,
            IrDecl::Function {
                name: entry,
                params,
                result: IrType::Object,
                body: returning(
                    vec![IrStmt::VDecl {
                        x,
                        ty: IrType::Object,
                        expr: IrExpr::Pap {
                            function: function.clone(),
                            args: vec![IrArg::Erased, IrArg::Var(input)],
                        },
                    }],
                    x,
                ),
                sorry_dep: None,
            },
            meter,
        )?;
    }
    module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    Ok(module)
}

fn apply(count: usize, input: u64, calls: impl Iterator<Item = u64>) -> IrBody {
    let mut stmts = Vec::new();
    let mut value = input;
    for (i, function) in calls.enumerate() {
        let x = (count + i + 1) as u64;
        stmts.push(IrStmt::VDecl {
            x,
            ty: IrType::TObject,
            expr: IrExpr::Ap {
                x: function,
                args: vec![IrArg::Var(value)],
            },
        });
        value = x;
    }
    returning(stmts, value)
}

fn push(module: &mut IrModule, entry: IrDecl, meter: &mut Budget) -> Result<()> {
    let IrDecl::Function { params, result, .. } = &entry else {
        return Err(invariant("field forwarding entry"));
    };
    if requires_source_boxed(params, result, true) {
        module.decls.push(boxed_wrapper(&entry, meter)?);
    }
    module.decls.push(entry);
    Ok(())
}

fn emit(name: &Name, slots: &[Slot], chain: &Chain, meter: &mut Budget) -> Result<IrModule> {
    meter.charge(slots.len().saturating_mul(12).saturating_add(12))?;
    let mut module = IrModule::default();
    let reduced = Name::str(name.clone(), "_redArg");
    let lambda = Name::str(reduced.clone(), "_lam_0");
    let closed = Name::str(reduced.clone(), "_closed_0");
    let identity = chain.calls.is_empty();
    if chain.closure {
        let arity = chain.calls.len() as u64 + 1;
        let body = if identity {
            returning(vec![retain(1)], 1)
        } else {
            apply(arity as usize, arity, 1..arity)
        };
        push(
            &mut module,
            IrDecl::Function {
                name: lambda.clone(),
                params: (1..=arity)
                    .map(|x| IrParam {
                        x,
                        borrow: identity,
                        ty: IrType::TObject,
                    })
                    .collect(),
                result: IrType::TObject,
                body,
                sorry_dep: None,
            },
            meter,
        )?;
        if identity {
            module.decls.push(IrDecl::Function {
                name: closed.clone(),
                params: Vec::new(),
                result: IrType::TObject,
                body: returning(
                    vec![IrStmt::VDecl {
                        x: 1,
                        ty: IrType::Object,
                        expr: IrExpr::Pap {
                            function: Name::str(lambda.clone(), "_boxed"),
                            args: Vec::new(),
                        },
                    }],
                    1,
                ),
                sorry_dep: None,
            });
        }
    }
    for shrink in [false, true] {
        let mut params = Vec::new();
        let mut indices = vec![0; slots.len()];
        for (i, slot) in slots.iter().enumerate() {
            let used = if identity {
                !chain.closure && i == chain.input
            } else {
                slot.ty != IrType::Erased
            };
            if shrink && !used {
                continue;
            }
            let x = params.len() as u64 + 1;
            indices[i] = x;
            params.push(IrParam {
                x,
                borrow: identity && slot.ty == IrType::TObject,
                ty: slot.ty.clone(),
            });
        }
        if params.is_empty() {
            params.push(IrParam {
                x: 1,
                borrow: false,
                ty: IrType::Void,
            });
        }
        let mut calls = chain.calls.iter().map(|&i| indices[i]);
        let (body, result) = if chain.closure {
            let x = params.len() as u64 + 1;
            let stmts = if identity {
                vec![
                    IrStmt::VDecl {
                        x,
                        ty: IrType::TObject,
                        expr: IrExpr::Fap {
                            function: closed.clone(),
                            args: Vec::new(),
                        },
                    },
                    retain(x),
                ]
            } else {
                vec![IrStmt::VDecl {
                    x,
                    ty: IrType::Object,
                    expr: IrExpr::Pap {
                        function: lambda.clone(),
                        args: calls.by_ref().map(IrArg::Var).collect(),
                    },
                }]
            };
            (returning(stmts, x), IrType::TObject)
        } else {
            let input = indices[chain.input];
            let result = slots[chain.input].ty.clone();
            let body = if identity && result == IrType::TObject {
                returning(vec![retain(input)], input)
            } else {
                apply(params.len(), input, calls)
            };
            (body, result)
        };
        push(
            &mut module,
            IrDecl::Function {
                name: if shrink {
                    reduced.clone()
                } else {
                    name.clone()
                },
                params,
                result,
                body,
                sorry_dep: None,
            },
            meter,
        )?;
    }
    module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    Ok(module)
}
