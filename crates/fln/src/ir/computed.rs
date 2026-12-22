//! Executable counterparts of the checked computed-field interfaces. Compile
//! applications of the logical operations through normal runtime preparation.
//! This keeps the generated casts behind their existing validation boundary.
use super::*;
use fln_core::expr::{Expr, ExprNode};
use fln_core::outcome::Outcome;
use fln_elab::computed_fields::{ComputedConstructor, ComputedFamily};
use fln_env::constants::{DefinitionSafety, DefinitionVal, ReducibilityHints};
use fln_olean::write::source::{CompilerSignature, PureCompilerSignature};
use std::collections::{BTreeMap, BTreeSet};

/// Evidence collected while scheduling the defining module. The record
/// fields come from its validated projection journal and constructor layouts.
/// An imported name alone cannot authorize an inlined load.
#[derive(Default)]
pub(crate) struct SourceLayouts {
    pub word_families: BTreeSet<Name>,
    pub record_fields: BTreeMap<Name, (Name, u64, IrType)>,
}

pub(crate) enum CallbackResult {
    Value(IrType),
    ReaderState,
}

/// A method can return its boxed argument unchanged, a primitive, a
/// uniform sum or a checked action. No constructor is ever opened.
/// The caller proves the argument's carrier in its own checked world.
pub(crate) fn callback_result<E>(
    argument: &Name,
    carrier: &IrType,
    result: &Expr,
    env: &crate::Environment,
    mut charge: impl FnMut(usize) -> std::result::Result<(), E>,
) -> std::result::Result<Option<CallbackResult>, E> {
    charge(3)?;
    if let ExprNode::Const { name, levels } = result.node()
        && levels.is_empty()
    {
        let ty = if name == argument {
            Some(carrier.clone())
        } else if name == &Name::from_components(["Bool"]) {
            Some(IrType::UInt8)
        } else if name == &Name::from_components(["Nat"]) {
            Some(IrType::TObject)
        } else if name == &Name::from_components(["String"]) {
            Some(IrType::Object)
        } else {
            None
        };
        return Ok(ty.map(CallbackResult::Value));
    }
    if let ExprNode::App { f, a } = result.node()
        && matches!(a.node(), ExprNode::Const { name, levels } if name == argument && levels.is_empty())
        && let ExprNode::Const { name, levels } = f.node()
        && let Some(fln_env::constants::ConstantInfo::Induct(family)) = env.find(name)
        && family.num_params == 1
        && family.base.level_params.len() == levels.len()
    {
        return Ok(
            CompilerData::from_uniform_sum(family, |n| env.find(n), &mut charge)?
                .map(|data| CallbackResult::Value(data.carrier().clone())),
        );
    }
    if CompilerData::is_boxed_reader_state(result, |n| env.find(n), &mut charge)? {
        return Ok(Some(CallbackResult::ReaderState));
    }
    Ok(None)
}

impl SourceLayouts {
    /// A generated projection has no code entry of its own. Inline exactly
    /// the application to the sole receiver, including its eta contraction.
    /// The field is borrowed from the record, so retain it before the boxed
    /// adapter releases the receiver.
    pub(super) fn record_projection(
        &self,
        definition: &DefinitionVal,
        ty: &Expr,
        meter: &mut Budget,
    ) -> Result<Option<IrModule>> {
        if self.record_fields.is_empty() || !definition.base.level_params.is_empty() {
            return Ok(None);
        }
        meter.charge(10)?;
        let ExprNode::ForallE { binder_type, .. } = ty.node() else {
            return Ok(None);
        };
        let term = source_without_metadata(&definition.value, meter)?;
        let head = match term.node() {
            ExprNode::Lam { body, .. } => {
                let ExprNode::App { f, a } = source_without_metadata(body, meter)?.node() else {
                    return Ok(None);
                };
                if !matches!(
                    source_without_metadata(a, meter)?.node(),
                    ExprNode::BVar { idx: 0 }
                ) {
                    return Ok(None);
                }
                source_without_metadata(f, meter)?
            }
            _ => term,
        };
        let ExprNode::Const { name, levels } = head.node() else {
            return Ok(None);
        };
        let Some((receiver, index, result)) = self.record_fields.get(name) else {
            return Ok(None);
        };
        if !levels.is_empty()
            || !matches!(source_without_metadata(binder_type, meter)?.node(),
                ExprNode::Const { name, levels } if levels.is_empty() && name == receiver)
        {
            return Ok(None);
        }
        let entry = IrDecl::Function {
            name: definition.base.name.clone(),
            params: vec![IrParam {
                x: 1,
                ty: IrType::Object,
                borrow: true,
            }],
            result: result.clone(),
            body: IrBody {
                stmts: vec![
                    IrStmt::VDecl {
                        x: 2,
                        ty: result.clone(),
                        expr: IrExpr::Proj { i: *index, x: 1 },
                    },
                    retain(2),
                ],
                terminal: Box::new(IrTerminal::Ret(IrArg::Var(2))),
            },
            sorry_dep: None,
        };
        let mut module = IrModule::default();
        module.decls.push(boxed_wrapper(&entry, meter)?);
        module.decls.push(entry);
        module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
        validate_module(&module, meter)?;
        Ok(Some(module))
    }
}

/// Match the pin's projection of a known constructor. The cached value must
/// be a direct copy of a parameter, and every stored field must be a copy
/// (the same condition required to export the inlinable constructor body).
/// The caller still prepares the whole expression before emitting either
/// public entry, including every dependency used by the checked constructor.
pub(super) fn projected_parameter(
    value: &fln_core::expr::Expr,
    arity: usize,
    runtime: &crate::runtime_imports::RuntimeEnvironment,
    execution: crate::EngineExecutionLimits,
    meter: &mut Budget,
) -> Result<Option<usize>> {
    let mut body = value;
    for _ in 0..arity {
        meter.charge(1)?;
        let ExprNode::Lam { body: inner, .. } = source_without_metadata(body, meter)?.node() else {
            return Ok(None);
        };
        body = inner;
    }
    let ExprNode::App { f, a } = source_without_metadata(body, meter)?.node() else {
        return Ok(None);
    };
    let ExprNode::Const {
        name: getter,
        levels,
    } = source_without_metadata(f, meter)?.node()
    else {
        return Ok(None);
    };
    if !levels.is_empty() {
        return Ok(None);
    }
    let mut head = source_without_metadata(a, meter)?;
    let mut args = Vec::new();
    while let ExprNode::App { f, a } = head.node() {
        meter.charge(1)?;
        args.try_reserve(1).map_err(|_| CompileError::Allocation)?;
        args.push(a);
        head = source_without_metadata(f, meter)?;
    }
    let ExprNode::Const { name, levels } = head.node() else {
        return Ok(None);
    };
    if !levels.is_empty() {
        return Ok(None);
    }
    let mut ingress = execution.ingress;
    ingress.max_nodes = ingress
        .max_nodes
        .min(usize::try_from(meter.0).unwrap_or(usize::MAX));
    let preparation = crate::runtime::Preparation::new(&runtime.environment, ingress)
        .with_kernel_budget(execution.kernel)
        .with_runtime_initializers(&runtime.runtime_initializers);
    let (projected, work) = preparation
        .projected_cache_slot(getter, name, a)
        .map_err(SourceUses::ingress_error)?;
    meter.charge(work)?;
    let Some((model, index, slot)) = projected else {
        return Ok(None);
    };
    let ctor = &model.constructors[index];
    if args.len() != ctor.num_fields as usize {
        return Ok(None);
    }
    meter.charge(model.overrides.len())?;
    let Some(definition) = model
        .overrides
        .iter()
        .find(|d| d.base.name == ctor.override_)
    else {
        return Ok(None);
    };
    let Some(PureCompilerSignature::CachedConstructor { arguments, .. }) = constructor_body(
        &model,
        ctor,
        definition,
        model.fields.len() + args.len(),
        |n| meter.charge(n),
    )?
    else {
        return Ok(None);
    };
    // The application spine was collected in reverse order.
    args.reverse();
    let Some(arg) = arguments.get(slot).and_then(|i| args.get(*i)) else {
        return Ok(None);
    };
    let ExprNode::BVar { idx } = source_without_metadata(arg, meter)?.node() else {
        return Ok(None);
    };
    Ok(arity.checked_sub(*idx as usize + 1))
}

/// Metadata emission and reduced-arity inference must agree about which
/// constructors inline and which parameter supplies each physical slot.
pub(crate) fn constructor_body<E>(
    model: &ComputedFamily,
    ctor: &ComputedConstructor,
    definition: &DefinitionVal,
    stored: usize,
    mut charge: impl FnMut(usize) -> std::result::Result<(), E>,
) -> std::result::Result<Option<PureCompilerSignature>, E> {
    fn strip<'a, E>(
        mut expr: &'a Expr,
        charge: &mut impl FnMut(usize) -> std::result::Result<(), E>,
    ) -> std::result::Result<&'a Expr, E> {
        while let ExprNode::MData { expr: inner, .. } = expr.node() {
            charge(1)?;
            expr = inner;
        }
        Ok(expr)
    }
    let mut expression = &definition.value;
    let mut param_types = Vec::new();
    for _ in 0..ctor.num_fields {
        charge(1)?;
        let ExprNode::Lam {
            binder_type, body, ..
        } = strip(expression, &mut charge)?.node()
        else {
            return Ok(None);
        };
        let ExprNode::Const { name, levels } = strip(binder_type, &mut charge)?.node() else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        // Replay decodes the public and private worlds separately. Fresh
        // constant nodes keep the serialized DAG identical in both.
        param_types.push(Expr::const_(name.clone(), vec![]));
        expression = body;
    }
    // A regenerated override casts a fully applied physical constructor.
    let ExprNode::App { a, .. } = strip(expression, &mut charge)?.node() else {
        return Ok(None);
    };
    expression = a;
    charge(stored)?;
    let mut arguments = Vec::with_capacity(stored);
    for _ in 0..stored {
        let ExprNode::App { f, a } = strip(expression, &mut charge)?.node() else {
            return Ok(None);
        };
        let ExprNode::BVar { idx } = strip(a, &mut charge)?.node() else {
            return Ok(None);
        };
        let Some(index) = param_types.len().checked_sub(*idx as usize + 1) else {
            return Ok(None);
        };
        arguments.push(index);
        expression = f;
    }
    if !matches!(strip(expression, &mut charge)?.node(),
        ExprNode::Const { name, levels } if name == &ctor.implementation && levels.is_empty())
    {
        return Ok(None);
    }
    arguments.reverse();
    Ok(Some(PureCompilerSignature::CachedConstructor {
        family: model.family.clone(),
        constructor: ctor.implementation.clone(),
        param_types,
        arguments,
    }))
}

/// Following inlining, both entries return the same borrowed parameter.
/// Retain it for the caller before the boxed wrapper releases its operands.
pub(super) fn emit_projection(
    source: SourceSignature,
    index: usize,
    meter: &mut Budget,
) -> Result<IrModule> {
    meter.charge(source.params.len().saturating_add(8))?;
    let selected = source
        .params
        .get(index)
        .cloned()
        .ok_or_else(|| invariant("computed projection parameter"))?;
    if selected.ty != source.result
        || source.params.iter().any(|p| match p.ty {
            IrType::Object | IrType::TObject => !p.borrow,
            IrType::UInt8 => p.borrow,
            _ => true,
        })
    {
        return Err(unsupported("computed projection calling convention"));
    }
    let mut module = IrModule::default();
    // A unary identity has no unused parameters to drop.
    let reduced = (source.params.len() > 1).then(|| {
        (
            Name::str(source.name.clone(), "_redArg"),
            vec![IrParam {
                x: 1,
                ..selected.clone()
            }],
            1,
        )
    });
    for (name, params, x) in
        std::iter::once((source.name, source.params, selected.x)).chain(reduced)
    {
        let entry = IrDecl::Function {
            name,
            params,
            result: source.result.clone(),
            body: IrBody {
                stmts: if selected.borrow {
                    vec![IrStmt::Inc {
                        x,
                        n: 1,
                        checked: selected.ty == IrType::TObject,
                        persistent: false,
                    }]
                } else {
                    Vec::new()
                },
                terminal: Box::new(IrTerminal::Ret(IrArg::Var(x))),
            },
            sorry_dep: None,
        };
        module.decls.push(boxed_wrapper(&entry, meter)?);
        module.decls.push(entry);
    }
    module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    Ok(module)
}

pub(crate) struct Entry<'a> {
    pub owner: Name,
    pub header: &'a CompilerSignature,
    pub logical: &'a CompilerData,
    pub physical: &'a CompilerData,
    pub model: &'a ComputedFamily,
    pub word_cache: bool,
}

/// A tag and an arity do not identify a word. Check the pre-erasure
/// bindings as well, before allowing the IR emitter to project through a
/// record in that slot. The regenerated augmented and implementation
/// constructors are the only two names with this representation.
pub(super) fn validate_word_slots(
    model: &ComputedFamily,
    bindings: &[fln_comp::ingress::ConstructorBinding],
    meter: &mut Budget,
) -> Result<()> {
    meter.charge(bindings.len())?;
    for binding in bindings {
        let Some(ctor) = model.constructors.get(usize::from(binding.tag)) else {
            continue;
        };
        if ctor.cached
            && binding.fields.len() == model.fields.len() + ctor.num_fields as usize
            && binding.name != ctor.implementation
            && binding.name != Name::str(ctor.logical.clone(), "_fln_runtime_computed")
        {
            return Err(unsupported("conflicting computed word constructor layouts"));
        }
    }
    Ok(())
}

pub(super) fn pack_name(owner: &Name) -> Name {
    Name::str(owner.clone(), "toUInt64")
}

pub(super) fn unpack_name(owner: &Name) -> Name {
    Name::str(owner.clone(), "ofUInt64")
}

/// The private record adapters use the one-argument Golem rows. The pin
/// defines those names in Init.Data.UInt.BasicAux, after the Prelude. Call
/// the Prelude entries with the same native symbols and ownership instead.
/// The bounded input comes from the checked Fin payload. Its proof slot is
/// erased in IR and is never an additional native argument.
pub(super) fn word_call(
    function: Name,
    mut args: Vec<IrArg>,
    meter: &mut Budget,
) -> Result<IrExpr> {
    let (source, target, proof) = if function == Name::from_components(["UInt64", "ofNat"]) {
        ("extern:UInt64.ofNat", "extern:UInt64.ofNatLT", true)
    } else if function == Name::from_components(["UInt64", "toNat"]) {
        ("extern:UInt64.toNat", "extern:UInt64.toBitVec", false)
    } else {
        return Ok(IrExpr::Fap { function, args });
    };
    let rows = fln_vm::extern_table_generated::EXTERN_ROWS;
    meter.charge(rows.len().saturating_mul(2))?;
    let row = |id: &str| {
        rows.iter()
            .find(|r| r.id == id)
            .ok_or_else(|| invariant("missing word adapter row"))
    };
    let from = row(source)?;
    let to = row(target)?;
    if args.len() != 1
        || to.module != "Init.Prelude"
        || to.arity != 1 + u32::from(proof)
        || to.symbol != from.symbol
        || to.ownership != from.ownership
        || to.effect != "pure"
        || to.entry_class != "standard"
        || to.entry_scope != "all"
    {
        return Err(unsupported("computed word adapter contract"));
    }
    if proof {
        args.try_reserve(1).map_err(|_| CompileError::Allocation)?;
        args.push(IrArg::Erased);
    }
    Ok(IrExpr::Fap {
        function: Name::from_components(to.name.split('.')),
        args,
    })
}

/// The private program uses UInt64 (BitVec (Fin n proof)). Keep those
/// records private. Packed objects and the exported getter use the scalar
/// directly. Both conversions use the existing generated native contracts.
pub(super) fn word_adapters(
    constructors: &InternalConstructors,
    declarations: &mut Vec<IrDecl>,
    meter: &mut Budget,
) -> Result<()> {
    meter.charge(24)?;
    declarations
        .try_reserve(2)
        .map_err(|_| CompileError::Allocation)?;
    let entry = |name, ty, borrow, result, stmts, x| IrDecl::Function {
        name,
        params: vec![IrParam { x: 1, ty, borrow }],
        result,
        body: IrBody {
            stmts,
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(x))),
        },
        sorry_dep: None,
    };
    let mut pack = Vec::with_capacity(4);
    for x in 2..=4 {
        pack.push(IrStmt::VDecl {
            x,
            ty: IrType::TObject,
            expr: IrExpr::Proj { i: 0, x: x - 1 },
        });
    }
    pack.push(IrStmt::VDecl {
        x: 5,
        ty: IrType::UInt64,
        expr: word_call(
            native_name("extern:UInt64.ofNat")?,
            vec![IrArg::Var(4)],
            meter,
        )?,
    });
    declarations.push(entry(
        pack_name(&constructors.type_name),
        IrType::TObject,
        true,
        IrType::UInt64,
        pack,
        5,
    ));

    // A nullary constructor can be exported without ever touching a word.
    // Without its private record declarations there is no projection to
    // convert. A dangling helper call is rejected by IR validation.
    if !constructors.layouts.contains_key(&(0, 1)) || !constructors.layouts.contains_key(&(0, 2)) {
        return Ok(());
    }
    let mut unpack = vec![
        IrStmt::VDecl {
            x: 2,
            ty: IrType::TObject,
            expr: word_call(
                native_name("extern:UInt64.toNat")?,
                vec![IrArg::Var(1)],
                meter,
            )?,
        },
        IrStmt::VDecl {
            x: 3,
            ty: IrType::Tagged,
            expr: IrExpr::Lit(IrLit::Num(IrNat::Small(0))),
        },
    ];
    for (x, fields, args) in [
        (4, 2, vec![IrArg::Var(2), IrArg::Var(3)]),
        (5, 1, vec![IrArg::Var(4)]),
        (6, 1, vec![IrArg::Var(5)]),
    ] {
        let tag = constructors.tag(0, fields)?;
        if constructors.packed.contains_key(&tag) {
            return Err(unsupported("conflicting private word record layout"));
        }
        unpack.push(IrStmt::VDecl {
            x,
            ty: IrType::Object,
            expr: IrExpr::Ctor {
                info: constructors.info(tag, fields),
                args,
            },
        });
    }
    declarations.push(entry(
        unpack_name(&constructors.type_name),
        IrType::UInt64,
        false,
        IrType::Object,
        unpack,
        6,
    ));
    Ok(())
}

impl Entry<'_> {
    pub(crate) fn compile(
        self,
        aliases: &SourceAliases<'_>,
        options: &fln_core::options::KVMap,
        execution: crate::EngineExecutionLimits,
        limits: CompileLimits,
    ) -> std::result::Result<Outcome<IrModule>, DefinitionCompileError> {
        let mut meter = Budget(limits.max_work);
        if self.owner == self.model.cases_on {
            let module = self.cases(&mut meter).map_err(DefinitionCompileError::Ir)?;
            validate_module(&module, &meter).map_err(DefinitionCompileError::Ir)?;
            return Ok(Outcome::Complete(module));
        }
        let (alias, mut export) = self
            .wrapper(aliases.engine.environment(), &mut meter)
            .map_err(DefinitionCompileError::Ir)?;
        export.word_family = self.word_cache.then(|| self.model.family.clone());
        compile_alias(aliases, alias, export, options, execution, limits, meter)
    }

    fn wrapper(
        &self,
        environment: &crate::Environment,
        meter: &mut Budget,
    ) -> Result<(DefinitionVal, SourceExport)> {
        let base = environment
            .find(&self.owner)
            .ok_or_else(|| unsupported("missing computed-field owner"))?
            .constant_val();
        let mut ty = &base.type_;
        let mut telescope = Vec::new();
        loop {
            meter.charge(1)?;
            let ExprNode::ForallE {
                binder_name,
                binder_type,
                binder_info,
                body,
            } = source_without_metadata(ty, meter)?.node()
            else {
                break;
            };
            telescope
                .try_reserve(1)
                .map_err(|_| CompileError::Allocation)?;
            telescope.push((binder_name.clone(), binder_type.clone(), *binder_info));
            ty = body;
        }
        if !base.level_params.is_empty() || telescope.len() != self.header.params.len() {
            return Err(unsupported("computed-field executable telescope"));
        }
        let alias = DefinitionVal {
            base: base.clone(),
            value: eta_expand(&self.owner, telescope, meter)?,
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Safe,
            all: Vec::new(),
        };
        let mut constructor_fields = Vec::new();
        reserve_source_layout(self.logical, &mut constructor_fields, meter)?;
        let signature = SourceSignature {
            name: self.header.name.clone(),
            params: self.header.params.clone(),
            result: self.header.result.clone(),
            inferred_borrowing: true,
            reduced: None,
            constructor_fields,
        };
        Ok((
            alias,
            SourceExport {
                signature,
                word_family: None,
                constructors: Vec::new(),
                projection: None,
                result_layout: None,
            },
        ))
    }

    /// The motive is erased. Each nonempty minor consumes the original
    /// constructor arguments in source order. The computed prefix contributes
    /// to object indexes and packed byte offsets, never to the minor arity.
    fn cases(&self, meter: &mut Budget) -> Result<IrModule> {
        let params = &self.header.params;
        meter.charge(params.len())?;
        let [motive, major, minors @ ..] = params.as_slice() else {
            return Err(unsupported("computed casesOn signature"));
        };
        if motive.ty != IrType::Erased
            || &major.ty != self.physical.carrier()
            || self.header.result != IrType::TObject
            || minors.len() != self.physical.constructors().len()
            || minors.len() != self.model.constructors.len()
        {
            return Err(unsupported("computed casesOn carriers"));
        }
        let mut next = params.len() as u64 + 1;
        let mut alts = Vec::new();
        alts.try_reserve_exact(minors.len())
            .map_err(|_| CompileError::Allocation)?;
        for (index, (name, fields)) in self.physical.constructors().enumerate() {
            meter.charge(minors.len().saturating_add(fields.len().saturating_mul(3)))?;
            let ctor = &self.model.constructors[index];
            let prefix = if ctor.cached {
                self.model.fields.len()
            } else {
                0
            };
            let minor = &minors[index];
            if name != &ctor.implementation
                || fields.len().checked_sub(prefix) != Some(ctor.num_fields as usize)
                || minor.borrow != (ctor.num_fields == 0)
            {
                return Err(unsupported("computed casesOn minor"));
            }
            let packed = PackedConstructor::from_fields(fields, meter)?;
            let (size, ssize) = packed.as_ref().map_or((fields.len() as u64, 0), |p| {
                (u64::from(p.objects), u64::from(p.bytes))
            });
            let mut stmts = Vec::new();
            let mut args = Vec::new();
            for (i, ty) in fields.iter().enumerate().skip(prefix) {
                let x = next;
                next += 1;
                let position = packed.as_ref().map(|p| &p.fields[i]);
                let arg = if let Some(ConstructorField::Bool(offset)) = position {
                    stmts.push(IrStmt::VDecl {
                        x,
                        ty: IrType::UInt8,
                        expr: IrExpr::SProj {
                            n: size,
                            offset: u64::from(*offset),
                            x: major.x,
                        },
                    });
                    let boxed = next;
                    next += 1;
                    stmts.push(IrStmt::VDecl {
                        x: boxed,
                        ty: IrType::Tagged,
                        expr: IrExpr::Box {
                            ty: IrType::UInt8,
                            x,
                        },
                    });
                    boxed
                } else {
                    let slot = match position {
                        Some(ConstructorField::Object(slot)) => u64::from(*slot),
                        Some(ConstructorField::Word(_)) => {
                            return Err(unsupported("computed word minor"));
                        }
                        _ => i as u64,
                    };
                    stmts.push(IrStmt::VDecl {
                        x,
                        ty: ty.clone(),
                        expr: IrExpr::Proj {
                            i: slot,
                            x: major.x,
                        },
                    });
                    stmts.push(retain(x));
                    x
                };
                args.push(IrArg::Var(arg));
            }
            // All projections are owned before we release a consuming major.
            // Release only unselected owned closures. Constant alternatives
            // are borrowed even in the selected branch.
            for param in &params[1..] {
                if !param.borrow && param.x != minor.x {
                    stmts.push(IrStmt::Dec {
                        x: param.x,
                        n: 1,
                        checked: true,
                        persistent: false,
                    });
                }
            }
            let result = if args.is_empty() {
                stmts.push(retain(minor.x));
                minor.x
            } else {
                let x = next;
                next += 1;
                stmts.push(IrStmt::VDecl {
                    x,
                    ty: IrType::TObject,
                    expr: IrExpr::Ap { x: minor.x, args },
                });
                x
            };
            alts.push(IrAlt::Ctor {
                info: IrCtorInfo {
                    name: name.clone(),
                    cidx: index as u64,
                    size,
                    usize: 0,
                    ssize,
                },
                body: IrBody {
                    stmts,
                    terminal: Box::new(IrTerminal::Ret(IrArg::Var(result))),
                },
            });
        }
        let entry = IrDecl::Function {
            name: self.header.name.clone(),
            params: params.clone(),
            result: self.header.result.clone(),
            body: IrBody {
                stmts: Vec::new(),
                terminal: Box::new(IrTerminal::Case {
                    type_name: self.model.implementation.clone(),
                    x: major.x,
                    x_type: major.ty.clone(),
                    alts,
                }),
            },
            sorry_dep: None,
        };
        let mut module = IrModule::default();
        if requires_source_boxed(params, &self.header.result, true) {
            module.decls.push(boxed_wrapper(&entry, meter)?);
        }
        module.decls.push(entry);
        Ok(module)
    }
}

fn retain(x: u64) -> IrStmt {
    IrStmt::Inc {
        x,
        n: 1,
        checked: true,
        persistent: false,
    }
}
