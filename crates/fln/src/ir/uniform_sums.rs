//! Compiler entries for uniform type-parameter sums. The source constructors
//! all use the same boxed layout at every instantiation. No erased argument
//! can influence a case or a projection.
use super::*;
use fln_env::constants::{ConstantInfo, DefinitionSafety, InductiveVal};
use std::collections::BTreeMap;

fn object(x: u64) -> IrParam {
    IrParam {
        x,
        borrow: false,
        ty: IrType::TObject,
    }
}

fn function(name: Name, params: Vec<IrParam>, body: IrBody) -> IrDecl {
    IrDecl::Function {
        name,
        params,
        result: IrType::TObject,
        body,
        sorry_dep: None,
    }
}

fn tail_call(name: Name, params: Vec<IrParam>, target: &Name, args: Vec<IrArg>) -> IrDecl {
    let x = params.len() as u64 + 1;
    function(
        name,
        params,
        IrBody {
            stmts: vec![IrStmt::VDecl {
                x,
                ty: IrType::TObject,
                expr: IrExpr::Fap {
                    function: target.clone(),
                    args,
                },
            }],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(x))),
        },
    )
}

fn dispatch(
    layout: &CompilerData,
    meter: &mut Budget,
    mut branch: impl FnMut(u64, u64) -> Result<IrBody>,
) -> Result<IrBody> {
    let mut alts = Vec::new();
    alts.try_reserve_exact(layout.constructors().len())
        .map_err(|_| CompileError::Allocation)?;
    for (index, (name, fields)) in layout.constructors().enumerate() {
        meter.charge(3 + fields.len() * 3)?;
        let cidx = index as u64;
        let size = fields.len() as u64;
        alts.push(IrAlt::Ctor {
            info: IrCtorInfo {
                name: name.clone(),
                cidx,
                size,
                usize: 0,
                ssize: 0,
            },
            body: branch(cidx, size)?,
        });
    }
    Ok(IrBody {
        stmts: Vec::new(),
        terminal: Box::new(IrTerminal::Case {
            type_name: Name::from_components(["tobj"]),
            x: 1,
            x_type: IrType::TObject,
            alts,
        }),
    })
}

/// Only after the runtime has proved the logical ctorIdx replacement.
/// Both callers borrow the discriminant and never read a payload.
pub(super) fn index(
    name: &Name,
    family: &Name,
    erased: &[bool],
    environment: &crate::Environment,
    meter: &mut Budget,
) -> Result<Option<IrModule>> {
    let Some(ConstantInfo::Induct(inductive)) = environment.find(family) else {
        return Ok(None);
    };
    let Some((false, parameters)) = erased.split_last() else {
        return Ok(None);
    };
    if parameters.len() != inductive.num_params as usize || !parameters.iter().all(|p| *p) {
        return Ok(None);
    }
    let Some(layout) = CompilerData::from_uniform_sum(
        inductive,
        |name| environment.find(name),
        |work| meter.charge(work),
    )?
    else {
        return Ok(None);
    };
    meter.charge(erased.len())?;
    let borrowed = |x| IrParam {
        borrow: true,
        ..object(x)
    };
    let reduced_name = Name::str(name.clone(), "_redArg");
    let body = dispatch(&layout, meter, |tag, _| {
        Ok(IrBody {
            stmts: vec![IrStmt::VDecl {
                x: 2 + tag,
                ty: IrType::Tagged,
                expr: IrExpr::Lit(IrLit::Num(IrNat::Small(tag))),
            }],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(2 + tag))),
        })
    })?;
    let reduced = function(reduced_name.clone(), vec![borrowed(1)], body);
    let major = erased.len() as u64;
    let mut params = Vec::new();
    params
        .try_reserve_exact(erased.len())
        .map_err(|_| CompileError::Allocation)?;
    params.extend((1..major).map(|x| IrParam {
        ty: IrType::Erased,
        ..object(x)
    }));
    params.push(borrowed(major));
    let full = tail_call(name.clone(), params, &reduced_name, vec![IrArg::Var(major)]);
    let mut module = IrModule {
        decls: vec![
            boxed_wrapper(&reduced, meter)?,
            reduced,
            boxed_wrapper(&full, meter)?,
            full,
        ],
        ..IrModule::default()
    };
    module.decls.sort_by(|a, b| a.name().quick_cmp(b.name()));
    validate_module(&module, meter)?;
    Ok(Some(module))
}

// The major is owned. A nullary tag has no allocation and its alternative
// is already the result. Otherwise retain each field before releasing its
// parent, then transfer the field owners to the supplied alternative.
fn eliminate(next: &mut u64, fields: u64) -> Result<IrBody> {
    let mut stmts = Vec::new();
    let mut result = 2;
    if fields != 0 {
        let mut args = Vec::new();
        args.try_reserve_exact(fields as usize)
            .map_err(|_| CompileError::Allocation)?;
        stmts
            .try_reserve_exact(fields as usize * 2 + 2)
            .map_err(|_| CompileError::Allocation)?;
        for i in 0..fields {
            let x = *next;
            *next += 1;
            stmts.push(IrStmt::VDecl {
                x,
                ty: IrType::TObject,
                expr: IrExpr::Proj { i, x: 1 },
            });
            stmts.push(IrStmt::Inc {
                x,
                n: 1,
                checked: true,
                persistent: false,
            });
            args.push(IrArg::Var(x));
        }
        stmts.push(IrStmt::Dec {
            x: 1,
            n: 1,
            checked: false,
            persistent: false,
        });
        result = *next;
        *next += 1;
        stmts.push(IrStmt::VDecl {
            x: result,
            ty: IrType::TObject,
            expr: IrExpr::Ap { x: 2, args },
        });
    }
    Ok(IrBody {
        stmts,
        terminal: Box::new(IrTerminal::Ret(IrArg::Var(result))),
    })
}

/// Reconstruct the whole group before scheduling any entry. In particular
/// an auxiliary tag or a suffix on an ordinary declaration is insufficient.
pub(crate) fn eliminators(
    family: &InductiveVal,
    env: &crate::Environment,
    eligible: impl Fn(&Name) -> bool,
    max_work: u64,
) -> Result<BTreeMap<Name, IrModule>> {
    use fln_elab::inductive::auxiliaries::{
        AuxiliaryError, cases_on_declaration, ctor_elim_declarations,
    };
    use fln_elab::records::RecordBudget;

    let owner = &family.base.name;
    let general = Name::str(owner.clone(), "ctorElim");
    if family.num_params == 0 || !eligible(&general) {
        return Ok(BTreeMap::new());
    }
    let mut meter = Budget(max_work);
    let Some(layout) =
        CompilerData::from_uniform_sum(family, |n| env.find(n), |w| meter.charge(w))?
    else {
        return Ok(BTreeMap::new());
    };
    let Some(ConstantInfo::Rec(rec)) = env.find(&Name::str(owner.clone(), "rec")) else {
        return Err(unsupported("uniform sum recursor"));
    };
    let constructors = layout
        .constructors()
        .map(|(name, _)| match env.find(name) {
            Some(ConstantInfo::Ctor(c)) => Ok(c.clone()),
            _ => Err(unsupported("uniform sum constructor")),
        })
        .collect::<Result<Vec<_>>>()?;
    let budget = RecordBudget::default();
    // Two bounded generators and two comparisons of their results.
    meter.charge(budget.max_nodes * 4)?;
    let failure = |e| match e {
        AuxiliaryError::ResourceLimit => CompileError::Limit,
        _ => unsupported("uniform sum eliminator reconstruction"),
    };
    let cases =
        cases_on_declaration(family, rec, std::slice::from_ref(family), budget).map_err(failure)?;
    let generated = ctor_elim_declarations(family, &constructors, &cases, budget, |n| env.find(n))
        .map_err(failure)?
        .ok_or_else(|| unsupported("uniform sum eliminator family"))?;
    let canonical = |d: &fln_env::constants::DefinitionVal| {
        d.safety == DefinitionSafety::Safe
            && matches!(env.find(&d.base.name), Some(ConstantInfo::Defn(actual)) if actual == d)
    };
    if !canonical(&cases)
        || !canonical(&generated.ctor_elim_type)
        || !std::iter::once(&generated.ctor_elim)
            .chain(&generated.constructor_elims)
            .all(|d| eligible(&d.base.name) && canonical(d))
    {
        return Err(unsupported("noncanonical uniform sum eliminators"));
    }

    let target = Name::str(general.clone(), "_redArg");
    let mut next = 3;
    let body = dispatch(&layout, &mut meter, |_, size| eliminate(&mut next, size))?;
    let mut dispatch_body = Some(body);
    let mut entries = BTreeMap::new();
    let mut complete = IrModule::default();
    for d in std::iter::once(&generated.ctor_elim).chain(&generated.constructor_elims) {
        let name = &d.base.name;
        let shared = name == &general;
        // Parameters and motive erase. Only the general form has a borrowed
        // Nat index. Both forms then take the major, proof and alternative.
        let major = u64::from(family.num_params) + 2 + u64::from(shared);
        meter.charge(major as usize + 8)?;
        let mut params: Vec<_> = (1..=major + 2)
            .map(|x| IrParam {
                ty: IrType::Erased,
                ..object(x)
            })
            .collect();
        if shared {
            params[major as usize - 2] = IrParam {
                borrow: true,
                ..object(major - 1)
            };
        }
        params[major as usize - 1] = object(major);
        params[major as usize + 1] = object(major + 2);
        let full = tail_call(
            name.clone(),
            params,
            &target,
            vec![IrArg::Var(major), IrArg::Var(major + 2)],
        );
        let reduced_params = vec![object(1), object(2)];
        let reduced = if let Some(body) = dispatch_body.take() {
            function(target.clone(), reduced_params, body)
        } else {
            tail_call(
                Name::str(name.clone(), "_redArg"),
                reduced_params,
                &target,
                vec![IrArg::Var(1), IrArg::Var(2)],
            )
        };
        let mut decls = vec![reduced];
        if shared || major + 2 > fln_rt::abi::CLOSURE_MAX_ARGS as u64 {
            decls.push(boxed_wrapper(&full, &mut meter)?);
        }
        decls.push(full);
        complete.decls.extend_from_slice(&decls);
        entries.insert(
            name.clone(),
            IrModule {
                decls,
                ..IrModule::default()
            },
        );
    }
    validate_module(&complete, &meter)?;
    Ok(entries)
}
