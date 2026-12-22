//! Dual-seat offline consensus (`fln-kernel` K1 + `fln-checker`) for `fln-wasm`
//! (plan §16.4b, bead `fln-rc1218-bridge-program-gtxv.41`).
//!
//! Pure `#![forbid(unsafe_code)]`, 100% `wasm32-wasip1`-clean, ZERO dependency
//! on `fln-olean`, `fln-rt`, or `fln-unsafe-*`. Decoded `ConstantEntry` rows
//! from `fln-checker`'s WASM-clean `.olean` decoder are checked independently
//! by BOTH:
//!   - **Seat A (`EngineSeat::K1Kernel`)**: `fln_kernel::check` over an
//!     independent `fln_env::Environment`, and
//!   - **Seat B (`EngineSeat::IndependentChecker`)**: `fln_checker::admit`
//!     over an independent `fln_checker::environment::ConstantEnvironment`.
//!
//! Both seats are reconciled through [`crate::package::reconcile_two_seat_verdicts`]:
//! any contradiction halts with [`ConsensusVerdict::DisagreementHalt`] and
//! `accepted == false`.

use std::collections::{BTreeMap, BTreeSet};

use fln_checker::environment::{
    ConstantEntry, ConstantKind, ConstantSafety, DefinitionSafety as CheckerDefSafety,
    QuotientKind as CheckerQuotKind, ReducibilityHint as CheckerHint,
};
use fln_checker::wire::{
    BinderStyle, ExprNode, LevelId, LevelNode, MetadataValue, WireExpr, WireName,
};
use fln_core::expr::{BinderInfo, Expr, FVarId, Literal, MVarId, NatLit};
use fln_core::level::{LMVarId, Level};
use fln_core::name::Name;
use fln_core::options::{DataValue, KVMap};
use fln_core::outcome::Outcome;
use fln_env::constants::{
    AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
    InductiveVal, OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints,
    TheoremVal,
};
use fln_env::environment::{DeclarationBudget, DeclarationCommitted, Environment};
use fln_env::pmap::CollisionBudget;
use fln_kernel::capability::{Published, admit};
use fln_kernel::council::{Council, CouncilOutcome, convene};
use fln_kernel::verdict::Budget as K1Budget;
use fln_kernel::{Declaration, InductiveBlock};

use crate::declaration_plan::{PlanError, UnitKind, plan_declarations};
use crate::package::{ConsensusVerdict, reconcile_two_seat_verdicts};
use crate::{
    CapsuleError, DecodedModule, Verdict, VerificationBudget, check_module_closure,
    decode_flnpack_capsule, decode_module_parts, wire_name_to_core,
};

// ---------------------------------------------------------------------------
// WireExpr / ConstantEntry -> fln-core / fln-env / fln-kernel translation
// ---------------------------------------------------------------------------

fn convert_levels(nodes: &[LevelNode]) -> Result<Vec<Level>, String> {
    let mut out = Vec::with_capacity(nodes.len());
    for node in nodes {
        let lvl = match node {
            LevelNode::Zero => Level::zero(),
            LevelNode::Succ(child) => {
                let inner = out
                    .get(child.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds level succ child".to_owned())?;
                Level::succ(inner).map_err(|e| format!("level succ too deep: {e:?}"))?
            }
            LevelNode::Max(a, b) => {
                let la = out
                    .get(a.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds level max lhs".to_owned())?;
                let lb = out
                    .get(b.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds level max rhs".to_owned())?;
                Level::max(la, lb).map_err(|e| format!("level max too deep: {e:?}"))?
            }
            LevelNode::IMax(a, b) => {
                let la = out
                    .get(a.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds level imax lhs".to_owned())?;
                let lb = out
                    .get(b.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds level imax rhs".to_owned())?;
                Level::imax(la, lb).map_err(|e| format!("level imax too deep: {e:?}"))?
            }
            LevelNode::Parameter(name) => Level::param(wire_name_to_core(name)),
            LevelNode::Meta(name) => Level::mvar(LMVarId(wire_name_to_core(name))),
        };
        out.push(lvl);
    }
    Ok(out)
}

fn convert_binder_info(style: BinderStyle) -> BinderInfo {
    match style {
        BinderStyle::Default => BinderInfo::Default,
        BinderStyle::Implicit => BinderInfo::Implicit,
        BinderStyle::StrictImplicit => BinderInfo::StrictImplicit,
        BinderStyle::InstanceImplicit => BinderInfo::InstImplicit,
    }
}

fn convert_wire_expr(wire: &WireExpr) -> Result<Expr, String> {
    let levels = convert_levels(wire.levels())?;
    let get_level = |id: LevelId| -> Result<Level, String> {
        levels
            .get(id.index())
            .cloned()
            .ok_or_else(|| "out-of-bounds level reference in wire expr".to_owned())
    };
    let nodes = wire.nodes();
    let mut exprs: Vec<Expr> = Vec::with_capacity(nodes.len());
    for node in nodes {
        let e = match node {
            ExprNode::Bound { index } => {
                Expr::bvar(*index).map_err(|err| format!("bvar index overflow: {err:?}"))?
            }
            ExprNode::Free { name } => Expr::fvar(FVarId(wire_name_to_core(name))),
            ExprNode::Meta { name } => Expr::mvar(MVarId(wire_name_to_core(name))),
            ExprNode::Sort { level } => Expr::sort(get_level(*level)?),
            ExprNode::Constant { name, levels: ls } => {
                let mut conv = Vec::with_capacity(ls.as_slice().len());
                for &lid in ls.as_slice() {
                    conv.push(get_level(lid)?);
                }
                Expr::const_(wire_name_to_core(name), conv)
            }
            ExprNode::Apply { function, argument } => {
                let f = exprs
                    .get(function.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds app function".to_owned())?;
                let a = exprs
                    .get(argument.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds app argument".to_owned())?;
                Expr::app(f, a)
            }
            ExprNode::Lambda {
                binder_name,
                binder_type,
                body,
                style,
            } => {
                let ty = exprs
                    .get(binder_type.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds lambda type".to_owned())?;
                let bd = exprs
                    .get(body.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds lambda body".to_owned())?;
                Expr::lam(
                    wire_name_to_core(binder_name),
                    ty,
                    bd,
                    convert_binder_info(*style),
                )
            }
            ExprNode::Forall {
                binder_name,
                binder_type,
                body,
                style,
            } => {
                let ty = exprs
                    .get(binder_type.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds forall type".to_owned())?;
                let bd = exprs
                    .get(body.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds forall body".to_owned())?;
                Expr::forall_e(
                    wire_name_to_core(binder_name),
                    ty,
                    bd,
                    convert_binder_info(*style),
                )
            }
            ExprNode::Let {
                declaration_name,
                type_,
                value,
                body,
                non_dependent,
            } => {
                let ty = exprs
                    .get(type_.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds let type".to_owned())?;
                let val = exprs
                    .get(value.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds let value".to_owned())?;
                let bd = exprs
                    .get(body.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds let body".to_owned())?;
                Expr::let_e(
                    wire_name_to_core(declaration_name),
                    ty,
                    val,
                    bd,
                    *non_dependent,
                )
            }
            ExprNode::NatLiteral { limbs_le } => Expr::lit(Literal::Nat(NatLit::from_limbs_le(
                limbs_le.as_slice().to_vec(),
            ))),
            ExprNode::StringLiteral(s) => Expr::lit(Literal::Str(s.clone())),
            ExprNode::Metadata {
                entries,
                expression,
            } => {
                let mut kv = KVMap::new();
                for (k, v) in entries {
                    let dv = match v {
                        MetadataValue::Text(s) => DataValue::OfString(s.clone()),
                        MetadataValue::Bool(b) => DataValue::OfBool(*b),
                        MetadataValue::Name(n) => DataValue::OfName(wire_name_to_core(n)),
                        MetadataValue::Nat(n) => DataValue::OfNat(*n),
                        MetadataValue::Int(i) => DataValue::OfInt(*i),
                        MetadataValue::Syntax(s) => {
                            DataValue::OfSyntax(fln_core::options::SyntaxHandle(*s))
                        }
                    };
                    kv.insert(wire_name_to_core(k), dv);
                }
                let inner = exprs
                    .get(expression.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds mdata inner".to_owned())?;
                Expr::mdata(kv, inner)
            }
            ExprNode::Projection {
                structure_name,
                index,
                expression,
            } => {
                let inner = exprs
                    .get(expression.index())
                    .cloned()
                    .ok_or_else(|| "out-of-bounds proj inner".to_owned())?;
                Expr::proj(wire_name_to_core(structure_name), *index, inner)
            }
        };
        exprs.push(e);
    }
    exprs
        .get(wire.root().index())
        .cloned()
        .ok_or_else(|| "out-of-bounds wire expr root".to_owned())
}

fn convert_names(names: &[WireName]) -> Vec<Name> {
    names.iter().map(wire_name_to_core).collect()
}

fn convert_hint(h: CheckerHint) -> ReducibilityHints {
    match h {
        CheckerHint::Opaque => ReducibilityHints::Opaque,
        CheckerHint::Abbrev => ReducibilityHints::Abbrev,
        CheckerHint::Regular(n) => ReducibilityHints::Regular(n),
    }
}

fn convert_def_safety(s: CheckerDefSafety) -> DefinitionSafety {
    match s {
        CheckerDefSafety::Unsafe => DefinitionSafety::Unsafe,
        CheckerDefSafety::Safe => DefinitionSafety::Safe,
        CheckerDefSafety::Partial => DefinitionSafety::Partial,
    }
}

fn convert_quot_kind(k: CheckerQuotKind) -> QuotKind {
    match k {
        CheckerQuotKind::Type => QuotKind::Type,
        CheckerQuotKind::Constructor => QuotKind::Ctor,
        CheckerQuotKind::Lift => QuotKind::Lift,
        CheckerQuotKind::Induction => QuotKind::Ind,
    }
}

fn entry_to_constant_val(entry: &ConstantEntry) -> Result<ConstantVal, String> {
    let decl = entry.declaration();
    Ok(ConstantVal {
        name: wire_name_to_core(entry.name()),
        level_params: convert_names(decl.level_parameters()),
        type_: convert_wire_expr(decl.type_())?,
    })
}

fn entry_to_constant_info(entry: &ConstantEntry) -> Result<ConstantInfo, String> {
    let decl = entry.declaration();
    let base = entry_to_constant_val(entry)?;
    let is_unsafe = decl.safety() == ConstantSafety::Unsafe;
    match decl.kind() {
        ConstantKind::Axiom => Ok(ConstantInfo::Axiom(AxiomVal { base, is_unsafe })),
        ConstantKind::Definition => {
            let body = decl
                .definition_body()
                .ok_or_else(|| "definition missing body".to_owned())?;
            Ok(ConstantInfo::Defn(DefinitionVal {
                base,
                value: convert_wire_expr(body.value())?,
                hints: convert_hint(body.hint()),
                safety: convert_def_safety(body.safety()),
                all: convert_names(body.mutual()),
            }))
        }
        ConstantKind::Theorem => {
            let val = decl
                .body_value()
                .ok_or_else(|| "theorem missing proof body".to_owned())?;
            let all = decl
                .body_mutual()
                .map(convert_names)
                .unwrap_or_else(|| vec![base.name.clone()]);
            Ok(ConstantInfo::Thm(TheoremVal {
                base,
                value: convert_wire_expr(val)?,
                all,
            }))
        }
        ConstantKind::Opaque => {
            let val = decl
                .body_value()
                .ok_or_else(|| "opaque missing value body".to_owned())?;
            let all = decl
                .body_mutual()
                .map(convert_names)
                .unwrap_or_else(|| vec![base.name.clone()]);
            Ok(ConstantInfo::Opaque(OpaqueVal {
                base,
                value: convert_wire_expr(val)?,
                is_unsafe,
                all,
            }))
        }
        ConstantKind::Inductive => {
            let meta = decl
                .inductive_metadata()
                .ok_or_else(|| "inductive missing metadata".to_owned())?;
            Ok(ConstantInfo::Induct(InductiveVal {
                base,
                num_params: meta.num_parameters(),
                num_indices: meta.num_indices(),
                all: convert_names(meta.mutual()),
                ctors: convert_names(meta.constructors()),
                num_nested: meta.num_nested(),
                is_rec: meta.is_recursive(),
                is_unsafe,
                is_reflexive: meta.is_reflexive(),
            }))
        }
        ConstantKind::Constructor => {
            let meta = decl
                .constructor_metadata()
                .ok_or_else(|| "constructor missing metadata".to_owned())?;
            Ok(ConstantInfo::Ctor(ConstructorVal {
                base,
                induct: wire_name_to_core(meta.inductive()),
                cidx: meta.index(),
                num_params: meta.num_parameters(),
                num_fields: meta.num_fields(),
                is_unsafe,
            }))
        }
        ConstantKind::Recursor => {
            let meta = decl
                .recursor_metadata()
                .ok_or_else(|| "recursor missing metadata".to_owned())?;
            let mut rules = Vec::with_capacity(meta.rules().len());
            for r in meta.rules() {
                rules.push(RecursorRule {
                    ctor: wire_name_to_core(r.constructor()),
                    nfields: r.num_fields(),
                    rhs: convert_wire_expr(r.rhs())?,
                });
            }
            Ok(ConstantInfo::Rec(RecursorVal {
                base,
                all: convert_names(meta.mutual()),
                num_params: meta.num_parameters(),
                num_indices: meta.num_indices(),
                num_motives: meta.num_motives(),
                num_minors: meta.num_minors(),
                rules,
                k: meta.k(),
                is_unsafe,
            }))
        }
        ConstantKind::Quotient => {
            let kind = decl
                .quotient_kind()
                .ok_or_else(|| "quotient missing kind".to_owned())?;
            Ok(ConstantInfo::Quot(QuotVal {
                base,
                kind: convert_quot_kind(kind),
            }))
        }
    }
}

fn k1_budget_for_wasm(budget: VerificationBudget) -> K1Budget {
    // WASM default stacks are ~1 MiB; derive a stack-safe K1 budget and narrow
    // steps to the caller's verification budget.
    let stack_bytes = if cfg!(target_arch = "wasm32") {
        512 * 1024
    } else {
        2 * 1024 * 1024
    };
    let derived = K1Budget::for_stack_bytes(stack_bytes);
    derived.narrowed(budget.max_steps, derived.depth)
}

fn check_constant_stream_k1(
    entries: &[ConstantEntry],
    budget: VerificationBudget,
    env: &mut Environment,
    already_verified: u32,
) -> Verdict {
    if (entries.len() as u64).saturating_add(u64::from(already_verified))
        > u64::from(budget.max_declarations)
    {
        return Verdict::Inconclusive {
            verified_so_far: already_verified,
            reason: format!(
                "k1 seat: declaration count {} exceeds budget {}",
                entries.len(),
                budget.max_declarations
            ),
        };
    }

    // Plan declaration grouping & dependency order using the same atomic unit
    // planner against an empty checker snapshot (tracking already-admitted names
    // in `env` directly).
    let plan = match plan_declarations(
        entries,
        &fln_checker::environment::ConstantEnvironment::empty(),
        budget.max_steps,
    ) {
        Ok(p) => p,
        Err(PlanError::Rejected(name)) => {
            return Verdict::Rejected {
                first_rejection: wire_name_to_core(&name),
                rejection_count: 1,
            };
        }
        Err(PlanError::Inconclusive(reason)) => {
            return Verdict::Inconclusive {
                verified_so_far: already_verified,
                reason: format!("k1 seat planner: {reason}"),
            };
        }
    };

    let k1_budget = k1_budget_for_wasm(budget);
    let mut verified = already_verified;

    for index in plan.order {
        let unit = &plan.units[index];
        let lead = &entries[unit.members[0]];
        let lead_name = wire_name_to_core(lead.name());
        if env.find(&lead_name).is_some() {
            verified = verified.saturating_add(unit.members.len() as u32);
            continue;
        }

        let mut infos = Vec::with_capacity(unit.members.len());
        for &m_idx in &unit.members {
            match entry_to_constant_info(&entries[m_idx]) {
                Ok(info) => infos.push(info),
                Err(reason) => {
                    return Verdict::Inconclusive {
                        verified_so_far: verified,
                        reason: format!("k1 seat wire conversion failed: {reason}"),
                    };
                }
            }
        }

        let decl = match unit.kind {
            UnitKind::Single => match infos.first().cloned() {
                Some(ConstantInfo::Axiom(v)) => Declaration::Axiom(v),
                Some(ConstantInfo::Defn(v)) => Declaration::Defn(v),
                Some(ConstantInfo::Thm(v)) => Declaration::Thm(v),
                Some(ConstantInfo::Opaque(v)) => Declaration::Opaque(v),
                _ => {
                    return Verdict::Rejected {
                        first_rejection: lead_name,
                        rejection_count: 1,
                    };
                }
            },
            UnitKind::Mutual => {
                let mut defs = Vec::with_capacity(infos.len());
                for info in &infos {
                    match info {
                        ConstantInfo::Defn(d) => defs.push(d.clone()),
                        _ => {
                            return Verdict::Rejected {
                                first_rejection: lead_name,
                                rejection_count: 1,
                            };
                        }
                    }
                }
                Declaration::Mutual(defs)
            }
            UnitKind::Inductive => {
                let mut types = Vec::new();
                let mut ctors = Vec::new();
                let mut recursors = Vec::new();
                for info in &infos {
                    match info {
                        ConstantInfo::Induct(v) => types.push(v.clone()),
                        ConstantInfo::Ctor(v) => ctors.push(v.clone()),
                        ConstantInfo::Rec(v) => recursors.push(v.clone()),
                        _ => {
                            return Verdict::Rejected {
                                first_rejection: lead_name,
                                rejection_count: 1,
                            };
                        }
                    }
                }
                Declaration::Inductive(InductiveBlock {
                    types,
                    ctors,
                    recursors,
                })
            }
            UnitKind::Quotient => {
                let mut quots = Vec::with_capacity(infos.len());
                for info in &infos {
                    match info {
                        ConstantInfo::Quot(v) => quots.push(v.clone()),
                        _ => {
                            return Verdict::Rejected {
                                first_rejection: lead_name,
                                rejection_count: 1,
                            };
                        }
                    }
                }
                Declaration::Quotient(quots)
            }
        };

        // Route admission strictly through K1's unforgeable CheckedDecl capability
        // (D6 / FL-INV-02; never calling Environment::add_decl directly).
        // Seat B (`fln-checker`) runs independently alongside this seat and both
        // verdicts are reconciled via `reconcile_two_seat_verdicts`.
        let next_env = match admit(env, decl, k1_budget) {
            Outcome::Complete(admitted) => match convene(&Council::nobody_was_asked(), admitted) {
                CouncilOutcome::Agreed(checked) => {
                    match checked.publish(
                        DeclarationBudget::UNBOUNDED,
                        CollisionBudget::UNBOUNDED,
                        None,
                    ) {
                        Outcome::Complete(Published::Committed(
                            DeclarationCommitted::Published(pub_res),
                        )) => pub_res.environment,
                        Outcome::Complete(Published::BlockCommitted(block)) => block.environment,
                        Outcome::Complete(
                            Published::DuplicateName { name }
                            | Published::Committed(DeclarationCommitted::DuplicateName { name }),
                        ) => {
                            return Verdict::Rejected {
                                first_rejection: name,
                                rejection_count: 1,
                            };
                        }
                        Outcome::Inconclusive(inc) => {
                            return Verdict::Inconclusive {
                                verified_so_far: verified,
                                reason: format!("k1 seat publish inconclusive: {inc:?}"),
                            };
                        }
                        Outcome::InternalFault(fault) => {
                            return Verdict::Inconclusive {
                                verified_so_far: verified,
                                reason: format!("k1 seat publish fault: {fault:?}"),
                            };
                        }
                    }
                }
                CouncilOutcome::KernelRejected { .. } | CouncilOutcome::Halted(_) => {
                    return Verdict::Rejected {
                        first_rejection: lead_name,
                        rejection_count: 1,
                    };
                }
            },
            Outcome::Inconclusive(inc) => {
                return Verdict::Inconclusive {
                    verified_so_far: verified,
                    reason: format!("k1 seat inconclusive: {inc:?}"),
                };
            }
            Outcome::InternalFault(fault) => {
                return Verdict::Inconclusive {
                    verified_so_far: verified,
                    reason: format!("k1 seat internal fault: {fault:?}"),
                };
            }
        };
        *env = next_env;
        verified = verified.saturating_add(unit.members.len() as u32);
    }

    Verdict::Accepted {
        declarations: verified,
    }
}

fn check_module_closure_k1(modules: &[DecodedModule], budget: VerificationBudget) -> Verdict {
    let by_name: BTreeMap<_, _> = modules
        .iter()
        .enumerate()
        .map(|(index, module)| (&module.name, index))
        .collect();
    let mut dependencies = Vec::with_capacity(modules.len());
    let mut dependants = vec![Vec::new(); modules.len()];
    let mut pending = Vec::with_capacity(modules.len());
    let mut ready = BTreeSet::new();
    for (index, module) in modules.iter().enumerate() {
        let mut imports = BTreeSet::new();
        for name in &module.imports {
            let Some(&dep) = by_name.get(name) else {
                return Verdict::Malformed(CapsuleError::ModuleGraph(format!(
                    "{} imports missing module {}",
                    module.name.to_display_string(),
                    name.to_display_string()
                )));
            };
            if imports.insert(dep) {
                dependants[dep].push(index);
            }
        }
        pending.push(imports.len());
        if imports.is_empty() {
            ready.insert(index);
        }
        dependencies.push(imports);
    }
    let mut order = Vec::with_capacity(modules.len());
    while let Some(index) = ready.pop_first() {
        order.push(index);
        for &dependent in &dependants[index] {
            pending[dependent] -= 1;
            if pending[dependent] == 0 {
                ready.insert(dependent);
            }
        }
    }
    if order.len() != modules.len() {
        return Verdict::Malformed(CapsuleError::ModuleGraph("import cycle".to_owned()));
    }

    let mut env = Environment::new();
    let mut verified = 0u32;
    for index in order {
        match check_constant_stream_k1(&modules[index].constants, budget, &mut env, verified) {
            Verdict::Accepted { declarations } => verified = declarations,
            other => return other,
        }
    }
    Verdict::Accepted {
        declarations: verified,
    }
}

/// Verify a sealed `.flnpack` capsule offline with **two independent seats**:
/// `fln-kernel` (Seat A / K1) AND `fln-checker` (Seat B / IndependentChecker).
///
/// Any disagreement between K1 and `fln-checker` halts fail-closed with
/// [`ConsensusVerdict::DisagreementHalt`] (`accepted == false`, `halt == true`).
pub fn verify_flnpack_capsule_dual_seat(
    bytes: &[u8],
    budget: VerificationBudget,
) -> ConsensusVerdict {
    let capsule = match decode_flnpack_capsule(bytes, budget) {
        Ok(c) => c,
        Err(verdict) => return reconcile_two_seat_verdicts(Some(&verdict), Some(&verdict)),
    };
    let k1_verdict = check_module_closure_k1(&capsule.modules, budget);
    let checker_verdict = check_module_closure(&capsule.modules, budget);
    reconcile_two_seat_verdicts(Some(&k1_verdict), Some(&checker_verdict))
}

/// Verify a standalone `.olean` part chain offline with **two independent seats**:
/// `fln-kernel` (Seat A / K1) AND `fln-checker` (Seat B / IndependentChecker).
pub fn verify_olean_parts_dual_seat(
    parts: &[&[u8]],
    budget: VerificationBudget,
) -> ConsensusVerdict {
    let total_bytes: u64 = parts
        .iter()
        .fold(0u64, |acc, part| acc.saturating_add(part.len() as u64));
    if total_bytes > budget.max_payload_bytes {
        let v = Verdict::Inconclusive {
            verified_so_far: 0,
            reason: format!(
                "olean input size {total_bytes} exceeds byte budget {}",
                budget.max_payload_bytes
            ),
        };
        return reconcile_two_seat_verdicts(Some(&v), Some(&v));
    }
    let max_objects = budget.max_payload_bytes.max(65_536);
    let reading = match decode_module_parts(parts, max_objects) {
        Ok(r) => r,
        Err(v) => return reconcile_two_seat_verdicts(Some(&v), Some(&v)),
    };
    if let Some(import) = reading.imports.first() {
        let v = Verdict::Malformed(CapsuleError::ModuleGraph(format!(
            "standalone artifact requires import {}",
            wire_name_to_core(&import.module).to_display_string()
        )));
        return reconcile_two_seat_verdicts(Some(&v), Some(&v));
    }
    let mut env = Environment::new();
    let k1_verdict = check_constant_stream_k1(&reading.constants, budget, &mut env, 0);
    let checker_verdict = crate::verify_olean_parts(parts, budget);
    reconcile_two_seat_verdicts(Some(&k1_verdict), Some(&checker_verdict))
}

/// Dual-seat `.flnpack` verification rendered as deterministic
/// `fln.wasm-judge-consensus/1` JSON.
pub fn verify_flnpack_capsule_dual_seat_json(
    archive_bytes: &[u8],
    budget: VerificationBudget,
) -> String {
    verify_flnpack_capsule_dual_seat(archive_bytes, budget).to_json()
}

/// Dual-seat `.olean` part-chain verification rendered as deterministic
/// `fln.wasm-judge-consensus/1` JSON.
pub fn verify_olean_parts_dual_seat_json(parts: &[&[u8]], budget: VerificationBudget) -> String {
    verify_olean_parts_dual_seat(parts, budget).to_json()
}
