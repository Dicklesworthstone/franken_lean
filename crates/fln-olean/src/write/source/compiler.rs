//! Compiled interfaces in the pin's logical module companions.
//!
//! `LCNF/PhaseExt.lean::impureSigExt` stores monomorphic signatures, while
//! `IR/CompilerM.lean::declMapExt` stores opaque headers for ordinary compiled
//! declarations, exact extern bindings and extern boxed adapters, and complete
//! executable bodies for the selected meta closure.
//! Both maps are binary-searched in `Name.quickLt` order.
use super::*;
use crate::ir::{IrBody, IrDecl, IrExpr, IrExternEntry, IrParam, IrStmt, IrTerminal, IrType};
use crate::ir_format as ir;

mod data;
pub use data::CompilerData;

/// The base phase can still have a dependent result where the mono phase
/// sees a plain identity. Never publish a specialized body in the base phase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PureCompilerSignature {
    /// A closed opaque declaration needed in both pure phases.
    Opaque { type_: Expr, param_types: Vec<Expr> },
    /// A checked single-field constructor erased to its Nat argument.
    /// Only the mono phase has type `Nat → Nat`.
    NatIdentity { binder: Name },
    /// The physical constructor takes only references to the source
    /// parameters, in the given order (possibly with repetitions).
    CachedConstructor {
        family: Name,
        constructor: Name,
        param_types: Vec<Expr>,
        arguments: Vec<usize>,
    },
    /// Physical constructors, their closed parameter types and the literal
    /// or Boolean result for each constructor with no cache.
    CachedProjection {
        family: Name,
        result: Name,
        slot: usize,
        branches: Vec<(Name, Vec<Name>, Option<Expr>)>,
    },
}

/// A compiled, monomorphic interface. The caller owns its relationship to the
/// checked source and executable IR. `safe = false` conservatively withholds the
/// compiler's termination assumption; setting it requires separate provenance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompilerSignature {
    pub name: Name,
    pub params: Vec<IrParam>,
    pub result: IrType,
    pub safe: bool,
    /// Exact extern interface or its generated boxed adapter. Ordinary source
    /// functions keep `None`, which emits an opaque header without their body.
    pub declaration: Option<IrDecl>,
    /// Additional pure phase information for downstream Lean compilation.
    pub pure_signature: Option<PureCompilerSignature>,
}

impl CompilerSignature {
    /// Preserve the exact arity, borrowing policy, and carriers of native IR.
    /// This copies an interface without admitting or executing the declaration.
    pub fn from_ir(declaration: &IrDecl, safe: bool) -> Self {
        let (name, params, result) = match declaration {
            IrDecl::Function {
                name,
                params,
                result,
                ..
            }
            | IrDecl::Extern {
                name,
                params,
                result,
                ..
            } => (name, params, result),
        };
        Self {
            name: name.clone(),
            params: params.clone(),
            result: result.clone(),
            safe,
            declaration: matches!(declaration, IrDecl::Extern { .. }).then(|| declaration.clone()),
            pure_signature: None,
        }
    }

    /// Retain the pin's eager boxed adapter together with its extern owner.
    /// The writer checks the exact signature and matching extern parent before
    /// accepting a body; this constructor does not grant execution authority.
    pub fn from_extern_ir(declaration: &IrDecl, safe: bool) -> Self {
        let mut signature = Self::from_ir(declaration, safe);
        if matches!(declaration, IrDecl::Function { .. }) {
            signature.declaration = Some(declaration.clone());
        }
        signature
    }

    fn matches_ir(&self, declaration: &IrDecl) -> bool {
        let (name, params, result) = match declaration {
            IrDecl::Extern {
                name,
                params,
                result,
                ..
            }
            | IrDecl::Function {
                name,
                params,
                result,
                ..
            } => (name, params, result),
        };
        name == &self.name && params == &self.params && result == &self.result
    }
}

/// `LCNF/Types.lean::ImpureType`: these names are unqualified, including the
/// compiler's synthetic `obj`/`tobj` types and root `lcErased`/`lcVoid` names.
fn carrier(ty: &IrType) -> WResult<(&'static str, u8)> {
    Ok(match ty {
        IrType::Float => ("Float", ir::IR_TYPE_FLOAT),
        IrType::Float32 => ("Float32", ir::IR_TYPE_FLOAT32),
        IrType::UInt8 => ("UInt8", ir::IR_TYPE_UINT8),
        IrType::UInt16 => ("UInt16", ir::IR_TYPE_UINT16),
        IrType::UInt32 => ("UInt32", ir::IR_TYPE_UINT32),
        IrType::UInt64 => ("UInt64", ir::IR_TYPE_UINT64),
        IrType::USize => ("USize", ir::IR_TYPE_USIZE),
        IrType::Erased => ("lcErased", ir::IR_TYPE_ERASED),
        IrType::Object => ("obj", ir::IR_TYPE_OBJECT),
        IrType::TObject => ("tobj", ir::IR_TYPE_TOBJECT),
        IrType::Tagged => ("tagged", ir::IR_TYPE_TAGGED),
        IrType::Void => ("lcVoid", ir::IR_TYPE_VOID),
        IrType::Struct { .. } | IrType::Union { .. } => {
            return Err(WriteError::Unsupported {
                what: "aggregate LCNF compiler signature carrier",
            });
        }
    })
}

fn charge_validation_work(work: &mut u64, amount: usize) -> WResult<()> {
    let limit = crate::ir::write::IrWriteLimits::default().max_nodes;
    *work = (*work).saturating_add(u64::try_from(amount).unwrap_or(u64::MAX));
    if *work > limit {
        return Err(WriteError::Budget {
            resource: WriteResource::IrNodes,
            limit,
            attempted: *work,
        });
    }
    Ok(())
}

fn slots(count: usize) -> Vec<Obj> {
    (0..count).map(|_| Obj::mk_nat(0)).collect()
}

impl Encoder {
    fn mono_id(&mut self, id: u64) -> WResult<Obj> {
        self.name(&Name::num(Name::anonymous(), id))
    }

    fn mono_param(&mut self, id: u64, binder: &Name, ty: &Expr) -> WResult<Obj> {
        let mut fields = slots(ir::LCNF_PARAM_POINTERS);
        fields[ir::LCNF_PARAM_FVAR_ID] = self.mono_id(id)?;
        fields[ir::LCNF_PARAM_BINDER_NAME] = self.name(binder)?;
        fields[ir::LCNF_PARAM_TYPE] = self.expression(ty)?;
        self.ctor(0, fields, &[0; ir::LCNF_PARAM_SCALAR_BYTES])
    }

    fn mono_return(&mut self, id: u64) -> WResult<Obj> {
        let mut fields = slots(ir::LCNF_CODE_RETURN_POINTERS);
        fields[ir::LCNF_CODE_RETURN_FVAR_ID] = self.mono_id(id)?;
        self.ctor(ir::LCNF_CODE_RETURN, fields, &[])
    }

    fn mono_constant(&mut self, name: &Name, args: Vec<Obj>) -> WResult<Obj> {
        let mut fields = slots(ir::LCNF_LET_VALUE_CONST_POINTERS);
        fields[ir::LCNF_LET_VALUE_CONST_DECL_NAME] = self.name(name)?;
        fields[ir::LCNF_LET_VALUE_CONST_US] = Obj::mk_nat(0);
        fields[ir::LCNF_LET_VALUE_CONST_ARGS] = self.array(args)?;
        self.ctor(ir::LCNF_LET_VALUE_CONST, fields, &[])
    }

    fn mono_let_return(&mut self, id: u64, ty: &Expr, value: Obj) -> WResult<Obj> {
        let mut decl = slots(ir::LCNF_LET_DECL_POINTERS);
        decl[ir::LCNF_LET_DECL_FVAR_ID] = self.mono_id(id)?;
        decl[ir::LCNF_LET_DECL_BINDER_NAME] = self.name(&Name::from_components(["x"]))?;
        decl[ir::LCNF_LET_DECL_TYPE] = self.expression(ty)?;
        decl[ir::LCNF_LET_DECL_VALUE] = value;
        let mut fields = slots(ir::LCNF_CODE_LET_POINTERS);
        fields[ir::LCNF_CODE_LET_DECL] = self.ctor(0, decl, &[])?;
        fields[ir::LCNF_CODE_LET_K] = self.mono_return(id)?;
        self.ctor(ir::LCNF_CODE_LET, fields, &[])
    }

    fn mono_default(&mut self, result: &Name, value: &Expr) -> WResult<Obj> {
        let invalid = WriteError::Contract {
            what: "computed projection default disagrees with result type",
        };
        let literal = match value.node() {
            ExprNode::Const { name, levels }
                if levels.is_empty()
                    && result == &Name::from_components(["Bool"])
                    && name.parent() == *result
                    && matches!(name.leaf_view(), LeafView::Str("true" | "false")) =>
            {
                return self.mono_constant(name, vec![]);
            }
            ExprNode::Lit {
                literal: Literal::Nat(n),
            } if result == &Name::from_components(["Nat"]) => {
                let mut fields = slots(ir::LCNF_LIT_VALUE_NAT_POINTERS);
                fields[ir::LCNF_LIT_VALUE_NAT_VAL] = self.nat(n)?;
                self.ctor(ir::LCNF_LIT_VALUE_NAT, fields, &[])?
            }
            ExprNode::Lit {
                literal: Literal::Nat(n),
            } if result == &Name::from_components(["UInt64"]) => {
                let bytes: [u8; ir::LCNF_LIT_VALUE_UINT64_SCALAR_BYTES] =
                    n.to_u64().ok_or(invalid)?.to_le_bytes();
                self.ctor(ir::LCNF_LIT_VALUE_UINT64, vec![], &bytes)?
            }
            ExprNode::Lit {
                literal: Literal::Str(s),
            } if result == &Name::from_components(["String"]) => {
                let mut fields = slots(ir::LCNF_LIT_VALUE_STR_POINTERS);
                fields[ir::LCNF_LIT_VALUE_STR_VAL] = self.string(s)?;
                self.ctor(ir::LCNF_LIT_VALUE_STR, fields, &[])?
            }
            _ => return Err(invalid),
        };
        let mut fields = slots(ir::LCNF_LET_VALUE_LIT_POINTERS);
        fields[ir::LCNF_LET_VALUE_LIT_VALUE] = literal;
        self.ctor(ir::LCNF_LET_VALUE_LIT, fields, &[])
    }

    fn mono_projection(
        &mut self,
        family: &Name,
        result: &Name,
        slot: usize,
        branches: &[(Name, Vec<Name>, Option<Expr>)],
    ) -> WResult<Obj> {
        self.source_array_bound(branches.len())?;
        let mut alts = Vec::with_capacity(branches.len());
        let ty = Expr::const_(result.clone(), vec![]);
        let binder = Name::from_components(["x"]);
        // Parameter 1 is the discriminant. Keep IDs unique across all arms.
        let mut next = 2;
        for (ctor, types, default) in branches {
            self.source_array_bound(types.len())?;
            let mut params = Vec::with_capacity(types.len());
            let code = match default {
                Some(value) if types.is_empty() => {
                    let value = self.mono_default(result, value)?;
                    next += 1;
                    self.mono_let_return(next - 1, &ty, value)?
                }
                None if types.get(slot) == Some(result) => {
                    let selected = next + slot as u64;
                    for field in types {
                        let field = Expr::const_(field.clone(), vec![]);
                        params.push(self.mono_param(next, &binder, &field)?);
                        next += 1;
                    }
                    self.mono_return(selected)?
                }
                _ => {
                    return Err(WriteError::Contract {
                        what: "computed projection does not select a matching cache slot",
                    });
                }
            };
            let mut alt = slots(ir::LCNF_ALT_ALT_POINTERS);
            alt[ir::LCNF_ALT_ALT_CTOR_NAME] = self.name(ctor)?;
            alt[ir::LCNF_ALT_ALT_PARAMS] = self.array(params)?;
            alt[ir::LCNF_ALT_ALT_CODE] = code;
            alts.push(self.ctor(ir::LCNF_ALT_ALT, alt, &[])?);
        }
        let mut cases = slots(ir::LCNF_CASES_MK_POINTERS);
        cases[ir::LCNF_CASES_MK_TYPE_NAME] = self.name(&Name::str(family.clone(), "_impl"))?;
        cases[ir::LCNF_CASES_MK_RESULT_TYPE] = self.expression(&ty)?;
        cases[ir::LCNF_CASES_MK_DISCR] = self.mono_id(1)?;
        cases[ir::LCNF_CASES_MK_ALTS] = self.array(alts)?;
        let mut fields = slots(ir::LCNF_CODE_CASES_POINTERS);
        fields[ir::LCNF_CODE_CASES_CASES] = self.ctor(ir::LCNF_CASES_MK, cases, &[])?;
        self.ctor(ir::LCNF_CODE_CASES, fields, &[])
    }

    fn compiler_type(&mut self, ty: &IrType) -> WResult<Obj> {
        let (name, _) = carrier(ty)?;
        let expression = self
            .compiler_types
            .entry(name)
            .or_insert_with(|| Expr::const_(Name::from_components([name]), Vec::new()))
            .clone();
        self.expression(&expression)
    }

    fn compiler_extension(&mut self, key: &str, entries: Vec<Obj>) -> WResult<Obj> {
        let name = self.name(&Name::from_components(key.split('.')))?;
        let entries = self.array(entries)?;
        self.ctor(0, vec![name, entries], &[])
    }

    // The retained source extern adapters have one straight-line call path.
    // Validate this profile before duplicate-payload equality, so equality can
    // never recursively descend through nested bodies or aggregate IR types.
    // General selected meta bodies continue through the iterative IR writer.
    fn extern_adapter_body(&self, body: &IrBody, work: &mut u64) -> WResult<()> {
        self.source_array_bound(body.stmts.len())?;
        charge_validation_work(work, body.stmts.len())?;
        for statement in &body.stmts {
            match statement {
                IrStmt::VDecl { ty, expr, .. } => {
                    carrier(ty)?;
                    match expr {
                        IrExpr::Box { ty, .. } => {
                            carrier(ty)?;
                        }
                        IrExpr::Ctor { args, .. }
                        | IrExpr::Reuse { args, .. }
                        | IrExpr::Fap { args, .. }
                        | IrExpr::Pap { args, .. }
                        | IrExpr::Ap { args, .. } => charge_validation_work(work, args.len())?,
                        IrExpr::Lit(crate::ir::IrLit::Str(text)) => {
                            charge_validation_work(work, text.len())?;
                        }
                        IrExpr::Lit(crate::ir::IrLit::Num(crate::ir::IrNat::Big(limbs))) => {
                            charge_validation_work(work, limbs.len())?;
                        }
                        _ => {}
                    }
                }
                IrStmt::SSet { ty, .. } => {
                    carrier(ty)?;
                }
                IrStmt::JDecl { .. } => {
                    return Err(WriteError::Unsupported {
                        what: "nested extern boxed adapter body",
                    });
                }
                _ => {}
            }
        }
        match body.terminal.as_ref() {
            IrTerminal::Case { .. } => {
                return Err(WriteError::Unsupported {
                    what: "nested extern boxed adapter body",
                });
            }
            IrTerminal::Jmp { args, .. } => charge_validation_work(work, args.len())?,
            _ => {}
        }
        Ok(())
    }

    pub(super) fn compiler_blocks(
        &mut self,
        rows: &[CompilerSignature],
        meta_ir: &[IrDecl],
    ) -> WResult<Vec<Obj>> {
        // The Signature/Param layouts below are independently visible in the
        // pin's stage0/stdlib/Lean/Compiler/LCNF/Basic.c default constructors.
        // A repin must audit them instead of silently carrying field guesses.
        if format::PIN_COMMIT != "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" {
            return Err(WriteError::Unsupported {
                what: "LCNF compiler signatures have not been audited for this pin",
            });
        }
        self.source_array_bound(rows.len())?;
        let mut sorted: Vec<_> = rows.iter().collect();
        sorted.sort_by(|left, right| left.name.quick_cmp(&right.name));
        if sorted.iter().any(|row| row.name.is_anonymous())
            || sorted.windows(2).any(|pair| pair[0].name == pair[1].name)
        {
            return Err(WriteError::Contract {
                what: "anonymous or duplicate compiler signature",
            });
        }
        // Preserve selected meta code and runtime extern interfaces in one
        // declaration map. Each selected name must have one exact meaning.
        let mut embedded = std::collections::BTreeMap::new();
        let mut validation_work = 0u64;
        charge_validation_work(&mut validation_work, sorted.len())?;
        for row in &sorted {
            self.source_array_bound(row.params.len())?;
            charge_validation_work(&mut validation_work, row.params.len())?;
            carrier(&row.result)?;
            for parameter in &row.params {
                carrier(&parameter.ty)?;
            }
            if let Some(declaration) = &row.declaration {
                if !row.matches_ir(declaration) {
                    return Err(WriteError::Contract {
                        what: "retained IR declaration disagrees with compiler signature",
                    });
                }
                if let IrDecl::Extern { entries, .. } = declaration {
                    self.source_array_bound(entries.len())?;
                    charge_validation_work(&mut validation_work, entries.len())?;
                    for entry in entries {
                        match entry {
                            IrExternEntry::Standard { function, .. } => {
                                charge_validation_work(&mut validation_work, function.len())?;
                            }
                            IrExternEntry::Inline { pattern, .. } => {
                                charge_validation_work(&mut validation_work, pattern.len())?;
                            }
                            _ => {}
                        }
                    }
                }
                if let IrDecl::Function { body, .. } = declaration {
                    self.extern_adapter_body(body, &mut validation_work)?;
                    let parent = row.name.parent();
                    let owner = sorted
                        .binary_search_by(|owner| owner.name.quick_cmp(&parent))
                        .ok()
                        .map(|index| sorted[index]);
                    if !matches!(row.name.leaf_view(), LeafView::Str("_boxed"))
                        || !owner.is_some_and(|owner| {
                            matches!(owner.declaration.as_ref(), Some(IrDecl::Extern { .. }))
                                && !owner.params.is_empty()
                        })
                    {
                        return Err(WriteError::Contract {
                            what: "retained compiler body is not an extern boxed adapter",
                        });
                    }
                }
                embedded.insert(declaration.name(), declaration);
            }
        }
        self.source_array_bound(meta_ir.len())?;
        charge_validation_work(&mut validation_work, meta_ir.len())?;
        let mut meta = std::collections::BTreeSet::new();
        for declaration in meta_ir {
            if declaration.name().is_anonymous() || !meta.insert(declaration.name()) {
                return Err(WriteError::Contract {
                    what: "anonymous or duplicate embedded meta declaration",
                });
            }
            let Ok(index) = sorted.binary_search_by(|row| row.name.quick_cmp(declaration.name()))
            else {
                return Err(WriteError::Contract {
                    what: "embedded meta declaration lacks its compiler signature",
                });
            };
            let signature = sorted[index];
            if !signature.matches_ir(declaration) {
                return Err(WriteError::Contract {
                    what: "embedded meta declaration differs from its compiler signature",
                });
            }
            if let Some(previous) = embedded.insert(declaration.name(), declaration)
                && previous != declaration
            {
                return Err(WriteError::Contract {
                    what: "embedded meta declaration conflicts with retained extern IR",
                });
            }
        }
        let encoded = crate::ir::write::encode_declaration_objects(
            embedded.values().copied(),
            WriteBudget {
                max_objects: self.budget.max_objects - self.objects,
                max_bytes: self.budget.max_bytes - self.bytes,
            },
        )
        .map_err(|error| match error {
            WriteError::Budget {
                resource,
                limit,
                attempted,
            } => {
                let (limit, reserved) = match resource {
                    WriteResource::Objects => (self.budget.max_objects, self.objects),
                    WriteResource::Bytes => (self.budget.max_bytes, self.bytes),
                    WriteResource::IrNodes => (limit, 0),
                };
                WriteError::Budget {
                    resource,
                    limit,
                    attempted: attempted.saturating_add(reserved),
                }
            }
            error => error,
        })?;
        self.objects += encoded.objects;
        self.bytes += encoded.bytes;
        let mut ordered: Vec<_> = embedded.into_keys().collect();
        ordered.sort_by(|left, right| left.quick_cmp(right));
        let mut encoded_declarations: std::collections::BTreeMap<_, _> =
            ordered.into_iter().zip(encoded.declarations).collect();
        let mut signatures = Vec::with_capacity(sorted.len());
        let mut headers = Vec::with_capacity(sorted.len());
        let mut base_decls = Vec::new();
        let mut mono_decls = Vec::new();
        for row in sorted {
            self.source_array_bound(row.params.len())?;
            let mut ids = HashSet::new();
            let mut params = Vec::with_capacity(row.params.len());
            let mut ir_params = Vec::with_capacity(row.params.len());
            for param in &row.params {
                if param.x == 0 || !ids.insert(param.x) {
                    return Err(WriteError::Contract {
                        what: "zero or duplicate compiler parameter",
                    });
                }
                // FVarId's one-field wrapper is erased. Distinct raw Names are
                // sufficient here: impure carrier expressions have no fvars.
                let id = self.name(&Name::num(Name::anonymous(), param.x))?;
                let binder = self.name(&Name::from_components(["x"]))?;
                let type_ = self.compiler_type(&param.ty)?;
                let mut fields = (0..ir::LCNF_PARAM_POINTERS)
                    .map(|_| Obj::mk_nat(0))
                    .collect::<Vec<_>>();
                fields[ir::LCNF_PARAM_FVAR_ID] = id;
                fields[ir::LCNF_PARAM_BINDER_NAME] = binder;
                fields[ir::LCNF_PARAM_TYPE] = type_;
                let mut scalars = [0; ir::LCNF_PARAM_SCALAR_BYTES];
                scalars[ir::LCNF_PARAM_BORROW_SCALAR] = u8::from(param.borrow);
                params.push(self.ctor(0, fields, &scalars)?);

                if !encoded_declarations.contains_key(&row.name) {
                    let mut fields = (0..ir::PARAM_POINTERS)
                        .map(|_| Obj::mk_nat(0))
                        .collect::<Vec<_>>();
                    fields[ir::PARAM_X] = self.nat_u64(param.x)?;
                    fields[ir::PARAM_TY] = Obj::mk_nat(usize::from(carrier(&param.ty)?.1));
                    let mut scalars = [0; ir::PARAM_SCALAR_BYTES];
                    scalars[ir::PARAM_BORROW_SCALAR] = u8::from(param.borrow);
                    ir_params.push(self.ctor(0, fields, &scalars)?);
                }
            }
            let name = self.name(&row.name)?;
            if let Some(pure) = &row.pure_signature {
                let mono_type;
                let mono_param;
                let mut inline = false;
                let x = Name::from_components(["x"]);
                if matches!(
                    pure,
                    PureCompilerSignature::CachedConstructor { .. }
                        | PureCompilerSignature::CachedProjection { .. }
                ) && (row.declaration.is_some()
                    || meta.contains(&row.name)
                    || row
                        .params
                        .iter()
                        .enumerate()
                        .any(|(i, p)| p.x != i as u64 + 1))
                {
                    return Err(WriteError::Contract {
                        what: "computed mono body conflicts with compiler interface",
                    });
                }
                let (type_, param_types, binder, code) = match pure {
                    PureCompilerSignature::Opaque { type_, param_types } => (
                        type_,
                        param_types.as_slice(),
                        Name::from_components(["x"]),
                        None,
                    ),
                    PureCompilerSignature::NatIdentity { binder } => {
                        let [param] = row.params.as_slice() else {
                            return Err(WriteError::Contract {
                                what: "mono identity requires one parameter",
                            });
                        };
                        if !param.borrow
                            || param.ty != IrType::TObject
                            || row.result != IrType::TObject
                            || row.declaration.is_some()
                            || meta.contains(&row.name)
                        {
                            return Err(WriteError::Contract {
                                what: "mono identity disagrees with runtime interface",
                            });
                        }
                        mono_param = Expr::const_(Name::from_components(["Nat"]), vec![]);
                        mono_type = Expr::forall_e(
                            binder.clone(),
                            mono_param.clone(),
                            mono_param.clone(),
                            fln_core::expr::BinderInfo::Default,
                        );
                        (
                            &mono_type,
                            std::slice::from_ref(&mono_param),
                            binder.clone(),
                            Some(self.mono_return(param.x)?),
                        )
                    }
                    PureCompilerSignature::CachedConstructor {
                        family,
                        constructor,
                        param_types,
                        arguments,
                    } => {
                        self.source_array_bound(arguments.len())?;
                        if param_types.len() != row.params.len()
                            || arguments.len() < param_types.len()
                            || !matches!(row.result, IrType::TObject | IrType::Object)
                        {
                            return Err(WriteError::Contract {
                                what: "computed constructor interface mismatch",
                            });
                        }
                        let mut args = Vec::with_capacity(arguments.len());
                        for &index in arguments {
                            let param = row.params.get(index).ok_or(WriteError::Contract {
                                what: "computed constructor references an absent argument",
                            })?;
                            let mut fields = slots(ir::LCNF_ARG_FVAR_POINTERS);
                            fields[ir::LCNF_ARG_FVAR_FVAR_ID] = self.mono_id(param.x)?;
                            args.push(self.ctor(ir::LCNF_ARG_FVAR, fields, &[])?);
                        }
                        let value = self.mono_constant(constructor, args)?;
                        let ty = Expr::const_(Name::str(family.clone(), "_impl"), vec![]);
                        let code = self.mono_let_return(row.params.len() as u64 + 1, &ty, value)?;
                        mono_type = param_types.iter().rev().fold(
                            Expr::const_(family.clone(), vec![]),
                            |body, param| {
                                Expr::forall_e(
                                    x.clone(),
                                    param.clone(),
                                    body,
                                    fln_core::expr::BinderInfo::Default,
                                )
                            },
                        );
                        inline = param_types.is_empty();
                        (&mono_type, param_types.as_slice(), x, Some(code))
                    }
                    PureCompilerSignature::CachedProjection {
                        family,
                        result,
                        slot,
                        branches,
                    } => {
                        if branches.is_empty()
                            || !matches!(
                                row.params.as_slice(),
                                [IrParam {
                                    borrow: true,
                                    ty: IrType::TObject | IrType::Object,
                                    ..
                                }]
                            )
                        {
                            return Err(WriteError::Contract {
                                what: "computed projection requires one borrowed parameter",
                            });
                        }
                        let code = self.mono_projection(family, result, *slot, branches)?;
                        mono_param = Expr::const_(family.clone(), vec![]);
                        mono_type = Expr::forall_e(
                            x.clone(),
                            mono_param.clone(),
                            Expr::const_(result.clone(), vec![]),
                            fln_core::expr::BinderInfo::Default,
                        );
                        inline = true;
                        (&mono_type, std::slice::from_ref(&mono_param), x, Some(code))
                    }
                };
                if param_types.len() != row.params.len() {
                    return Err(WriteError::Contract {
                        what: "pure LCNF parameter count differs from compiler signature",
                    });
                }
                let is_closed = |expr: &Expr| {
                    !expr.has_fvar()
                        && !expr.has_loose_bvars()
                        && !expr.has_expr_mvar()
                        && !expr.has_level_mvar()
                        && !expr.has_level_param()
                };
                if !is_closed(type_) || param_types.iter().any(|ty| !is_closed(ty)) {
                    return Err(WriteError::Contract {
                        what: "pure LCNF compiler signature must be closed monomorphic",
                    });
                }
                let mut pure_params = Vec::with_capacity(param_types.len());
                for (param, param_type) in row.params.iter().zip(param_types) {
                    pure_params.push(self.mono_param(param.x, &binder, param_type)?);
                }
                let pure_type = self.expression(type_)?;
                let pure_params = self.array(pure_params)?;
                let mut sig_fields = (0..ir::LCNF_SIGNATURE_POINTERS)
                    .map(|_| Obj::mk_nat(0))
                    .collect::<Vec<_>>();
                sig_fields[ir::LCNF_SIGNATURE_NAME] = name.clone_ref();
                sig_fields[ir::LCNF_SIGNATURE_LEVEL_PARAMS] = Obj::mk_nat(0);
                sig_fields[ir::LCNF_SIGNATURE_TYPE] = pure_type;
                sig_fields[ir::LCNF_SIGNATURE_PARAMS] = pure_params;
                let mut sig_scalars = [0; ir::LCNF_SIGNATURE_SCALAR_BYTES];
                sig_scalars[ir::LCNF_SIGNATURE_SAFE_SCALAR] = u8::from(row.safe);
                let pure_sig = self.ctor(0, sig_fields, &sig_scalars)?;
                let emit_base = code.is_none();
                let decl_value = if let Some(code) = code {
                    let mut fields = (0..ir::LCNF_DECL_VALUE_CODE_POINTERS)
                        .map(|_| Obj::mk_nat(0))
                        .collect::<Vec<_>>();
                    fields[ir::LCNF_DECL_VALUE_CODE_CODE] = code;
                    self.ctor(ir::LCNF_DECL_VALUE_CODE, fields, &[])?
                } else {
                    let opaque_entries =
                        self.list(vec![Obj::mk_nat(usize::from(ir::EXTERN_ENTRY_OPAQUE))])?;
                    let mut fields = (0..ir::LCNF_DECL_VALUE_EXTERN_POINTERS)
                        .map(|_| Obj::mk_nat(0))
                        .collect::<Vec<_>>();
                    fields[ir::LCNF_DECL_VALUE_EXTERN_EXTERN_ATTR_DATA] = opaque_entries;
                    self.ctor(ir::LCNF_DECL_VALUE_EXTERN, fields, &[])?
                };
                let mut decl_fields = (0..ir::LCNF_DECL_POINTERS)
                    .map(|_| Obj::mk_nat(0))
                    .collect::<Vec<_>>();
                decl_fields[ir::LCNF_DECL_TO_SIGNATURE] = pure_sig;
                decl_fields[ir::LCNF_DECL_VALUE] = decl_value;
                if inline {
                    decl_fields[ir::LCNF_DECL_INLINE_ATTR_OPTION] =
                        self.ctor(1, vec![Obj::mk_nat(layout::INLINE_INLINE)], &[])?;
                }
                let decl_scalars = [0; ir::LCNF_DECL_SCALAR_BYTES];
                let decl = self.ctor(0, decl_fields, &decl_scalars)?;
                if emit_base {
                    base_decls.push(decl.clone_ref());
                }
                mono_decls.push(decl);
            }
            let type_ = self.compiler_type(&row.result)?;
            let params = self.array(params)?;
            // Signature: name, empty monomorphic level list, return type,
            // parameter array, then the packed safety byte.
            let mut fields = (0..ir::LCNF_SIGNATURE_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect::<Vec<_>>();
            fields[ir::LCNF_SIGNATURE_NAME] = name.clone_ref();
            fields[ir::LCNF_SIGNATURE_LEVEL_PARAMS] = Obj::mk_nat(0);
            fields[ir::LCNF_SIGNATURE_TYPE] = type_;
            fields[ir::LCNF_SIGNATURE_PARAMS] = params;
            let mut scalars = [0; ir::LCNF_SIGNATURE_SCALAR_BYTES];
            scalars[ir::LCNF_SIGNATURE_SAFE_SCALAR] = u8::from(row.safe);
            signatures.push(self.ctor(0, fields, &scalars)?);

            if let Some(body) = encoded_declarations.remove(&row.name) {
                headers.push(body);
                continue;
            }

            let mut fields = (0..ir::DECL_EXTERN_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect::<Vec<_>>();
            fields[ir::DECL_EXTERN_F] = name;
            fields[ir::DECL_EXTERN_XS] = self.array(ir_params)?;
            fields[ir::DECL_EXTERN_TYPE] = Obj::mk_nat(usize::from(carrier(&row.result)?.1));
            // ExternAttrData is the List itself, not another wrapper object.
            fields[ir::DECL_EXTERN_EXT] =
                self.list(vec![Obj::mk_nat(usize::from(ir::EXTERN_ENTRY_OPAQUE))])?;
            headers.push(self.ctor(ir::DECL_EXTERN, fields, &[])?);
        }
        let mut extensions = Vec::with_capacity(4);
        if !base_decls.is_empty() {
            extensions.push(self.compiler_extension(ir::LCNF_BASE_EXTENSION, base_decls)?);
        }
        if !mono_decls.is_empty() {
            extensions.push(self.compiler_extension(ir::LCNF_MONO_EXTENSION, mono_decls)?);
        }
        extensions.push(self.compiler_extension(ir::LCNF_IMPURE_SIGNATURE_EXTENSION, signatures)?);
        extensions.push(self.compiler_extension(ir::DECL_MAP_EXTENSION, headers)?);
        Ok(extensions)
    }
}

#[cfg(test)]
mod tests;
