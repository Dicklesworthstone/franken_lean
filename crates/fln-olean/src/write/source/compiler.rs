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

impl Encoder {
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
        if format::PIN_COMMIT != "8c9756b28d64dab099da31a4c09229a9e6a2ef35" {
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
        Ok(vec![
            self.compiler_extension(ir::LCNF_IMPURE_SIGNATURE_EXTENSION, signatures)?,
            self.compiler_extension(ir::DECL_MAP_EXTENSION, headers)?,
        ])
    }
}

#[cfg(test)]
mod tests;
