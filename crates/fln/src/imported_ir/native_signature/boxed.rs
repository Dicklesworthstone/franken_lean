//! Native counterparts of the pin's generated primitive `_boxed` wrappers.
//!
//! `LCNF/ExplicitBoxing.lean` requires a boxed wrapper for every extern and
//! directs partial applications to it. Its signature retains erased type and
//! proof parameters, even though the final native ABI does not. Removing a
//! captured type from a PAP would therefore change its remaining arity when
//! an erased proof is still pending. Keep the complete boxed telescope and
//! forward only the reviewed runtime interval inside the native wrapper.
//!
//! These are native implementations, not permission to interpret toolchain
//! IR. A supplied wrapper body cannot replace them. Its boxed signature must
//! agree with the same reviewed arity; the generated extern row remains the
//! authority for runtime ownership, effects and bounds checks.

use super::{
    ErasedOperands, GeneratedExternRow, IrDecl, IrExecutionError, IrParam, IrType, Name,
    array_proofs, base_io_tasks, diagnostics, erased_type_runtime_arity, extern_row,
    natural_division_operands, primitives, state_runtime_arity, string_proofs, tasks,
    word_literal_signature,
};

/// Recognize the compiler's structural suffix, not a dotted-name string or
/// an arbitrary descendant of a native declaration. All such native names
/// are reserved, including wrappers outside the reviewed native subset.
pub(in crate::imported_ir) fn boxed_row(name: &Name) -> Option<&'static GeneratedExternRow> {
    let base = name.parent();
    (Name::str(base.clone(), "_boxed") == *name)
        .then(|| super::super::native_row(&base))
        .flatten()
}

#[derive(Clone, Copy)]
pub(in crate::imported_ir) struct BoxedNative {
    erased_prefix: usize,
    erased_suffix: usize,
    world_suffix: bool,
    pub(in crate::imported_ir) parameters: &'static [IrType],
    pub(in crate::imported_ir) result: &'static IrType,
    exact_borrowed: Option<&'static [bool]>,
}

impl BoxedNative {
    pub(in crate::imported_ir) fn from_row(
        row: &GeneratedExternRow,
    ) -> Result<Option<Self>, IrExecutionError> {
        if super::output_getter(row)? {
            // BaseIO's world survives in the boxed calling convention. The
            // native getter returns FS.Stream directly, without an IO.Result
            // envelope, and cannot execute until that final slot is supplied.
            return Ok(Some(Self {
                erased_prefix: 0,
                erased_suffix: 0,
                world_suffix: true,
                parameters: &[],
                result: &IrType::Object,
                exact_borrowed: None,
            }));
        }
        if let Some(signature) = diagnostics::signature(row)? {
            return Ok(Some(Self {
                erased_prefix: 1,
                erased_suffix: 0,
                world_suffix: false,
                parameters: signature.parameters,
                result: &IrType::TObject,
                exact_borrowed: Some(signature.borrowed),
            }));
        }
        if let Some(signature) = tasks::signature(row)? {
            return Ok(Some(Self {
                erased_prefix: signature.erased_prefix,
                erased_suffix: 0,
                world_suffix: false,
                parameters: signature.parameters,
                result: signature.result,
                exact_borrowed: None,
            }));
        }
        if let Some(signature) = base_io_tasks::signature(row)? {
            return Ok(Some(Self {
                erased_prefix: signature.erased_prefix,
                erased_suffix: signature.erased_proofs,
                world_suffix: true,
                parameters: signature.parameters,
                result: signature.result,
                exact_borrowed: Some(signature.borrowed),
            }));
        }
        if let Some(signature) = primitives::signature(row)? {
            return Ok(Some(Self {
                erased_prefix: 0,
                erased_suffix: 0,
                world_suffix: false,
                parameters: signature.parameters,
                result: signature.result,
                exact_borrowed: signature.exact_borrowed,
            }));
        }
        if let Some(operands) = natural_division_operands(row)? {
            return Ok(Some(Self {
                erased_prefix: 0,
                erased_suffix: operands.proof_suffix,
                world_suffix: false,
                parameters: &[IrType::TObject, IrType::TObject],
                result: &IrType::TObject,
                exact_borrowed: None,
            }));
        }
        if let Some((result, operands)) = word_literal_signature(row)? {
            return Ok(Some(Self {
                erased_prefix: 0,
                erased_suffix: operands.proof_suffix,
                world_suffix: false,
                parameters: &[IrType::TObject],
                result,
                exact_borrowed: None,
            }));
        }
        if let Some(signature) = string_proofs::signature(row)? {
            return Ok(Some(Self {
                erased_prefix: 0,
                erased_suffix: signature.proof_suffix,
                world_suffix: false,
                parameters: signature.parameters,
                result: signature.result,
                exact_borrowed: Some(signature.borrowed),
            }));
        }
        if let Some(runtime) = state_runtime_arity(row)? {
            // Init.System.ST retains sigma, alpha and the world in its IR
            // telescope. ExplicitBoxing keeps all of them in the closure;
            // LCNF.Types boxes the Void world as Tagged, not TObject.
            let parameters: &'static [IrType] = match runtime {
                1 => &[IrType::TObject],
                2 => &[IrType::TObject, IrType::TObject],
                _ => {
                    return Err(IrExecutionError::NativeContract {
                        declaration: Name::from_components(row.name.split('.')),
                        detail: "state primitive has no reviewed native IR types".to_owned(),
                    });
                }
            };
            return Ok(Some(Self {
                erased_prefix: 2,
                erased_suffix: 0,
                world_suffix: true,
                parameters,
                exact_borrowed: None,
                result: if row.id == "extern:ST.Prim.Ref.set" {
                    &IrType::Tagged
                } else {
                    &IrType::TObject
                },
            }));
        }
        // Void.mk's inert-world convention belongs to the separate state
        // bridge. It has no array boxed-result contract.
        if row.id == "extern:Void.mk" {
            return Ok(None);
        }
        let operands = if let Some(runtime) = erased_type_runtime_arity(row)? {
            Some(ErasedOperands {
                runtime,
                type_prefix: 1,
                proof_suffix: 0,
            })
        } else {
            array_proofs::erased_operands(row)?
        };
        let Some(operands) = operands else {
            return Ok(None);
        };
        // These types come from the pin's actual extern declarations in
        // Init.{Prelude,Core}, Init.Data.Array.{Basic,Set} and ByteArray.Basic.
        // The ABI row alone cannot distinguish Object/TObject/Tagged or
        // identify which scalar carrier the compiler must box.
        let (parameters, result): (&'static [IrType], &'static IrType) = match row.id {
            "extern:Array.mk" => (&[IrType::TObject], &IrType::Object),
            "extern:Array.toList" => (&[IrType::Object], &IrType::TObject),
            "extern:Array.pop" => (&[IrType::Object], &IrType::Object),
            "extern:Array.swap" | "extern:Array.swapIfInBounds" => (
                &[IrType::Object, IrType::TObject, IrType::TObject],
                &IrType::Object,
            ),
            "extern:Array.mkEmpty" | "extern:Array.emptyWithCapacity" => {
                (&[IrType::TObject], &IrType::Object)
            }
            "extern:Array.push" => (&[IrType::Object, IrType::TObject], &IrType::Object),
            "extern:Array.size" => (&[IrType::Object], &IrType::Tagged),
            "extern:Array.replicate" => (&[IrType::TObject, IrType::TObject], &IrType::Object),
            "extern:Array.set!" | "extern:Array.set" => (
                &[IrType::Object, IrType::TObject, IrType::TObject],
                &IrType::Object,
            ),
            "extern:Array.get!Internal" | "extern:Array.get!InternalBorrowed" => (
                &[IrType::TObject, IrType::Object, IrType::TObject],
                &IrType::TObject,
            ),
            "extern:Array.usize" => (&[IrType::Object], &IrType::USize),
            "extern:Array.getInternal" | "extern:Array.getInternalBorrowed" => {
                (&[IrType::Object, IrType::TObject], &IrType::TObject)
            }
            "extern:Array.uget" | "extern:Array.ugetBorrowed" => {
                (&[IrType::Object, IrType::USize], &IrType::TObject)
            }
            "extern:Array.uset" => (
                &[IrType::Object, IrType::USize, IrType::TObject],
                &IrType::Object,
            ),
            "extern:Thunk.pure" => (&[IrType::TObject], &IrType::Object),
            "extern:Thunk.mk" => (&[IrType::TObject], &IrType::Object),
            "extern:Thunk.get" => (&[IrType::Object], &IrType::TObject),
            "extern:FloatArray.get" => (&[IrType::Object, IrType::TObject], &IrType::Float),
            "extern:FloatArray.set" => (
                &[IrType::Object, IrType::TObject, IrType::Float],
                &IrType::Object,
            ),
            "extern:FloatArray.uget" => (&[IrType::Object, IrType::USize], &IrType::Float),
            "extern:FloatArray.uset" => (
                &[IrType::Object, IrType::USize, IrType::Float],
                &IrType::Object,
            ),
            "extern:ByteArray.get" => (&[IrType::Object, IrType::TObject], &IrType::UInt8),
            "extern:ByteArray.set" => (
                &[IrType::Object, IrType::TObject, IrType::UInt8],
                &IrType::Object,
            ),
            "extern:ByteArray.uget" => (&[IrType::Object, IrType::USize], &IrType::UInt8),
            "extern:ByteArray.uset" => (
                &[IrType::Object, IrType::USize, IrType::UInt8],
                &IrType::Object,
            ),
            _ => {
                return Err(IrExecutionError::NativeContract {
                    declaration: Name::from_components(row.name.split('.')),
                    detail: "array primitive has no reviewed native IR types".to_owned(),
                });
            }
        };
        if parameters.len() != operands.runtime {
            return Err(IrExecutionError::NativeContract {
                declaration: Name::from_components(row.name.split('.')),
                detail: "array IR types differ from the reviewed runtime arity".to_owned(),
            });
        }
        Ok(Some(Self {
            erased_prefix: operands.type_prefix,
            erased_suffix: operands.proof_suffix,
            world_suffix: false,
            parameters,
            result,
            exact_borrowed: None,
        }))
    }

    pub(in crate::imported_ir) fn arity(self) -> usize {
        self.parameters.len()
            + self.erased_prefix
            + self.erased_suffix
            + usize::from(self.world_suffix)
    }

    pub(in crate::imported_ir) fn runtime_parameters(self) -> std::ops::Range<usize> {
        self.erased_prefix..self.erased_prefix + self.parameters.len()
    }

    fn parameter_type(self, index: usize) -> &'static IrType {
        let runtime = self.runtime_parameters();
        if runtime.contains(&index) {
            &self.parameters[index - runtime.start]
        } else if self.world_suffix && index == self.arity() - 1 {
            &IrType::Void
        } else {
            &IrType::Erased
        }
    }

    /// Raw externs retain Erased slots and the original borrowing. Accept
    /// only this exact full telescope, separately from the existing native
    /// operand form. A prototype never supplies its own ABI or runtime arity.
    pub(super) fn validate_extern(
        self,
        row: &GeneratedExternRow,
        params: &[IrParam],
        result: &IrType,
    ) -> Result<(), IrExecutionError> {
        let ownership = super::argument_ownership(row, self.parameters.len())?;
        let runtime = self.runtime_parameters();
        if params.len() != self.arity()
            || result != self.result
            || params.iter().enumerate().any(|(index, parameter)| {
                // Some default census ownership rules deliberately retain
                // every VM argument. The pin's raw IR telescope separately
                // records whether its compiler parameter is borrowed. Only
                // a reviewed per-row prototype may supply that distinction.
                let borrowed = runtime.contains(&index)
                    && self.exact_borrowed.map_or_else(
                        || {
                            ownership[index - runtime.start]
                                == extern_row::ArgumentOwnership::Borrowed
                        },
                        |borrowed| borrowed[index - runtime.start],
                    );
                parameter.ty != *self.parameter_type(index) || parameter.borrow != borrowed
            })
        {
            return Err(IrExecutionError::NativeContract {
                declaration: Name::from_components(row.name.split('.')),
                detail: "native extern differs from its reviewed IR telescope".to_owned(),
            });
        }
        Ok(())
    }

    pub(in crate::imported_ir) fn validate_declaration(
        self,
        declaration: &IrDecl,
    ) -> Result<(), IrExecutionError> {
        let (params, result, sorry) = match declaration {
            IrDecl::Function {
                params,
                result,
                sorry_dep,
                ..
            } => (params, result, sorry_dep.is_some()),
            IrDecl::Extern { params, result, .. } => (params, result, false),
        };
        if params.len() != self.arity()
            || params.iter().enumerate().any(|(index, parameter)| {
                parameter.borrow || parameter.ty != *boxed_type(self.parameter_type(index))
            })
            || result != boxed_type(self.result)
            || sorry
        {
            return Err(IrExecutionError::NativeContract {
                declaration: declaration.name().clone(),
                detail: "native boxed wrapper differs from its reviewed boxed telescope".to_owned(),
            });
        }
        Ok(())
    }
}

pub(in crate::imported_ir) fn boxed_type(ty: &IrType) -> &IrType {
    match ty {
        IrType::Erased | IrType::USize | IrType::UInt32 => &IrType::TObject,
        IrType::Void | IrType::UInt8 | IrType::UInt16 => &IrType::Tagged,
        IrType::UInt64 | IrType::Float | IrType::Float32 => &IrType::Object,
        _ => ty,
    }
}
