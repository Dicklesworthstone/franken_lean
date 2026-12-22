use super::*;
use crate::ir::{IrDecodeLimits, IrExternEntry, decode_ir};
use crate::region::{OleanView, WalkBudget};
use fln_rt::convert::Conversion;
use fln_rt::native_heap::NativeHeap;

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn encode(metadata: &SourceMetadata, budget: WriteBudget) -> WResult<EncodedModule> {
    encode_module_with_source_metadata(
        super::super::tests::input(),
        metadata,
        super::super::tests::header(),
        budget,
    )
}

// The spelling is an independent expectation from LCNF/Types.lean, including
// its synthetic root constants. It is not obtained from the writer's mapping.
fn carriers() -> Vec<(IrType, &'static str)> {
    vec![
        (IrType::Float, "Float"),
        (IrType::Float32, "Float32"),
        (IrType::UInt8, "UInt8"),
        (IrType::UInt16, "UInt16"),
        (IrType::UInt32, "UInt32"),
        (IrType::UInt64, "UInt64"),
        (IrType::USize, "USize"),
        (IrType::Erased, "lcErased"),
        (IrType::Object, "obj"),
        (IrType::TObject, "tobj"),
        (IrType::Tagged, "tagged"),
        (IrType::Void, "lcVoid"),
    ]
}

fn signatures() -> Vec<CompilerSignature> {
    let mut rows: Vec<_> = carriers()
        .into_iter()
        .enumerate()
        .map(|(index, (ty, _))| {
            CompilerSignature::from_ir(
                &IrDecl::Extern {
                    name: Name::num(n("Compiled"), index as u64 + 9),
                    params: vec![
                        IrParam {
                            x: 7,
                            borrow: false,
                            ty: IrType::Erased,
                        },
                        IrParam {
                            x: 19,
                            borrow: true,
                            ty: ty.clone(),
                        },
                    ],
                    result: ty,
                    entries: Vec::new(),
                },
                index % 2 == 0,
            )
        })
        .collect();
    rows.push(CompilerSignature {
        name: n("answer"),
        params: Vec::new(),
        result: IrType::Object,
        safe: false,
        declaration: None,
        pure_signature: None,
    });
    rows
}

fn assert_expr(conversion: &mut Conversion, heap: &mut NativeHeap, obj: &Obj, name: &str) {
    let handle = conversion.project_expr(heap, obj).unwrap();
    assert_eq!(
        heap.get(handle).unwrap(),
        &Expr::const_(n(name), Vec::new())
    );
}

#[test]
fn compiler_signatures_have_pin_record_layout_and_matching_ir_headers() {
    let rows = signatures();
    let metadata = SourceMetadata {
        compiler_signatures: rows.clone(),
        namespaces: vec![n("Compiled")],
        ..SourceMetadata::default()
    };
    let encoded = encode(&metadata, WriteBudget::default()).unwrap();
    let view = OleanView::parse(&encoded.bytes).unwrap();
    let blocks = view
        .extension_payloads(WalkBudget::default(), 1024 * 1024)
        .unwrap();
    let signature_block = blocks
        .iter()
        .find(|block| block.name == n("Lean.Compiler.LCNF.impureSigExt"))
        .unwrap();
    let mut expected = rows;
    expected.sort_by(|left, right| left.name.quick_cmp(&right.name));
    assert_ne!(expected, metadata.compiler_signatures);
    assert_eq!(signature_block.entries.len(), expected.len());
    let mut conversion = Conversion::new();
    let mut heap = NativeHeap::new();
    for (bytes, signature) in signature_block.entries.iter().zip(&expected) {
        let value = fln_rt::region::materialize(bytes, 0).unwrap();
        // These physical expectations come from the pin's generated Basic.c,
        // independently of the constructor slots used by our writer.
        assert_eq!(value.obj_tag(), 0);
        assert_eq!(value.header().other, 4);
        assert_eq!(
            conversion.project_name(&value.ctor_child(0)).unwrap(),
            signature.name
        );
        assert_eq!(value.ctor_child(1).unbox(), 0, "monomorphic universes");
        let result_name = carriers()
            .into_iter()
            .find(|(ty, _)| *ty == signature.result)
            .unwrap()
            .1;
        assert_expr(
            &mut conversion,
            &mut heap,
            &value.ctor_child(2),
            result_name,
        );
        let params = value.ctor_child(3);
        assert_eq!(params.array_view().0, signature.params.len());
        for (index, param) in signature.params.iter().enumerate() {
            let value = params.array_child(index);
            assert_eq!(value.obj_tag(), 0);
            assert_eq!(value.header().other, 3);
            assert_eq!(
                conversion.project_name(&value.ctor_child(0)).unwrap(),
                Name::num(Name::anonymous(), param.x),
                "FVarId is represented by a raw Name"
            );
            assert_eq!(
                conversion.project_name(&value.ctor_child(1)).unwrap(),
                n("x")
            );
            let type_name = carriers()
                .into_iter()
                .find(|(ty, _)| *ty == param.ty)
                .unwrap()
                .1;
            assert_expr(&mut conversion, &mut heap, &value.ctor_child(2), type_name);
            assert_eq!(
                value.try_ctor_scalar_u64(3 * 8).unwrap().to_le_bytes()[0],
                u8::from(param.borrow)
            );
        }
        assert_eq!(
            value.try_ctor_scalar_u64(4 * 8).unwrap().to_le_bytes()[0],
            u8::from(signature.safe)
        );
    }
    let headers = decode_ir(&blocks, IrDecodeLimits::default()).unwrap();
    let expected_headers: Vec<_> = expected
        .into_iter()
        .map(|signature| {
            signature.declaration.unwrap_or_else(|| IrDecl::Extern {
                name: signature.name,
                params: signature.params,
                result: signature.result,
                entries: vec![IrExternEntry::Opaque],
            })
        })
        .collect();
    assert_eq!(headers.decls, expected_headers);
    assert!(headers.initializers.is_empty());
}

#[test]
fn compiler_metadata_without_namespaces_survives_and_empty_metadata_preserves_basic_bytes() {
    let metadata = SourceMetadata {
        compiler_signatures: vec![CompilerSignature {
            name: n("answer"),
            params: Vec::new(),
            result: IrType::Object,
            safe: false,
            declaration: None,
            pure_signature: None,
        }],
        ..SourceMetadata::default()
    };
    let encoded = encode(&metadata, WriteBudget::default()).unwrap();
    let view = OleanView::parse(&encoded.bytes).unwrap();
    let blocks = view
        .extension_payloads(WalkBudget::default(), 1024 * 1024)
        .unwrap();
    assert_eq!(blocks.len(), 2);
    assert!(
        blocks
            .iter()
            .any(|block| block.name == n("Lean.Compiler.LCNF.impureSigExt"))
    );
    assert_eq!(
        decode_ir(&blocks, IrDecodeLimits::default())
            .unwrap()
            .decls
            .len(),
        1
    );
    let empty = encode(&SourceMetadata::default(), WriteBudget::default()).unwrap();
    let basic = encode_module(
        super::super::tests::input(),
        super::super::tests::header(),
        WriteBudget::default(),
    )
    .unwrap();
    assert_eq!(empty.bytes, basic.bytes);
}

#[test]
fn compiler_metadata_shares_exact_module_byte_and_object_budgets() {
    let metadata = SourceMetadata {
        compiler_signatures: signatures(),
        ..SourceMetadata::default()
    };
    let encoded = encode(&metadata, WriteBudget::default()).unwrap();
    let exact = WriteBudget {
        max_bytes: encoded.report.file_bytes,
        max_objects: encoded.report.runtime_objects,
    };
    assert_eq!(encode(&metadata, exact).unwrap().bytes, encoded.bytes);
    for budget in [
        WriteBudget {
            max_bytes: exact.max_bytes - 1,
            ..exact
        },
        WriteBudget {
            max_objects: exact.max_objects - 1,
            ..exact
        },
    ] {
        assert!(matches!(
            encode(&metadata, budget),
            Err(WriteError::Budget { .. })
        ));
    }
}

fn extern_interfaces() -> (IrDecl, IrDecl, IrDecl) {
    use crate::ir::{IrArg, IrBody, IrExpr, IrStmt, IrTerminal};
    let external = IrDecl::Extern {
        name: n("foreign"),
        params: vec![IrParam {
            x: 1,
            borrow: true,
            ty: IrType::Object,
        }],
        result: IrType::Object,
        entries: vec![
            IrExternEntry::Standard {
                backend: n("all"),
                function: "foreign_native".into(),
            },
            IrExternEntry::Inline {
                backend: n("cpp"),
                pattern: "native(#1)".into(),
            },
        ],
    };
    let boxed = IrDecl::Function {
        name: n("foreign._boxed"),
        params: vec![IrParam {
            x: 1,
            borrow: false,
            ty: IrType::Object,
        }],
        result: IrType::Object,
        body: IrBody {
            stmts: vec![
                IrStmt::VDecl {
                    x: 2,
                    ty: IrType::Object,
                    expr: IrExpr::Fap {
                        function: n("foreign"),
                        args: vec![IrArg::Var(1)],
                    },
                },
                IrStmt::Dec {
                    x: 1,
                    n: 1,
                    checked: true,
                    persistent: false,
                },
            ],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(2))),
        },
        sorry_dep: None,
    };
    let ordinary = IrDecl::Function {
        name: n("ordinary"),
        params: vec![IrParam {
            x: 1,
            borrow: false,
            ty: IrType::Object,
        }],
        result: IrType::Object,
        body: IrBody {
            stmts: vec![],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(1))),
        },
        sorry_dep: None,
    };
    (external, boxed, ordinary)
}

#[test]
fn logical_compiler_metadata_retains_extern_entries_and_only_their_boxed_bodies() {
    let (external, boxed, ordinary) = extern_interfaces();
    let metadata = SourceMetadata {
        compiler_signatures: vec![
            CompilerSignature::from_ir(&external, false),
            CompilerSignature::from_extern_ir(&boxed, false),
            CompilerSignature::from_ir(&ordinary, false),
        ],
        ..SourceMetadata::default()
    };
    let encoded = encode(&metadata, WriteBudget::default()).unwrap();
    let view = OleanView::parse(&encoded.bytes).unwrap();
    let blocks = view
        .extension_payloads(WalkBudget::default(), 1024 * 1024)
        .unwrap();
    let decoded = decode_ir(&blocks, IrDecodeLimits::default()).unwrap();
    let ordinary = match ordinary {
        IrDecl::Function {
            name,
            params,
            result,
            ..
        } => IrDecl::Extern {
            name,
            params,
            result,
            entries: vec![IrExternEntry::Opaque],
        },
        _ => unreachable!(),
    };
    let mut expected = vec![external, boxed, ordinary];
    expected.sort_by(|left, right| left.name().quick_cmp(right.name()));
    assert_eq!(decoded.decls, expected);
    let exact = WriteBudget {
        max_bytes: encoded.report.file_bytes,
        max_objects: encoded.report.runtime_objects,
    };
    assert_eq!(encode(&metadata, exact).unwrap().bytes, encoded.bytes);
    for budget in [
        WriteBudget {
            max_bytes: exact.max_bytes - 1,
            ..exact
        },
        WriteBudget {
            max_objects: exact.max_objects - 1,
            ..exact
        },
    ] {
        assert!(matches!(
            encode(&metadata, budget),
            Err(WriteError::Budget { .. })
        ));
    }
}

#[test]
fn retained_compiler_code_requires_its_exact_signature_and_extern_parent() {
    let (external, boxed, ordinary) = extern_interfaces();
    let owner = CompilerSignature::from_ir(&external, false);
    let wrapper = CompilerSignature::from_extern_ir(&boxed, false);
    let mut wrong_type = wrapper.clone();
    wrong_type.result = IrType::Tagged;
    let mut wrong_ownership = wrapper.clone();
    wrong_ownership.params[0].borrow = true;
    let mut opaque_owner = owner.clone();
    opaque_owner.declaration = None;
    for rows in [
        vec![wrapper.clone()],
        vec![opaque_owner, wrapper.clone()],
        vec![owner.clone(), wrong_type],
        vec![owner, wrong_ownership],
        vec![CompilerSignature::from_extern_ir(&ordinary, false)],
    ] {
        let metadata = SourceMetadata {
            compiler_signatures: rows,
            ..SourceMetadata::default()
        };
        assert!(matches!(
            encode(&metadata, WriteBudget::default()),
            Err(WriteError::Contract { .. })
        ));
    }
}

#[test]
fn extern_interfaces_and_selected_meta_bodies_share_one_logical_map() {
    let (external, boxed, ordinary) = extern_interfaces();
    let metadata = SourceMetadata {
        compiler_signatures: vec![
            CompilerSignature::from_ir(&external, false),
            CompilerSignature::from_extern_ir(&boxed, false),
            CompilerSignature::from_ir(&ordinary, false),
        ],
        // Identical extern and boxed declarations may also belong to the
        // selected meta closure; each name still produces exactly one entry.
        meta_ir: vec![ordinary.clone(), external.clone(), boxed.clone()],
        ..SourceMetadata::default()
    };
    let encoded = encode(&metadata, WriteBudget::default()).unwrap();
    let view = OleanView::parse(&encoded.bytes).unwrap();
    let blocks = view
        .extension_payloads(WalkBudget::default(), 1024 * 1024)
        .unwrap();
    let decoded = decode_ir(&blocks, IrDecodeLimits::default()).unwrap();
    let mut expected = vec![external, boxed, ordinary];
    expected.sort_by(|left, right| left.name().quick_cmp(right.name()));
    assert_eq!(decoded.decls, expected);
    let exact = WriteBudget {
        max_bytes: encoded.report.file_bytes,
        max_objects: encoded.report.runtime_objects,
    };
    assert_eq!(encode(&metadata, exact).unwrap().bytes, encoded.bytes);
    for budget in [
        WriteBudget {
            max_bytes: exact.max_bytes - 1,
            ..exact
        },
        WriteBudget {
            max_objects: exact.max_objects - 1,
            ..exact
        },
    ] {
        assert!(matches!(
            encode(&metadata, budget),
            Err(WriteError::Budget { .. })
        ));
    }
}

#[test]
fn selected_meta_cannot_override_retained_extern_bindings_or_boxed_bodies() {
    let (external, boxed, _) = extern_interfaces();
    let signatures = vec![
        CompilerSignature::from_ir(&external, false),
        CompilerSignature::from_extern_ir(&boxed, false),
    ];
    let mut other_external = external;
    let IrDecl::Extern { entries, .. } = &mut other_external else {
        unreachable!()
    };
    entries.push(IrExternEntry::Opaque);
    let mut other_boxed = boxed;
    let IrDecl::Function { body, .. } = &mut other_boxed else {
        unreachable!()
    };
    *body.terminal = crate::ir::IrTerminal::Unreachable;
    for changed in [other_external, other_boxed] {
        let metadata = SourceMetadata {
            compiler_signatures: signatures.clone(),
            meta_ir: vec![changed],
            ..SourceMetadata::default()
        };
        assert!(matches!(
            encode(&metadata, WriteBudget::default()),
            Err(WriteError::Contract {
                what: "embedded meta declaration conflicts with retained extern IR"
            })
        ));
    }
}

#[test]
fn ambiguous_compiler_interfaces_and_unrepresentable_carriers_are_refused() {
    let row = signatures().remove(0);
    let mut anonymous = row.clone();
    anonymous.name = Name::anonymous();
    let mut zero_parameter = row.clone();
    zero_parameter.params[0].x = 0;
    let mut duplicate_parameter = row.clone();
    duplicate_parameter.params[1].x = duplicate_parameter.params[0].x;
    for rows in [
        vec![row.clone(), row.clone()],
        vec![anonymous],
        vec![zero_parameter],
        vec![duplicate_parameter],
    ] {
        let metadata = SourceMetadata {
            compiler_signatures: rows,
            ..SourceMetadata::default()
        };
        assert!(matches!(
            encode(&metadata, WriteBudget::default()),
            Err(WriteError::Contract { .. })
        ));
    }
    for aggregate in [
        IrType::Struct {
            lean_type: None,
            types: vec![IrType::Object],
        },
        IrType::Union {
            lean_type: n("Union"),
            types: vec![IrType::UInt8],
        },
    ] {
        for in_result in [false, true] {
            let mut row = row.clone();
            row.declaration = None;
            if in_result {
                row.result = aggregate.clone();
            } else {
                row.params[0].ty = aggregate.clone();
            }
            let metadata = SourceMetadata {
                compiler_signatures: vec![row],
                ..SourceMetadata::default()
            };
            assert!(matches!(
                encode(&metadata, WriteBudget::default()),
                Err(WriteError::Unsupported { .. })
            ));
        }
    }
}

#[test]
fn pure_compiler_signatures_emit_opaque_base_and_mono_lcnf_decls_and_reject_mismatches() {
    use fln_core::expr::BinderInfo;
    use fln_core::level::Level;

    let value_ty = Expr::const_(n("Bridge.Value"), Vec::new());
    let full_ty = Expr::forall_e(
        n("_ignored"),
        value_ty.clone(),
        Expr::forall_e(
            n("actual"),
            value_ty.clone(),
            value_ty.clone(),
            BinderInfo::Default,
        ),
        BinderInfo::Default,
    );
    let mut row = CompilerSignature {
        name: n("_private.Main.0.Bridge.runtime"),
        params: vec![
            IrParam {
                x: 1,
                borrow: false,
                ty: IrType::UInt8,
            },
            IrParam {
                x: 2,
                borrow: false,
                ty: IrType::UInt8,
            },
        ],
        result: IrType::UInt8,
        safe: false,
        declaration: None,
        pure_signature: Some(PureCompilerSignature::Opaque {
            type_: full_ty.clone(),
            param_types: vec![value_ty.clone(), value_ty.clone()],
        }),
    };
    let metadata = SourceMetadata {
        compiler_signatures: vec![row.clone()],
        ..SourceMetadata::default()
    };
    let encoded = encode(&metadata, WriteBudget::default()).unwrap();
    let view = OleanView::parse(&encoded.bytes).unwrap();
    let blocks = view
        .extension_payloads(WalkBudget::default(), 1024 * 1024)
        .unwrap();
    assert_eq!(blocks.len(), 4);
    let mut conversion = Conversion::new();
    let mut heap = NativeHeap::new();
    for ext in [ir::LCNF_BASE_EXTENSION, ir::LCNF_MONO_EXTENSION] {
        let block = blocks
            .iter()
            .find(|block| block.name == n(ext))
            .unwrap_or_else(|| panic!("missing {ext}"));
        assert_eq!(block.entries.len(), 1);
        let decl = fln_rt::region::materialize(&block.entries[0], 0).unwrap();
        assert_eq!(decl.obj_tag(), 0);
        assert_eq!(decl.header().other, ir::LCNF_DECL_POINTERS as u8);
        assert_eq!(
            decl.try_ctor_scalar_u64(ir::LCNF_DECL_POINTERS * 8)
                .unwrap()
                .to_le_bytes()[ir::LCNF_DECL_RECURSIVE_SCALAR],
            0
        );
        let sig = decl.ctor_child(ir::LCNF_DECL_TO_SIGNATURE);
        assert_eq!(sig.obj_tag(), 0);
        assert_eq!(sig.header().other, ir::LCNF_SIGNATURE_POINTERS as u8);
        assert_eq!(
            conversion
                .project_name(&sig.ctor_child(ir::LCNF_SIGNATURE_NAME))
                .unwrap(),
            row.name
        );
        assert_eq!(sig.ctor_child(ir::LCNF_SIGNATURE_LEVEL_PARAMS).unbox(), 0);
        let projected_type = conversion
            .project_expr(&mut heap, &sig.ctor_child(ir::LCNF_SIGNATURE_TYPE))
            .unwrap();
        assert_eq!(heap.get(projected_type).unwrap(), &full_ty);
        let params = sig.ctor_child(ir::LCNF_SIGNATURE_PARAMS);
        assert_eq!(params.array_view().0, 2);
        for index in 0..2 {
            let param = params.array_child(index);
            assert_eq!(param.obj_tag(), 0);
            assert_eq!(param.header().other, ir::LCNF_PARAM_POINTERS as u8);
            assert_eq!(
                conversion
                    .project_name(&param.ctor_child(ir::LCNF_PARAM_FVAR_ID))
                    .unwrap(),
                Name::num(Name::anonymous(), (index + 1) as u64)
            );
            let projected_param = conversion
                .project_expr(&mut heap, &param.ctor_child(ir::LCNF_PARAM_TYPE))
                .unwrap();
            assert_eq!(heap.get(projected_param).unwrap(), &value_ty);
        }
        assert_eq!(
            sig.try_ctor_scalar_u64(ir::LCNF_SIGNATURE_POINTERS * 8)
                .unwrap()
                .to_le_bytes()[ir::LCNF_SIGNATURE_SAFE_SCALAR],
            0
        );
        let value = decl.ctor_child(ir::LCNF_DECL_VALUE);
        assert_eq!(value.obj_tag(), usize::from(ir::LCNF_DECL_VALUE_EXTERN));
        assert_eq!(
            value.header().other,
            ir::LCNF_DECL_VALUE_EXTERN_POINTERS as u8
        );
        let entries = value.ctor_child(ir::LCNF_DECL_VALUE_EXTERN_EXTERN_ATTR_DATA);
        assert_eq!(entries.obj_tag(), 1, "List.cons");
        assert_eq!(
            entries.ctor_child(0).unbox(),
            usize::from(ir::EXTERN_ENTRY_OPAQUE)
        );
        assert_eq!(entries.ctor_child(1).unbox(), 0, "List.nil");
        assert_eq!(
            decl.ctor_child(ir::LCNF_DECL_INLINE_ATTR_OPTION).unbox(),
            0,
            "Option.none"
        );
    }

    let exact = WriteBudget {
        max_bytes: encoded.report.file_bytes,
        max_objects: encoded.report.runtime_objects,
    };
    assert_eq!(encode(&metadata, exact).unwrap().bytes, encoded.bytes);
    for budget in [
        WriteBudget {
            max_bytes: exact.max_bytes - 1,
            ..exact
        },
        WriteBudget {
            max_objects: exact.max_objects - 1,
            ..exact
        },
    ] {
        assert!(matches!(
            encode(&metadata, budget),
            Err(WriteError::Budget { .. })
        ));
    }

    // Mismatched arity, loose bvars, and polymorphic level params are refused.
    let mut wrong_arity = row.clone();
    fn opaque(row: &mut CompilerSignature) -> (&mut Expr, &mut Vec<Expr>) {
        let Some(PureCompilerSignature::Opaque { type_, param_types }) = &mut row.pure_signature
        else {
            panic!("expected an opaque declaration");
        };
        (type_, param_types)
    }
    opaque(&mut wrong_arity).1.pop();
    let mut open_type = row.clone();
    *opaque(&mut open_type).0 = Expr::bvar(0).unwrap();
    opaque(&mut row).1[0] = Expr::const_(n("Bridge.Value"), vec![Level::param(n("u"))]);
    for bad in [wrong_arity, open_type, row] {
        let metadata = SourceMetadata {
            compiler_signatures: vec![bad],
            ..SourceMetadata::default()
        };
        assert!(matches!(
            encode(&metadata, WriteBudget::default()),
            Err(WriteError::Contract { .. })
        ));
    }
}

#[test]
fn mono_identity_returns_the_parameter_only_in_the_mono_phase() {
    let identity = CompilerSignature {
        name: n("wrap"),
        params: vec![IrParam {
            x: 17,
            borrow: true,
            ty: IrType::TObject,
        }],
        result: IrType::TObject,
        safe: false,
        declaration: None,
        pure_signature: Some(PureCompilerSignature::NatIdentity { binder: n("input") }),
    };
    let metadata = |row| SourceMetadata {
        compiler_signatures: vec![row],
        ..Default::default()
    };
    let encoded = encode(&metadata(identity.clone()), WriteBudget::default()).unwrap();
    let view = OleanView::parse(&encoded.bytes).unwrap();
    let blocks = view
        .extension_payloads(Default::default(), 1 << 20)
        .unwrap();
    let mut extensions: Vec<_> = blocks.iter().map(|b| b.name.to_display_string()).collect();
    extensions.sort();
    assert_eq!(
        extensions,
        [
            "Lean.Compiler.LCNF.impureSigExt",
            "Lean.Compiler.LCNF.monoExt",
            "Lean.IR.declMapExt"
        ]
    );
    let mono = blocks
        .iter()
        .find(|b| b.name == n(ir::LCNF_MONO_EXTENSION))
        .unwrap();
    let decl = fln_rt::region::materialize(&mono.entries[0], 0).unwrap();
    let sig = decl.ctor_child(ir::LCNF_DECL_TO_SIGNATURE);
    let param = sig.ctor_child(ir::LCNF_SIGNATURE_PARAMS).array_child(0);
    let value = decl.ctor_child(ir::LCNF_DECL_VALUE);
    assert_eq!(value.obj_tag(), usize::from(ir::LCNF_DECL_VALUE_CODE));
    let code = value.ctor_child(ir::LCNF_DECL_VALUE_CODE_CODE);
    assert_eq!(code.obj_tag(), usize::from(ir::LCNF_CODE_RETURN));
    let mut conversion = Conversion::new();
    for id in [
        param.ctor_child(ir::LCNF_PARAM_FVAR_ID),
        code.ctor_child(ir::LCNF_CODE_RETURN_FVAR_ID),
    ] {
        assert_eq!(
            conversion.project_name(&id).unwrap(),
            Name::num(Name::anonymous(), 17)
        );
    }
    let mut owned = identity.clone();
    owned.params[0].borrow = false;
    let mut scalar = identity.clone();
    scalar.result = IrType::UInt8;
    let mut nullary = identity;
    nullary.params.clear();
    for bad in [owned, scalar, nullary] {
        assert!(matches!(
            encode(&metadata(bad), WriteBudget::default()),
            Err(WriteError::Contract { .. })
        ));
    }
}
