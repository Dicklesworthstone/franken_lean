//! Parser journals and executable meta bodies are serialized data, not admission.
#![forbid(unsafe_code)]

use fln_core::name::Name;
use fln_olean::ir::{
    IrArg, IrBody, IrDecl, IrDecodeLimits, IrExpr, IrExternEntry, IrLit, IrParam, IrStmt,
    IrTerminal, IrType, decode_ir,
};
use fln_olean::region::{OleanView, OpaqueExtensionBlock, WalkBudget};
use fln_olean::source_extensions::parsers::{
    self, LeadingIdentBehavior, ParserEntry, ParserEntryKind,
};
use fln_olean::source_extensions::{
    self, DecodeError, DecodeLimits, ParserAttributeEntry, parser_attributes,
};
use fln_olean::write::source::{
    CompilerSignature, SourceMetadata, encode_module_with_source_metadata,
};
use fln_olean::write::{
    EncodedModule, ModuleWriteInput, OleanWriteHeader, WriteBudget, WriteError, encode_module,
};
use fln_rt::convert::{Conversion, inject_name};
use fln_rt::obj::Obj;
use fln_rt::region::{audit, compact, materialize};

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn input() -> ModuleWriteInput<'static> {
    ModuleWriteInput {
        is_module: false,
        imports: &[],
        constants: &[],
        extra_const_names: &[],
    }
}

fn header(version: u8) -> OleanWriteHeader<'static> {
    OleanWriteHeader {
        version,
        flags: 1,
        lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
        githash: fln_olean::format::PIN_COMMIT,
        base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
    }
}

fn encode(
    metadata: &SourceMetadata,
    version: u8,
    budget: WriteBudget,
) -> Result<EncodedModule, WriteError> {
    encode_module_with_source_metadata(input(), metadata, header(version), budget)
}

fn blocks(bytes: &[u8]) -> Vec<OpaqueExtensionBlock> {
    OleanView::parse(bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 64 << 20)
        .unwrap()
}

fn assert_exact_budget(metadata: &SourceMetadata, version: u8) -> EncodedModule {
    let encoded = encode(metadata, version, WriteBudget::default()).unwrap();
    let exact = WriteBudget {
        max_bytes: encoded.report.file_bytes,
        max_objects: encoded.report.runtime_objects,
    };
    assert_eq!(
        encode(metadata, version, exact).unwrap().bytes,
        encoded.bytes
    );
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
            encode(metadata, version, budget),
            Err(WriteError::Budget { .. })
        ));
    }
    encoded
}

#[test]
fn parser_rows_preserve_all_variants_scopes_priorities_and_registration_order() {
    let structural = Name::str(Name::num(n("_private.Sample"), 9), "literal.dot");
    let scope = n("Enabled.Syntax");
    let mut entries = vec![
        ParserEntry {
            scope: None,
            kind: ParserEntryKind::Token("λ%\0".into()),
        },
        ParserEntry {
            scope: None,
            kind: ParserEntryKind::Kind(structural.clone()),
        },
    ];
    for behavior in [
        LeadingIdentBehavior::Default,
        LeadingIdentBehavior::Symbol,
        LeadingIdentBehavior::Both,
    ] {
        entries.push(ParserEntry {
            scope: Some(scope.clone()),
            kind: ParserEntryKind::Category {
                category: Name::str(Name::anonymous(), "literal.category"),
                declaration: structural.clone(),
                behavior,
            },
        });
    }
    for priority in [0, u32::MAX, 1000, 1000] {
        entries.push(ParserEntry {
            scope: Some(scope.clone()),
            kind: ParserEntryKind::Parser {
                category: n("term"),
                declaration: structural.clone(),
                priority,
            },
        });
    }
    let metadata = SourceMetadata {
        parsers: entries.clone(),
        ..SourceMetadata::default()
    };
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = assert_exact_budget(&metadata, *version);
        let blocks = blocks(&encoded.bytes);
        assert_eq!(
            parsers::decode(&blocks, DecodeLimits::default())
                .unwrap()
                .entries,
            entries
        );
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        let mut namespaces = vec![n("Enabled"), scope.clone()];
        namespaces.sort_by(Name::quick_cmp);
        assert_eq!(decoded.namespaces, namespaces);
    }
}

// Independent pin-shaped inputs: AttributeExtensionOLeanEntry is a three-pointer
// structure; DataValue.ofName is constructor 2 and List uses nil 0 / cons 1.
// These intentionally do not call the writer or use its generated offsets.
fn attribute_names(values: Vec<Obj>) -> Obj {
    values.into_iter().rev().fold(Obj::mk_nat(0), |tail, head| {
        Obj::mk_ctor(1, vec![head, tail], &[])
    })
}

fn attribute_name(value: &Name) -> Obj {
    Obj::mk_ctor(2, vec![inject_name(value)], &[])
}

fn attribute_object(row: &ParserAttributeEntry) -> Obj {
    Obj::mk_ctor(
        0,
        vec![
            inject_name(&n("parserAttr")),
            inject_name(&row.declaration),
            attribute_names(vec![
                attribute_name(&row.attribute),
                attribute_name(&row.category),
            ]),
        ],
        &[],
    )
}

fn attribute_blocks(objects: &[Obj]) -> Vec<OpaqueExtensionBlock> {
    vec![OpaqueExtensionBlock {
        name: source_extensions::parser_attribute_extension_name(),
        entries: objects
            .iter()
            .map(|object| compact(object, 0).unwrap())
            .collect(),
    }]
}

fn attribute_row() -> ParserAttributeEntry {
    ParserAttributeEntry {
        attribute: n("sample_parser"),
        category: n("sample"),
        declaration: n("Lean.Parser.Category.sample"),
    }
}

#[test]
fn parser_attribute_rows_preserve_explicit_order_and_structural_names() {
    let rows = vec![
        ParserAttributeEntry {
            attribute: n("z_parser"),
            category: n("z"),
            declaration: n("Lean.Parser.Category.z"),
        },
        ParserAttributeEntry {
            attribute: Name::str(Name::anonymous(), "literal.dot_parser"),
            category: Name::str(Name::anonymous(), "literal.dot"),
            declaration: Name::str(Name::num(n("_private.Example"), 7), "category"),
        },
        attribute_row(),
    ];
    let independently_constructed = rows.iter().map(attribute_object).collect::<Vec<_>>();
    assert_eq!(
        source_extensions::decode_parser_attribute_entries(
            &attribute_blocks(&independently_constructed),
            DecodeLimits::default(),
        )
        .unwrap(),
        rows,
    );
    let metadata = SourceMetadata {
        parser_attributes: rows.clone(),
        ..SourceMetadata::default()
    };
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = assert_exact_budget(&metadata, *version);
        let blocks = blocks(&encoded.bytes);
        assert_eq!(
            parser_attributes::decode(&blocks, DecodeLimits::default()).unwrap(),
            rows,
        );
        let raw = blocks
            .iter()
            .find(|block| block.name == n("Lean.attributeExtension"))
            .unwrap();
        assert_eq!(raw.entries.len(), rows.len());
        let mut conversion = Conversion::new();
        for (payload, row) in raw.entries.iter().zip(&rows) {
            let object = materialize(payload, 0).unwrap();
            assert_eq!((object.obj_tag(), object.header().other), (0, 3));
            assert_eq!(
                conversion
                    .project_name(&object.try_ctor_child(0).unwrap())
                    .unwrap(),
                n("parserAttr"),
            );
            assert_eq!(
                conversion
                    .project_name(&object.try_ctor_child(1).unwrap())
                    .unwrap(),
                row.declaration,
            );
            let mut args = object.try_ctor_child(2).unwrap();
            for name in [&row.attribute, &row.category] {
                assert_eq!((args.obj_tag(), args.header().other), (1, 2));
                let value = args.try_ctor_child(0).unwrap();
                assert_eq!((value.obj_tag(), value.header().other), (2, 1));
                assert_eq!(
                    conversion
                        .project_name(&value.try_ctor_child(0).unwrap())
                        .unwrap(),
                    *name,
                );
                args = args.try_ctor_child(1).unwrap();
            }
            assert!(args.is_scalar() && args.unbox() == 0);
        }
        assert!(
            parsers::decode(&blocks, DecodeLimits::default())
                .unwrap()
                .is_empty()
        );
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert!(
            decoded.namespaces.is_empty(),
            "references do not register namespaces"
        );
        assert_eq!(decoded.uninterpreted, [n("Lean.attributeExtension")]);
    }

    let category_only = SourceMetadata {
        parsers: vec![ParserEntry {
            scope: None,
            kind: ParserEntryKind::Category {
                category: n("sample"),
                declaration: n("Lean.Parser.Category.sample"),
                behavior: LeadingIdentBehavior::Default,
            },
        }],
        ..SourceMetadata::default()
    };
    let encoded = encode(&category_only, 3, WriteBudget::default()).unwrap();
    assert!(
        parser_attributes::decode(&blocks(&encoded.bytes), DecodeLimits::default())
            .unwrap()
            .is_empty(),
        "a category row alone never fabricates an attribute registration",
    );
}

#[test]
fn malformed_parser_attribute_builders_refuse_the_complete_selected_journal() {
    let row = attribute_row();
    let names = || {
        vec![
            attribute_name(&row.attribute),
            attribute_name(&row.category),
        ]
    };
    let fields = || {
        vec![
            inject_name(&n("parserAttr")),
            inject_name(&row.declaration),
            attribute_names(names()),
        ]
    };
    let record = |arguments| {
        Obj::mk_ctor(
            0,
            vec![
                inject_name(&n("parserAttr")),
                inject_name(&row.declaration),
                arguments,
            ],
            &[],
        )
    };
    let malformed = vec![
        ("scalar row", Obj::mk_nat(0)),
        ("row tag", Obj::mk_ctor(1, fields(), &[])),
        (
            "row fields",
            Obj::mk_ctor(0, vec![inject_name(&n("parserAttr"))], &[]),
        ),
        ("row scalar payload", Obj::mk_ctor(0, fields(), &[1])),
        (
            "unknown builder",
            Obj::mk_ctor(
                0,
                vec![
                    inject_name(&n("otherBuilder")),
                    inject_name(&row.declaration),
                    attribute_names(names()),
                ],
                &[],
            ),
        ),
        (
            "qualified builder lookalike",
            Obj::mk_ctor(
                0,
                vec![
                    inject_name(&n("Lean.parserAttr")),
                    inject_name(&row.declaration),
                    attribute_names(names()),
                ],
                &[],
            ),
        ),
        ("empty arguments", record(Obj::mk_nat(0))),
        (
            "one argument",
            record(attribute_names(vec![attribute_name(&row.attribute)])),
        ),
        (
            "three arguments",
            record(attribute_names(vec![
                attribute_name(&row.attribute),
                attribute_name(&row.category),
                attribute_name(&n("extra")),
            ])),
        ),
        ("array arguments", record(Obj::mk_array(names()))),
        (
            "wrong DataValue",
            record(attribute_names(vec![
                Obj::mk_ctor(0, vec![Obj::mk_string("sample_parser")], &[]),
                attribute_name(&row.category),
            ])),
        ),
        (
            "DataValue fields",
            record(attribute_names(vec![
                Obj::mk_ctor(
                    2,
                    vec![inject_name(&row.attribute), inject_name(&row.category)],
                    &[],
                ),
                attribute_name(&row.category),
            ])),
        ),
        (
            "DataValue scalar payload",
            record(attribute_names(vec![
                Obj::mk_ctor(2, vec![inject_name(&row.attribute)], &[1]),
                attribute_name(&row.category),
            ])),
        ),
        (
            "non-nil tail",
            record(Obj::mk_ctor(
                1,
                vec![
                    attribute_name(&row.attribute),
                    Obj::mk_ctor(1, vec![attribute_name(&row.category), Obj::mk_nat(1)], &[]),
                ],
                &[],
            )),
        ),
        (
            "list scalar payload",
            record(Obj::mk_ctor(
                1,
                vec![
                    attribute_name(&row.attribute),
                    attribute_names(vec![attribute_name(&row.category)]),
                ],
                &[1],
            )),
        ),
    ];
    for (label, object) in malformed {
        let mut decoder = parser_attributes::Decoder::new(DecodeLimits::default());
        let error = decoder
            .decode(&attribute_blocks(&[attribute_object(&row), object]))
            .expect_err(label);
        assert!(!error.is_resource(), "{label}: {error}");
        assert!(
            matches!(decoder.decode(&[]), Err(DecodeError::Shape { .. })),
            "{label}"
        );
    }
    for field in 0..3 {
        let mut row = row.clone();
        match field {
            0 => row.attribute = Name::anonymous(),
            1 => row.category = Name::anonymous(),
            2 => row.declaration = Name::anonymous(),
            _ => unreachable!(),
        }
        assert!(
            parser_attributes::decode(
                &attribute_blocks(&[attribute_object(&row)]),
                DecodeLimits::default()
            )
            .is_err()
        );
        assert!(matches!(
            encode(
                &SourceMetadata {
                    parser_attributes: vec![row],
                    ..SourceMetadata::default()
                },
                3,
                WriteBudget::default()
            ),
            Err(WriteError::Contract { .. }),
        ));
    }
    let valid = attribute_blocks(&[attribute_object(&row)]);
    assert!(
        parser_attributes::decode(
            &[valid[0].clone(), valid[0].clone()],
            DecodeLimits::default()
        )
        .is_err()
    );
    let lookalike = OpaqueExtensionBlock {
        name: Name::str(Name::anonymous(), "Lean.attributeExtension"),
        entries: vec![vec![0]],
    };
    assert!(
        parser_attributes::decode(&[lookalike], DecodeLimits::default())
            .unwrap()
            .is_empty()
    );
}

#[test]
fn parser_attribute_rows_and_list_cells_share_cumulative_decoder_budgets() {
    let input = attribute_blocks(&[attribute_object(&attribute_row())]);
    let bytes = input[0].entries[0].len();
    let objects = audit(&input[0].entries[0], 0).unwrap().objects;
    let exact = DecodeLimits {
        max_entries: 3,
        max_bytes: bytes,
        max_objects: objects,
        ..DecodeLimits::default()
    };
    let mut decoder = parser_attributes::Decoder::new(exact);
    assert_eq!(decoder.decode(&input).unwrap(), [attribute_row()]);
    assert_eq!(decoder.remaining_limits().max_entries, 0);
    assert_eq!(decoder.remaining_limits().max_bytes, 0);
    assert_eq!(decoder.remaining_limits().max_objects, 0);
    for limits in [
        DecodeLimits {
            max_entries: 2,
            ..exact
        },
        DecodeLimits {
            max_bytes: bytes - 1,
            ..exact
        },
        DecodeLimits {
            max_objects: objects - 1,
            ..exact
        },
    ] {
        let mut decoder = parser_attributes::Decoder::new(limits);
        assert!(decoder.decode(&input).unwrap_err().is_resource());
        assert!(decoder.decode(&[]).unwrap_err().is_resource());
    }
    let mut decoder = parser_attributes::Decoder::new(DecodeLimits {
        max_entries: 6,
        max_bytes: bytes * 2,
        max_objects: objects * 2,
        ..exact
    });
    for _ in 0..2 {
        assert_eq!(decoder.decode(&input).unwrap(), [attribute_row()]);
    }
    assert!(decoder.decode(&input).unwrap_err().is_resource());
}

#[test]
fn malformed_parser_names_and_duplicate_meta_tags_refuse() {
    let anonymous = Name::anonymous();
    let kinds = [
        ParserEntryKind::Kind(anonymous.clone()),
        ParserEntryKind::Category {
            category: n("term"),
            declaration: anonymous.clone(),
            behavior: LeadingIdentBehavior::Default,
        },
        ParserEntryKind::Parser {
            category: anonymous.clone(),
            declaration: n("parser"),
            priority: 1000,
        },
    ];
    for kind in kinds {
        let metadata = SourceMetadata {
            parsers: vec![ParserEntry { scope: None, kind }],
            ..SourceMetadata::default()
        };
        assert!(matches!(
            encode(&metadata, 3, WriteBudget::default()),
            Err(WriteError::Contract { .. })
        ));
    }
    for metadata in [
        SourceMetadata {
            parsers: vec![ParserEntry {
                scope: Some(anonymous.clone()),
                kind: ParserEntryKind::Token("x".into()),
            }],
            ..SourceMetadata::default()
        },
        SourceMetadata {
            meta: vec![n("a"), n("a")],
            ..SourceMetadata::default()
        },
        SourceMetadata {
            decl_meta: vec![anonymous],
            ..SourceMetadata::default()
        },
    ] {
        assert!(matches!(
            encode(&metadata, 3, WriteBudget::default()),
            Err(WriteError::Contract { .. })
        ));
    }
}

fn function(name: Name, params: Vec<IrParam>) -> IrDecl {
    IrDecl::Function {
        name,
        params,
        result: IrType::Object,
        body: IrBody {
            stmts: vec![IrStmt::VDecl {
                x: 31,
                ty: IrType::Object,
                expr: IrExpr::Lit(IrLit::Str("shared λ parser token".into())),
            }],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(31))),
        },
        sorry_dep: None,
    }
}

fn executable_metadata() -> SourceMetadata {
    let first = function(
        n("Parser.definition"),
        vec![IrParam {
            x: 7,
            borrow: true,
            ty: IrType::Object,
        }],
    );
    let helper = function(Name::str(Name::num(n("Parser"), 12), "_closed"), vec![]);
    let runtime = IrDecl::Extern {
        name: n("Runtime.definition"),
        params: vec![],
        result: IrType::Object,
        entries: vec![IrExternEntry::Opaque],
    };
    SourceMetadata {
        meta: vec![first.name().clone()],
        decl_meta: vec![helper.name().clone(), first.name().clone()],
        compiler_signatures: [&runtime, &helper, &first]
            .into_iter()
            .map(|decl| CompilerSignature::from_ir(decl, false))
            .collect(),
        meta_ir: vec![first, helper],
        ..SourceMetadata::default()
    }
}

#[test]
fn logical_companions_embed_full_meta_bodies_and_keep_runtime_headers_opaque() {
    let metadata = executable_metadata();
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = assert_exact_budget(&metadata, *version);
        let blocks = blocks(&encoded.bytes);
        let ir = decode_ir(&blocks, IrDecodeLimits::default()).unwrap();
        let mut expected = metadata.meta_ir.clone();
        expected.push(IrDecl::Extern {
            name: n("Runtime.definition"),
            params: vec![],
            result: IrType::Object,
            entries: vec![IrExternEntry::Opaque],
        });
        expected.sort_by(|left, right| left.name().quick_cmp(right.name()));
        assert_eq!(ir.decls, expected);
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert_eq!(decoded.meta, metadata.meta);
        let mut expected_closure = metadata.decl_meta.clone();
        expected_closure.sort_by(Name::quick_cmp);
        assert_eq!(decoded.decl_meta, expected_closure);
        let spelling = source_extensions::meta_extension_name().to_display_string();
        assert_ne!(
            source_extensions::meta_extension_name(),
            n(&spelling),
            "private index must remain numeric"
        );
    }
}

#[test]
fn embedded_meta_requires_exact_unique_compiler_signatures() {
    for mutation in 0..6 {
        let mut metadata = executable_metadata();
        match mutation {
            0 => metadata.compiler_signatures.clear(),
            1 => metadata.meta_ir.push(metadata.meta_ir[0].clone()),
            2 => metadata.compiler_signatures[2].result = IrType::UInt64,
            3 => metadata.compiler_signatures[2].params[0].borrow = false,
            4 => metadata.compiler_signatures[2].params[0].x += 1,
            5 => metadata.meta_ir[0] = function(Name::anonymous(), vec![]),
            _ => unreachable!(),
        }
        assert!(
            matches!(
                encode(&metadata, 3, WriteBudget::default()),
                Err(WriteError::Contract { .. })
            ),
            "mutation {mutation}"
        );
    }
}

#[test]
fn empty_parser_and_meta_metadata_retains_basic_module_bytes() {
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        assert_eq!(
            encode(&SourceMetadata::default(), *version, WriteBudget::default())
                .unwrap()
                .bytes,
            encode_module(input(), header(*version), WriteBudget::default())
                .unwrap()
                .bytes,
        );
    }
}

#[test]
fn actual_pinned_parser_and_phase_journals_survive_fresh_emission() {
    let Some(library) = std::env::var_os("FLN_REFERENCE_LIB").map(std::path::PathBuf::from) else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "pinned Reference artifacts required"
        );
        eprintln!("SKIP: set FLN_REFERENCE_LIB to the pinned lib/lean");
        return;
    };
    let parts = ["olean", "olean.server", "olean.private"].map(|suffix| {
        let bytes = std::fs::read(library.join(format!("Init/Notation.{suffix}"))).unwrap();
        fln_olean::pin::check_pinned_header(&bytes).unwrap();
        bytes
    });
    let wanted = [
        parsers::extension_name(),
        source_extensions::parser_attribute_extension_name(),
        source_extensions::meta_extension_name(),
        source_extensions::decl_meta_extension_name(),
    ];
    let captured = OleanView::parse_with_dependencies(&parts[2], &[&parts[0], &parts[1]])
        .unwrap()
        .selected_extension_payloads(WalkBudget::default(), 64 << 20, |name| {
            wanted.contains(name)
        })
        .unwrap()
        .into_iter()
        .filter_map(|block| {
            block.entries.map(|entries| OpaqueExtensionBlock {
                name: block.name,
                entries,
            })
        })
        .collect::<Vec<_>>();
    let parser = parsers::decode(&captured, DecodeLimits::default()).unwrap();
    let attributes = parser_attributes::decode(&captured, DecodeLimits::default()).unwrap();
    let phase = source_extensions::decode(&captured, DecodeLimits::default()).unwrap();
    assert!(
        !parser.entries.is_empty(),
        "the pin must exercise actual exported parser rows"
    );
    assert!(
        !phase.meta.is_empty(),
        "the pin must exercise actual meta annotations"
    );
    assert!(
        !phase.decl_meta.is_empty(),
        "the private artifact must record its executable closure"
    );
    assert!(
        attributes.contains(&ParserAttributeEntry {
            attribute: n("rawStx_parser"),
            category: n("rawStx"),
            declaration: n("Lean.Parser.Category.rawStx"),
        }),
        "Init.Notation must retain its declared rawStx parser attribute",
    );
    let metadata = SourceMetadata {
        parsers: parser.entries,
        parser_attributes: attributes,
        meta: phase.meta,
        decl_meta: phase.decl_meta,
        ..SourceMetadata::default()
    };
    let emitted = encode(&metadata, 3, WriteBudget::default()).unwrap();
    let emitted = blocks(&emitted.bytes);
    assert_eq!(
        parsers::decode(&emitted, DecodeLimits::default())
            .unwrap()
            .entries,
        metadata.parsers
    );
    assert_eq!(
        parser_attributes::decode(&emitted, DecodeLimits::default()).unwrap(),
        metadata.parser_attributes,
    );
    let decoded = source_extensions::decode(&emitted, DecodeLimits::default()).unwrap();
    assert_eq!(decoded.meta, metadata.meta);
    assert_eq!(decoded.decl_meta, metadata.decl_meta);
}
