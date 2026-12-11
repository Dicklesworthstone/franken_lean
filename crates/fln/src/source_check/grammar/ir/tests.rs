//! These cells execute emitted code on Golem, including after logical-module
//! serialization. Constructed descriptions test the data compiler; the separate
//! admission cell binds that compiler to council-checked private/public views.

use super::*;
use crate::imported_ir::{VerifiedPartition, compile, compile_callable};
use crate::{Budget, Engine, EngineAdmissionLimits, KVMap, Outcome};
use fln_env::constants::AxiomVal;
use fln_kernel::Declaration;
use fln_olean::ir::{IrDecodeLimits, IrParam, decode_ir};
use fln_olean::region::{OleanView, WalkBudget};
use fln_olean::write::source::{
    CompilerSignature, SourceMetadata, encode_module_with_source_metadata,
};
use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};
use fln_rt::convert::Conversion;
use fln_rt::obj::Obj;
use fln_vm::interpreter::{ExecutionLimits, VmExit};
use std::sync::{Arc, OnceLock};

fn syntax(spelling: &str, descr: Descr) -> SyntaxDecl {
    SyntaxDecl {
        module: name("ParserCode"),
        decl: name(spelling),
        category: Some(name("term")),
        leading: true,
        priority: 1000,
        scope: None,
        descr,
    }
}

fn module(declarations: Vec<SyntaxDecl>) -> NativeSyntaxModule {
    NativeSyntaxModule {
        declarations: declarations.into_iter().map(Arc::new).collect(),
        ..NativeSyntaxModule::default()
    }
}

fn code(description: Descr) -> Vec<IrDecl> {
    compile_descriptions(
        &module(vec![syntax("ParserCode.entry", description)]),
        &BTreeMap::new(),
        Limits::default(),
    )
    .unwrap()
    .declarations
}

fn returned(outcome: Outcome<VmExit>) -> Obj {
    match outcome {
        Outcome::Complete(VmExit::Returned(completed)) => completed.value,
        other => panic!("generated parser data must execute: {other:?}"),
    }
}

/// Closed parser data uses constructor/literal instructions only. The VM
/// lowers packed scalar storage through its reviewed native word conversions;
/// those helpers are not executable parser callbacks or imported user code.
fn scalar_storage_helpers(declarations: &[IrDecl]) -> BTreeSet<&'static str> {
    let mut helpers = BTreeSet::new();
    for declaration in declarations {
        let IrDecl::Function {
            params,
            result,
            body,
            ..
        } = declaration
        else {
            panic!("closed parser data must not declare an extern")
        };
        assert!(params.is_empty());
        assert_eq!(*result, IrType::Object);
        assert!(matches!(body.terminal.as_ref(), IrTerminal::Ret(_)));
        for statement in &body.stmts {
            match statement {
                IrStmt::VDecl {
                    ty: IrType::UInt64,
                    expr: IrExpr::Lit(IrLit::Num(_)),
                    ..
                } => {
                    helpers.insert("extern:UInt64.ofNat");
                }
                IrStmt::VDecl {
                    expr: IrExpr::Ctor { .. } | IrExpr::Lit(_),
                    ..
                } => {}
                IrStmt::SSet {
                    ty: IrType::UInt64, ..
                } => {
                    helpers.insert("extern:UInt64.toNat");
                }
                IrStmt::SSet {
                    ty: IrType::UInt8, ..
                } => {
                    helpers.insert("extern:UInt8.toNat");
                }
                other => panic!("closed parser data contains a non-data instruction: {other:?}"),
            }
        }
    }
    helpers
}

fn execute(declarations: &[IrDecl], entry: &Name) -> Obj {
    let users = declarations
        .iter()
        .map(|decl| decl.name().clone())
        .collect();
    let input = IrModule {
        decls: declarations.to_vec(),
        ..IrModule::default()
    };
    let compiled = compile(
        &[input],
        entry,
        &[],
        &VerifiedPartition::user_fixture(),
        &users,
        Default::default(),
    )
    .unwrap();
    assert!(
        compiled
            .reference_functions()
            .iter()
            .all(|function| users.contains(&function.name))
    );
    assert_eq!(
        compiled
            .native_externs()
            .iter()
            .map(String::as_str)
            .collect::<BTreeSet<_>>(),
        scalar_storage_helpers(declarations),
    );
    returned(compiled.execute(ExecutionLimits::default(), None).outcome)
}

/// Read the actual packed Bool byte through Golem's scalar projection path.
/// No padding bytes are inspected or assumed initialized by a native test.
fn packed_bool(object: &Obj, object_fields: usize) -> bool {
    let entry = name("ParserCode.readBool");
    let input = IrModule {
        decls: vec![IrDecl::Function {
            name: entry.clone(),
            params: vec![IrParam {
                x: 1,
                borrow: false,
                ty: IrType::Object,
            }],
            result: IrType::UInt8,
            body: IrBody {
                stmts: vec![
                    IrStmt::VDecl {
                        x: 2,
                        ty: IrType::UInt8,
                        expr: IrExpr::SProj {
                            n: object_fields as u64,
                            offset: 0,
                            x: 1,
                        },
                    },
                    IrStmt::Dec {
                        x: 1,
                        n: 1,
                        checked: false,
                        persistent: false,
                    },
                ],
                terminal: Box::new(IrTerminal::Ret(IrArg::Var(2))),
            },
            sorry_dep: None,
        }],
        ..IrModule::default()
    };
    let callable = compile_callable(
        &[input],
        &entry,
        &VerifiedPartition::user_fixture(),
        &BTreeSet::from([entry.clone()]),
        Default::default(),
    )
    .unwrap();
    let value = returned(
        callable
            .execute(vec![object.clone_ref()], ExecutionLimits::default(), None)
            .outcome,
    );
    assert!(value.is_scalar());
    match value.unbox() {
        0 => false,
        1 => true,
        other => panic!("the Bool carrier must be exactly 0 or 1, found {other}"),
    }
}

fn tag(object: &Obj, variant: &str, object_fields: usize) {
    let expected = PARSER_DESCR_CONSTRUCTOR_FIELDS
        .iter()
        .position(|(constructor, _)| constructor.rsplit('.').next() == Some(variant))
        .unwrap();
    assert!(!object.is_scalar());
    assert_eq!(object.obj_tag(), expected);
    assert_eq!(usize::from(object.header().other), object_fields);
}

fn child(object: &Obj, index: usize) -> Obj {
    object.try_ctor_child(index).unwrap()
}

fn text(object: &Obj, expected: &str) {
    let (size, _, _, bytes) = object.try_borrow_string_view().unwrap();
    assert_eq!(&bytes[..size - 1], expected.as_bytes());
}

fn natural(object: &Obj, expected: u32) {
    assert_eq!(
        fln_vm::interpreter::nat_decimal(object).unwrap(),
        expected.to_string()
    );
}

fn quoted_name(object: &Obj, expected: &Name) {
    // Conversion independently checks every stored hash against the structural
    // Name. A children-only graph must not make the cached-field test pass.
    assert_eq!(Conversion::new().project_name(object).unwrap(), *expected);
    let mut cursor = object.clone_ref();
    let mut component = expected.clone();
    while !component.is_anonymous() {
        let bytes = usize::from(cursor.header().other) * std::mem::size_of::<usize>();
        assert_eq!(cursor.try_ctor_scalar_u64(bytes), Some(component.hash()));
        cursor = child(&cursor, 0);
        component = component.parent();
    }
    assert!(cursor.is_scalar());
    assert_eq!(cursor.unbox(), 0);
}

fn expect(object: &Obj, description: &Descr) {
    match description {
        Descr::Const(parser) => {
            tag(object, "const", 1);
            quoted_name(&child(object, 0), parser);
        }
        Descr::Unary(parser, body) => {
            tag(object, "unary", 2);
            quoted_name(&child(object, 0), parser);
            expect(&child(object, 1), body);
        }
        Descr::Binary(parser, left, right) => {
            tag(object, "binary", 3);
            quoted_name(&child(object, 0), parser);
            expect(&child(object, 1), left);
            expect(&child(object, 2), right);
        }
        Descr::Node { kind, prec, body } => {
            tag(object, "node", 3);
            quoted_name(&child(object, 0), kind);
            natural(&child(object, 1), *prec);
            expect(&child(object, 2), body);
        }
        Descr::TrailingNode {
            kind,
            prec,
            lhs_prec,
            body,
        } => {
            tag(object, "trailingNode", 4);
            quoted_name(&child(object, 0), kind);
            natural(&child(object, 1), *prec);
            natural(&child(object, 2), *lhs_prec);
            expect(&child(object, 3), body);
        }
        Descr::Symbol(value) => {
            tag(object, "symbol", 1);
            text(&child(object, 0), value);
        }
        Descr::NonReservedSymbol(value, include_ident) => {
            tag(object, "nonReservedSymbol", 1);
            text(&child(object, 0), value);
            assert_eq!(packed_bool(object, 1), *include_ident);
        }
        Descr::Cat(category, prec) => {
            tag(object, "cat", 2);
            quoted_name(&child(object, 0), category);
            natural(&child(object, 1), *prec);
        }
        Descr::Parser(_) => panic!("expected descriptions must have data aliases expanded"),
        Descr::NodeWithAntiquot(antiquot, kind, body) => {
            tag(object, "nodeWithAntiquot", 3);
            text(&child(object, 0), antiquot);
            quoted_name(&child(object, 1), kind);
            expect(&child(object, 2), body);
        }
        Descr::SepBy {
            item,
            separator,
            parser,
            trailing,
            at_least_one,
        } => {
            tag(object, if *at_least_one { "sepBy1" } else { "sepBy" }, 3);
            expect(&child(object, 0), item);
            text(&child(object, 1), separator);
            expect(&child(object, 2), parser);
            assert_eq!(packed_bool(object, 3), *trailing);
        }
        Descr::UnicodeSymbol(value, ascii, preserve) => {
            tag(object, "unicodeSymbol", 2);
            text(&child(object, 0), value);
            text(&child(object, 1), ascii);
            assert_eq!(packed_bool(object, 2), *preserve);
        }
    }
}

#[test]
fn every_supported_description_executes_with_cached_names_and_packed_booleans() {
    let unusual = Name::str(Name::num(name("ParserCode"), u64::MAX), "dotted.λ");
    let symbol = || Box::new(Descr::Symbol("token\0λ".into()));
    let descriptions = [
        Descr::Const(unusual.clone()),
        Descr::Const(Name::anonymous()),
        Descr::Unary(unusual.clone(), symbol()),
        Descr::Binary(
            unusual.clone(),
            symbol(),
            Box::new(Descr::Cat(name("term"), 17)),
        ),
        Descr::Node {
            kind: unusual.clone(),
            prec: u32::MAX,
            body: symbol(),
        },
        Descr::TrailingNode {
            kind: unusual.clone(),
            prec: 31,
            lhs_prec: 32,
            body: symbol(),
        },
        Descr::Symbol("plain".into()),
        Descr::NonReservedSymbol("word".into(), true),
        Descr::NonReservedSymbol("word".into(), false),
        Descr::Cat(name("term"), 0),
        Descr::NodeWithAntiquot("hole".into(), unusual, symbol()),
        Descr::SepBy {
            item: symbol(),
            separator: ",".into(),
            parser: symbol(),
            trailing: true,
            at_least_one: false,
        },
        Descr::SepBy {
            item: symbol(),
            separator: ";".into(),
            parser: symbol(),
            trailing: false,
            at_least_one: true,
        },
        Descr::UnicodeSymbol("→".into(), "->".into(), true),
        Descr::UnicodeSymbol("λ".into(), "fun".into(), false),
    ];
    for description in descriptions {
        let declarations = code(description.clone());
        assert_eq!(
            declarations.len(),
            1,
            "nullary object data needs no boxed adapter"
        );
        assert!(
            declarations
                .iter()
                .all(|declaration| declaration.callees().is_empty())
        );
        expect(
            &execute(&declarations, &name("ParserCode.entry")),
            &description,
        );
    }
}

#[test]
fn local_and_imported_aliases_inline_into_an_independently_executable_closure() {
    let imported = syntax("Other.alias", Descr::Symbol("imported".into()));
    let own = module(vec![
        syntax(
            "ParserCode.entry",
            Descr::Binary(
                name("andthen"),
                Box::new(Descr::Parser(name("ParserCode.alias"))),
                Box::new(Descr::Parser(imported.decl.clone())),
            ),
        ),
        syntax("ParserCode.alias", Descr::Parser(imported.decl.clone())),
    ]);
    let declarations = compile_descriptions(
        &own,
        &BTreeMap::from([(imported.decl.clone(), imported)]),
        Limits::default(),
    )
    .unwrap()
    .declarations;
    assert_eq!(declarations.len(), own.declarations.len());
    assert!(
        declarations
            .iter()
            .all(|declaration| declaration.callees().is_empty())
    );
    let entry = declarations
        .iter()
        .find(|declaration| declaration.name() == &name("ParserCode.entry"))
        .unwrap()
        .clone();
    let expected = Descr::Binary(
        name("andthen"),
        Box::new(Descr::Symbol("imported".into())),
        Box::new(Descr::Symbol("imported".into())),
    );
    // Its owning alias and the imported module are deliberately absent here:
    // full data expansion, not an invented extern promise, supplies the value.
    expect(&execute(&[entry], &name("ParserCode.entry")), &expected);
}

#[test]
fn alias_cycles_missing_origins_and_expansion_limits_return_no_partial_code() {
    let alias = syntax("Other.alias", Descr::Parser(name("ParserCode.entry")));
    let own = module(vec![syntax(
        "ParserCode.entry",
        Descr::Parser(alias.decl.clone()),
    )]);
    assert!(matches!(
        compile_descriptions(&own, &BTreeMap::new(), Limits::default()),
        Err(EngineExecutionError::NotImplemented { .. })
    ));
    assert!(matches!(
        compile_descriptions(
            &own,
            &BTreeMap::from([(alias.decl.clone(), alias)]),
            Limits::default()
        ),
        Err(EngineExecutionError::NotImplemented { .. })
    ));

    let mut imported = BTreeMap::new();
    let mut previous = name("Other.base");
    imported.insert(
        previous.clone(),
        syntax("Other.base", Descr::Symbol("leaf".into())),
    );
    for index in 0..16 {
        let current = format!("Other.alias{index}");
        let declaration = syntax(
            &current,
            Descr::Binary(
                name("andthen"),
                Box::new(Descr::Parser(previous.clone())),
                Box::new(Descr::Parser(previous)),
            ),
        );
        previous = declaration.decl.clone();
        imported.insert(previous.clone(), declaration);
    }
    let own = module(vec![syntax("ParserCode.entry", Descr::Parser(previous))]);
    assert!(matches!(
        compile_descriptions(
            &own,
            &imported,
            Limits {
                max_nodes: 2000,
                ..Limits::default()
            }
        ),
        Err(EngineExecutionError::SourceScopeLimit { .. })
    ));
    for limits in [
        Limits {
            max_nodes: 0,
            ..Limits::default()
        },
        Limits {
            max_depth: 0,
            ..Limits::default()
        },
        Limits {
            max_bytes: 0,
            ..Limits::default()
        },
    ] {
        assert!(matches!(
            compile_descriptions(
                &module(vec![syntax(
                    "ParserCode.entry",
                    Descr::Symbol("payload".into())
                )]),
                &BTreeMap::new(),
                limits
            ),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
}

#[test]
fn executable_parser_data_survives_source_metadata_serialization() {
    let description = Descr::Node {
        kind: name("ParserCode.entry"),
        prec: 47,
        body: Box::new(Descr::NonReservedSymbol("persisted".into(), true)),
    };
    let declarations = code(description.clone());
    let metadata = SourceMetadata {
        meta: vec![name("ParserCode.entry")],
        decl_meta: vec![name("ParserCode.entry")],
        compiler_signatures: declarations
            .iter()
            .map(|declaration| CompilerSignature::from_ir(declaration, false))
            .collect(),
        meta_ir: declarations.clone(),
        ..SourceMetadata::default()
    };
    let encoded = encode_module_with_source_metadata(
        ModuleWriteInput {
            is_module: false,
            imports: &[],
            constants: &[],
            extra_const_names: &[],
        },
        &metadata,
        OleanWriteHeader {
            version: fln_olean::format::OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
        },
        WriteBudget::default(),
    )
    .unwrap();
    let blocks = OleanView::parse(&encoded.bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 1 << 20)
        .unwrap();
    let replay = decode_ir(&blocks, IrDecodeLimits::default()).unwrap();
    assert_eq!(replay.decls, declarations);
    assert!(replay.initializers.is_empty());
    // The logical artifact also contains phase/signature extensions. Decode
    // those as source metadata, rather than misclassifying them as IR effects.
    let annotations = fln_olean::source_extensions::decode(&blocks, Default::default()).unwrap();
    assert_eq!(annotations.meta, metadata.meta);
    assert_eq!(annotations.decl_meta, metadata.decl_meta);
    expect(
        &execute(&replay.decls, &name("ParserCode.entry")),
        &description,
    );
}

fn admit(base: &Engine, candidates: &[Declaration]) -> Engine {
    base.admit_declarations(
        candidates,
        &KVMap::new(),
        EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
    )
    .unwrap()
    .into_complete()
    .unwrap()
    .engine
}

fn base() -> &'static Engine {
    static BASE: OnceLock<Engine> = OnceLock::new();
    BASE.get_or_init(|| {
        let mut candidates = vec![
            fln_elab::seed::nat_inductive_seed_declaration(),
            fln_elab::seed::string_seed_declaration(),
            fln_elab::seed::bool_seed_declaration(),
        ];
        candidates.extend(crate::imported_parsers::fixture_declarations());
        admit(&Engine::builder().build_empty(), &candidates)
    })
}

#[test]
fn compilation_requires_the_exact_checked_private_body_and_public_interface() {
    let declaration = syntax(
        "ParserCode.entry",
        Descr::Node {
            kind: name("ParserCode.entry"),
            prec: 0,
            body: Box::new(Descr::Symbol("checked".into())),
        },
    );
    let candidate = super::super::declarations::generate_with_meta(
        &declaration,
        base().environment(),
        Default::default(),
        &BTreeSet::new(),
    )
    .unwrap();
    let Declaration::Defn(definition) = &candidate else {
        panic!()
    };
    let signature = Declaration::Axiom(AxiomVal {
        base: definition.base.clone(),
        is_unsafe: false,
    });
    let private = admit(base(), std::slice::from_ref(&candidate));
    let public = admit(base(), &[signature]);
    let exposed = admit(base(), &[candidate]);
    let own = module(vec![declaration.clone()]);
    let declarations = compile_module_parser_ir(
        private.environment(),
        Some(public.environment()),
        &own,
        &BTreeMap::new(),
        Limits::default(),
    )
    .unwrap()
    .declarations;
    expect(
        &execute(&declarations, &name("ParserCode.entry")),
        &declaration.descr,
    );
    let exposed_declarations = compile_module_parser_ir(
        private.environment(),
        Some(exposed.environment()),
        &own,
        &BTreeMap::new(),
        Limits::default(),
    )
    .expect("explicit exposure permits the exact independently checked definition")
    .declarations;
    assert_eq!(
        exposed_declarations, declarations,
        "an opaque signature and the exact exposed definition compile the same parser data",
    );
    let forged_declaration = syntax(
        "ParserCode.entry",
        Descr::Node {
            kind: name("ParserCode.entry"),
            prec: 0,
            body: Box::new(Descr::Symbol("different".into())),
        },
    );
    let changed = super::super::declarations::generate_with_meta(
        &forged_declaration,
        base().environment(),
        Default::default(),
        &BTreeSet::new(),
    )
    .unwrap();
    let changed = admit(base(), &[changed]);
    let forged = module(vec![forged_declaration]);
    assert!(
        matches!(
            compile_module_parser_ir(
                private.environment(),
                Some(public.environment()),
                &forged,
                &BTreeMap::new(),
                Limits::default(),
            ),
            Err(EngineExecutionError::NotImplemented { .. })
        ),
        "a same-name descriptor cannot replace the admitted implementation"
    );
    for (private, public) in [
        (private.environment(), changed.environment()),
        (changed.environment(), changed.environment()),
        (changed.environment(), exposed.environment()),
    ] {
        assert!(
            matches!(
                compile_module_parser_ir(
                    private,
                    Some(public),
                    &own,
                    &BTreeMap::new(),
                    Limits::default(),
                ),
                Err(EngineExecutionError::NotImplemented { .. })
            ),
            "an exposed definition cannot replace either exact checked parser body",
        );
    }
}

#[test]
fn checked_category_marker_executes_as_tagged_scalar_after_artifact_round_trip() {
    use fln_elab::inductive::{ConstructorSpec, InductiveSpec, inductive_declaration};
    let category_type = inductive_declaration(
        &InductiveSpec {
            name: name("Lean.Parser.Category"),
            level_params: Vec::new(),
            parameters: Vec::new(),
            indices: Vec::new(),
            constructors: vec![ConstructorSpec {
                name: name("mk"),
                fields: Vec::new(),
                result_indices: Vec::new(),
            }],
            result_level: fln_core::level::Level::one(),
        },
        Default::default(),
    )
    .unwrap();
    let base = admit(base(), &[category_type]);
    let category = name("compiledCategory");
    let quotation = super::super::categories::quotation(
        &name("ParserCode"),
        &name("ParserCode.compiledCategory.quot"),
        &category,
    )
    .unwrap();
    let marker =
        super::super::categories::definition(&category, base.environment(), Default::default())
            .unwrap();
    let owner = marker.base.name.clone();
    let candidates = vec![
        super::super::declarations::generate_with_meta(
            &quotation,
            base.environment(),
            Default::default(),
            &BTreeSet::new(),
        )
        .unwrap(),
        Declaration::Defn(marker),
    ];
    let signatures: Vec<_> = candidates
        .iter()
        .map(|candidate| {
            let Declaration::Defn(value) = candidate else {
                panic!()
            };
            Declaration::Axiom(AxiomVal {
                base: value.base.clone(),
                is_unsafe: false,
            })
        })
        .collect();
    let private = admit(&base, &candidates);
    let public = admit(&base, &signatures);
    let mut own = module(vec![quotation]);
    own.categories
        .insert(category, fln_parse::extensions::IdentBehavior::Default);
    let compiled = compile_module_parser_ir(
        private.environment(),
        Some(public.environment()),
        &own,
        &BTreeMap::new(),
        Limits::default(),
    )
    .unwrap();
    let marker = compiled
        .declarations
        .iter()
        .find(|declaration| declaration.name() == &owner)
        .unwrap();
    assert!(
        matches!(marker, IrDecl::Function { params, result: IrType::Tagged, .. } if params.is_empty())
    );
    assert!(marker.callees().is_empty());
    let metadata = SourceMetadata {
        meta: vec![owner.clone()],
        decl_meta: vec![owner.clone()],
        compiler_signatures: vec![CompilerSignature::from_ir(marker, false)],
        meta_ir: vec![marker.clone()],
        ..SourceMetadata::default()
    };
    let encoded = encode_module_with_source_metadata(
        ModuleWriteInput {
            is_module: false,
            imports: &[],
            constants: &[],
            extra_const_names: &[],
        },
        &metadata,
        OleanWriteHeader {
            version: fln_olean::format::OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
        },
        WriteBudget::default(),
    )
    .unwrap();
    let blocks = OleanView::parse(&encoded.bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 1 << 20)
        .unwrap();
    let replay = decode_ir(&blocks, IrDecodeLimits::default()).unwrap();
    assert_eq!(replay.decls, vec![marker.clone()]);
    let executable = compile(
        &[replay],
        &owner,
        &[],
        &VerifiedPartition::user_fixture(),
        &BTreeSet::from([owner.clone()]),
        Default::default(),
    )
    .unwrap();
    assert!(executable.native_externs().is_empty());
    let value = returned(executable.execute(ExecutionLimits::default(), None).outcome);
    assert!(value.is_scalar());
    assert_eq!(value.unbox(), 0);

    for limits in [
        Limits {
            max_nodes: compiled.work - 1,
            max_bytes: compiled.bytes,
            ..Limits::default()
        },
        Limits {
            max_nodes: compiled.work,
            max_bytes: compiled.bytes - 1,
            ..Limits::default()
        },
    ] {
        assert!(matches!(
            compile_descriptions(&own, &BTreeMap::new(), limits),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
}

#[test]
fn compiler_reports_replayable_exact_work_and_byte_allowances() {
    let own = module(vec![syntax(
        "ParserCode.entry",
        Descr::Node {
            kind: name("ParserCode.entry"),
            prec: 0,
            body: Box::new(Descr::NonReservedSymbol("bounded".into(), true)),
        },
    )]);
    let compiled = compile_descriptions(&own, &BTreeMap::new(), Limits::default()).unwrap();
    assert!(compiled.work > 0 && compiled.bytes > 0);
    let exact = Limits {
        max_nodes: compiled.work,
        max_bytes: compiled.bytes,
        ..Limits::default()
    };
    let replay = compile_descriptions(&own, &BTreeMap::new(), exact).unwrap();
    assert_eq!(replay.declarations, compiled.declarations);
    assert_eq!((replay.work, replay.bytes), (compiled.work, compiled.bytes));
    for smaller in [
        Limits {
            max_nodes: exact.max_nodes - 1,
            ..exact
        },
        Limits {
            max_bytes: exact.max_bytes - 1,
            ..exact
        },
    ] {
        assert!(matches!(
            compile_descriptions(&own, &BTreeMap::new(), smaller),
            Err(EngineExecutionError::SourceScopeLimit { .. })
        ));
    }
}
