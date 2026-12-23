//! Native parser artifacts survive fresh council admission without provider source.

#![forbid(unsafe_code)]

use super::*;
use fln::OleanWriteBudget;
use fln::imported_parsers::ParserRegistryLimits;
use fln::source_check::modules::{
    SourceModuleArtifact, SourceModuleBuild, SourceModuleBuildError, SourceModuleCheckError,
    SourceModuleIrError, SourceModuleIrLimits,
};
use fln_olean::ir::{IrDecl, IrModule, IrType};
use fln_olean::region::{OleanView, OpaqueExtensionBlock};
use fln_olean::source_extensions::{
    self, DecodeLimits, OriginalConstKind, parsers::ParserEntryKind,
};
use fln_parse::command_scope::ScopeCommand;
use fln_parse::extensions::{FileGrammar, with_grammar};
use fln_syntax::tree::Syntax;
use std::collections::{BTreeMap, BTreeSet};

const CONSUMER: &str = r#"module
prelude
public import Library
namespace Consumer
public syntax word := Library.wordSyntax
syntax:51 (name := wrapped) "artifactWrapper% " word : term
public def passthrough (value : Nat) : Nat := value
public def proofOnly (_proof : Eq word word) (value : Nat) : Nat := value
end Consumer
"#;

fn compile(
    session: &mut SourceModuleSession,
    files: &[(&str, &str)],
) -> Result<Outcome<SourceModuleBuild>, SourceModuleBuildError> {
    with_parser_modules(files, |inputs, entry| {
        session.compile(inputs, entry, OleanWriteBudget::default())
    })
}

fn blocks(bytes: &[u8]) -> Vec<OpaqueExtensionBlock> {
    OleanView::parse(bytes)
        .unwrap()
        .extension_payloads(fln::OleanWalkBudget::default(), 16 << 20)
        .unwrap()
}

fn metadata(bytes: &[u8]) -> source_extensions::SourceExtensions {
    source_extensions::decode(&blocks(bytes), DecodeLimits::default()).unwrap()
}

fn embedded_ir(bytes: &[u8]) -> IrModule {
    fln_olean::ir::decode_ir(&blocks(bytes), Default::default()).unwrap()
}

fn parser_names(module: &Name) -> BTreeSet<Name> {
    let leaves: &[&str] = if *module == name("Library") {
        &[
            "atomParser",
            "binaryParser",
            "scopedParser",
            "wordSyntax",
            "wrappedParser",
            "termModuleGenerated",
            "secondWordSyntax",
        ]
    } else {
        &["word", "wrapped"]
    };
    let namespace = if *module == name("Library") {
        name("Library")
    } else {
        name("Consumer")
    };
    leaves
        .iter()
        .map(|leaf| Name::str(namespace.clone(), *leaf))
        .collect()
}

fn assert_meta_code(artifact: &SourceModuleArtifact, has_runtime_signature: bool) {
    let expected = parser_names(&artifact.name);
    let public = metadata(&artifact.bytes);
    let private = artifact.companions.as_ref().unwrap();
    let mut expected_kinds: BTreeMap<_, _> = expected
        .iter()
        .cloned()
        .map(|name| (name, OriginalConstKind::Defn))
        .collect();
    if artifact.name == name("Main") {
        expected_kinds.insert(name("Consumer.passthrough"), OriginalConstKind::Defn);
        expected_kinds.insert(name("Consumer.proofOnly"), OriginalConstKind::Defn);
    }
    assert_eq!(
        public
            .original_const_kinds
            .iter()
            .map(|row| (row.declaration.clone(), row.kind))
            .collect::<BTreeMap<_, _>>(),
        expected_kinds,
        "opaque public interfaces retain their original definition kind",
    );
    assert_eq!(public.original_const_kinds.len(), expected_kinds.len());
    assert_eq!(
        metadata(&private.server).original_const_kinds,
        public.original_const_kinds,
    );
    assert_eq!(
        metadata(&private.private).original_const_kinds,
        public.original_const_kinds,
    );
    assert_eq!(
        public.meta.iter().cloned().collect::<BTreeSet<_>>(),
        expected
    );
    assert!(public.decl_meta.is_empty());
    assert_eq!(metadata(&private.server).meta, public.meta);
    assert!(metadata(&private.server).decl_meta.is_empty());
    assert_eq!(metadata(&private.private).meta, public.meta);
    assert_eq!(
        metadata(&private.private)
            .decl_meta
            .iter()
            .cloned()
            .collect::<BTreeSet<_>>(),
        expected,
    );
    for bytes in [&artifact.bytes, &private.server, &private.private] {
        let code = embedded_ir(bytes);
        let actual: BTreeSet<_> = code
            .decls
            .iter()
            .filter_map(|declaration| match declaration {
                IrDecl::Function {
                    name,
                    params,
                    result,
                    ..
                } => {
                    assert!(
                        params.is_empty(),
                        "parser meta code is a closed data producer"
                    );
                    assert_eq!(*result, IrType::Object);
                    Some(name.clone())
                }
                IrDecl::Extern { .. } => None,
            })
            .collect();
        assert_eq!(actual, expected);
        assert!(code.initializers.is_empty());
        if artifact.name == name("Main") {
            for runtime in ["Consumer.passthrough", "Consumer.proofOnly"] {
                assert_eq!(
                    code.decls.iter().any(|declaration| {
                        matches!(declaration, IrDecl::Extern { name: declaration, .. }
                            if *declaration == name(runtime))
                    }),
                    has_runtime_signature,
                    "refreshing runtime signatures preserves the embedded meta definitions",
                );
            }
        }
    }
    let decoded =
        fln::decode_olean_artifact(&artifact.bytes, fln::OleanDecodeLimits::new(16 << 20)).unwrap();
    for declaration in &expected {
        assert!(
            decoded.constants.iter().any(|constant| {
                matches!(constant, ConstantInfo::Axiom(axiom)
                    if axiom.base.name == *declaration && !axiom.is_unsafe)
            }),
            "the public artifact exposes only the checked parser signature: {declaration:?}",
        );
    }
}

fn load(built: &SourceModuleBuild) -> SourceOleanImport {
    let prelude = name("Init.Prelude");
    let mut inputs = vec![OleanModuleInput {
        name: &prelude,
        artifact: include_bytes!("../../../fln-conformance/fixtures/tag_attributes/prelude.olean"),
        server_artifact: Some(include_bytes!(
            "../../../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
        )),
        private_artifact: Some(include_bytes!(
            "../../../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
        )),
    }];
    inputs.extend(built.artifacts.iter().map(|artifact| {
        let parts = artifact.companions.as_ref().unwrap();
        OleanModuleInput {
            name: &artifact.name,
            artifact: &artifact.bytes,
            server_artifact: Some(&parts.server),
            private_artifact: Some(&parts.private),
        }
    }));
    Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &inputs,
            &[name("Main")],
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(32 << 20, limits().kernel)),
        )
        .unwrap()
        .into_complete()
        .unwrap()
}

fn parse(grammar: &FileGrammar, source: &str) -> Result<Syntax, String> {
    with_grammar(&grammar.grammar(), || {
        fln_parse::parse_source_command(source.as_bytes())
    })
    .map(|parsed| {
        assert_eq!(parsed.reconstruct_original(), source.as_bytes());
        parsed.syntax().clone()
    })
    .map_err(|error| format!("{error:?}"))
}

fn contains(syntax: &Syntax, expected: &str) -> bool {
    let expected = name(expected);
    let mut pending = vec![syntax];
    while let Some(syntax) = pending.pop() {
        if let Syntax::Node { kind, args, .. } = syntax {
            if *kind == expected {
                return true;
            }
            pending.extend(args);
        }
    }
    false
}

fn assert_meta_phase_refusal(error: &SourceModuleIrError, declaration: &str) {
    let SourceModuleIrError::Compile {
        declaration: actual,
        error: cause,
        ..
    } = error
    else {
        panic!("expected the runtime phase guard: {error:?}");
    };
    assert_eq!(*actual, name(declaration));
    assert!(
        matches!(
            cause.as_ref(),
            fln::ir::DefinitionCompileError::Ir(fln::ir::CompileError::Unsupported {
                what: "runtime definition depends on compile-time parser data",
            })
        ),
        "an unrelated compiler refusal must not satisfy the phase test: {error:?}",
    );
}

#[test]
fn physical_parsers_round_trip_meta_code_public_signatures_and_scoped_grammar() {
    on_stack(|| {
        let imported = prelude_import();
        let original = imported.engine.clone();
        let original_root = original.logical_root(&KVMap::new());
        let mut session = parser_module_session(imported);
        let files = [("Main", CONSUMER), ("Library", MODULE_PARSERS)];
        let mut built = compile(&mut session, &files)
            .expect("pure checked module parser data has physical artifact support")
            .into_complete()
            .unwrap();
        assert_eq!(
            built
                .artifacts
                .iter()
                .map(|artifact| artifact.name.clone())
                .collect::<Vec<_>>(),
            [name("Library"), name("Main")],
        );
        for artifact in &built.artifacts {
            assert_meta_code(artifact, false);
        }
        let warm = compile(&mut session, &files)
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(warm.reused_modules, 2);
        for (cold, cached) in built.artifacts.iter().zip(&warm.artifacts) {
            assert_eq!(cold.bytes, cached.bytes);
            assert_eq!(
                cold.companions.as_ref().unwrap().private,
                cached.companions.as_ref().unwrap().private,
            );
        }

        let library_rows = source_extensions::parsers::decode(
            &blocks(&built.artifacts[0].bytes),
            DecodeLimits::default(),
        )
        .unwrap();
        assert!(library_rows.entries.iter().any(|entry| {
            entry.scope == Some(name("Library"))
                && entry.kind == ParserEntryKind::Token("moduleScoped%".into())
        }));
        assert!(library_rows.entries.iter().any(|entry| {
            entry.scope.is_none()
                && entry.kind == ParserEntryKind::Kind(name("Library.scopedParser"))
        }));
        assert_eq!(
            library_rows
                .entries
                .iter()
                .filter(|entry| { matches!(entry.kind, ParserEntryKind::Parser { .. }) })
                .count(),
            5,
            "syntax abbreviations provide data but have no category registration",
        );
        for artifact in &mut built.artifacts {
            let expected_meta = parser_names(&artifact.name);
            let executable = artifact
                .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
                    limits().kernel,
                )))
                .expect("meta parser code is emitted independently from runtime functions")
                .into_complete()
                .unwrap();
            let runtime = fln::decode_ir_artifact(&executable.bytes, 16 << 20).unwrap();
            let stored_meta = embedded_ir(&artifact.bytes);
            for declaration in stored_meta
                .decls
                .iter()
                .filter(|declaration| expected_meta.contains(declaration.name()))
            {
                assert_eq!(
                    runtime
                        .decls
                        .iter()
                        .find(|entry| entry.name() == declaration.name()),
                    Some(declaration),
                    "the pin's standalone IR stores the same meta data producers",
                );
            }
            assert!(runtime.initializers.is_empty());
            for function in ["Consumer.passthrough", "Consumer.proofOnly"] {
                assert_eq!(
                    runtime
                        .decls
                        .iter()
                        .any(|decl| *decl.name() == name(function)),
                    artifact.name == name("Main"),
                    "type annotations that mention parser data do not create runtime calls",
                );
            }
            assert_meta_code(artifact, true);
        }

        // This import starts from an empty engine and receives only the emitted
        // bytes plus the real Prelude dependency. No provider source is replayed.
        let mut imported = load(&built);
        imported
            .enable_imported_syntax(
                &[name("Library"), name("Main")],
                ParserRegistryLimits::default(),
            )
            .unwrap();
        let prepared = imported
            .prepare_imported_parsers(ParserRegistryLimits::default())
            .unwrap();
        let product = prepared
            .project_imports(
                &[name("Init.Prelude"), name("Library"), name("Main")],
                &imported.engine,
            )
            .unwrap();
        let mut grammar = FileGrammar::new(false, &[], Some(name("FreshConsumer")))
            .unwrap()
            .own_syntax_only();
        grammar.import_artifact(&product).unwrap();
        for (source, expected) in [
            ("def value := (moduleAtom%)", "Library.atomParser"),
            ("def value := (2 <module> 3)", "Library.binaryParser"),
            (
                "def value := (moduleWrapped% moduleWord%)",
                "Library.wrappedParser",
            ),
            (
                "def value := (artifactWrapper% moduleWord%)",
                "Consumer.wrapped",
            ),
            (
                "def value := (moduleGenerated)",
                "Library.termModuleGenerated",
            ),
        ] {
            let syntax = parse(&grammar, source).unwrap();
            assert!(contains(&syntax, expected), "{source}: {syntax:?}");
        }
        assert!(
            grammar
                .grammar()
                .is_registered_artifact_kind(&name("Library.scopedParser"))
        );
        assert!(!grammar.grammar().table().contains("moduleScoped%"));
        grammar.apply(&ScopeCommand::Section(None));
        grammar.apply(&ScopeCommand::OpenScoped(vec![name("Library")]));
        assert!(contains(
            &parse(&grammar, "def value := (moduleScoped%)").unwrap(),
            "Library.scopedParser",
        ));
        grammar.apply(&ScopeCommand::End(None));
        assert!(!grammar.grammar().table().contains("moduleScoped%"));
        assert!(parse(&grammar, "def value := (moduleScoped%)").is_err());

        let mut fresh_session = parser_module_session(imported);
        let consumer = checked_modules(
            &mut fresh_session,
            &[("FreshConsumer", "module\nprelude\npublic import Main")],
        )
        .unwrap()
        .into_complete()
        .unwrap();
        for declaration in parser_names(&name("Library"))
            .into_iter()
            .chain(parser_names(&name("Main")))
        {
            assert!(
                matches!(
                    consumer.checked.engine.environment().find(&declaration),
                    Some(ConstantInfo::Axiom(_))
                ),
                "fresh source imports must retain the opaque interface: {declaration:?}"
            );
        }
        let mut runtime_consumer = compile(
            &mut fresh_session,
            &[(
                "RuntimeConsumer",
                "module\nprelude\npublic import Main\npublic def copiedParser : Lean.ParserDescr := Consumer.word",
            )],
        )
        .unwrap()
        .into_complete()
        .unwrap();
        let Err(error) =
            runtime_consumer
                .artifacts
                .last_mut()
                .unwrap()
                .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
                    limits().kernel,
                )))
        else {
            panic!("fresh physical imports must retain meta phase ownership");
        };
        assert_meta_phase_refusal(&error, "copiedParser");
        assert_eq!(original.logical_root(&KVMap::new()), original_root);
    });
}

#[test]
fn runtime_parser_references_and_incomplete_grammar_exports_remain_typed_refusals() {
    on_stack(|| {
        let mut session = parser_module_session(prelude_import());
        let source =
            format!("{CONSUMER}\npublic def runtimeParser : Lean.ParserDescr := Consumer.word\n");
        let mut built = compile(
            &mut session,
            &[("Main", &source), ("Library", MODULE_PARSERS)],
        )
        .unwrap()
        .into_complete()
        .unwrap();
        let artifact = built.artifacts.last_mut().unwrap();
        let before = artifact.bytes.clone();
        let Err(error) = artifact.compile_ir(SourceModuleIrLimits::new(
            EngineExecutionLimits::new(limits().kernel),
        )) else {
            panic!("runtime code must not call a receipt-bound meta parser");
        };
        assert_meta_phase_refusal(&error, "runtimeParser");
        assert_eq!(
            artifact.bytes, before,
            "a failed runtime facet cannot publish refreshed metadata"
        );

        let source = "module\npublic import Init.Prelude\nlocal syntax \"localOnly%\" : term";
        let Err(error) = compile(
            &mut session,
            &[
                ("Main", source),
                ("Init", "module\nprelude\npublic import Init.Prelude"),
            ],
        ) else {
            panic!("local grammar use cannot masquerade as complete parser export metadata");
        };
        assert!(
            matches!(
                &error,
                SourceModuleBuildError::Check(SourceModuleCheckError::Extension {
                    module,
                    extension,
                    reason: "the pinned .olean writer cannot yet serialize this module's environment extension",
                }) if *module == name("Main")
                    && *extension == name("FrankenLean.sourceGrammar.v1")
            ),
            "{error:?}"
        );
        assert_eq!(error.disposition(), ("inconclusive", false, 3), "{error:?}");
    });
}

#[test]
fn exposed_parser_bodies_survive_source_and_physical_module_boundaries() {
    on_stack(|| {
        let imported = prelude_import();
        let original = imported.engine.clone();
        let original_root = original.logical_root(&KVMap::new());
        let mut session = parser_module_session(imported);
        let library = r#"module
prelude
public import Init.Prelude
namespace Exposed
@[expose] public section
public syntax token := "exposedToken%"
syntax (name := sectionAtom) "section%" : term
@[expose] syntax:37 (name := atom) "exposed%" : term
@[expose] syntax:63 (name := binary) term:63 " <exposed> " term:64 : term
@[expose] syntax (name := wrapper) "exposedWrapper% " token : term
@[no_expose] syntax (name := hiddenAtom) "hidden%" : term
end
@[expose] syntax (name := explicitAtom) "explicitExposed%" : term
syntax (name := opaqueAtom) "opaque%" : term
end Exposed
"#;
        let consumer = r#"module
prelude
public import Library
namespace Consumer
@[expose] public section
public syntax inherited := Exposed.token
@[expose] syntax:51 (name := wrapper) "consumerExposed% " inherited : term
end
end Consumer
"#;
        let files = [("Main", consumer), ("Library", library)];
        let mut built = compile(&mut session, &files)
            .expect("exposed parser declarations retain checked public definitions")
            .into_complete()
            .unwrap();
        let expected = BTreeSet::from([
            name("Exposed.atom"),
            name("Exposed.binary"),
            name("Exposed.wrapper"),
            name("Exposed.explicitAtom"),
            name("Consumer.wrapper"),
        ]);
        let opaque = BTreeSet::from([
            name("Exposed.token"),
            name("Exposed.sectionAtom"),
            name("Exposed.hiddenAtom"),
            name("Exposed.opaqueAtom"),
            name("Consumer.inherited"),
        ]);
        // Observe Main through another source module's imports: Main's own
        // private world still retains the implementation of Consumer.inherited.
        let execution_files = [
            ("ExecutionConsumer", "module\nprelude\npublic import Main"),
            ("Main", consumer),
            ("Library", library),
        ];
        let execution = with_parser_modules(&execution_files, |inputs, entry| {
            prelude_import().execute_lean_source_modules(
                inputs,
                entry,
                &KVMap::new(),
                SourceProgramLimits::new(EngineExecutionLimits::new(limits().kernel)),
                None,
            )
        })
        .unwrap()
        .into_complete()
        .expect("mixed source execution uses the same generated parser visibility");
        let consumer_world = execution
            .modules
            .last()
            .unwrap()
            .commands
            .batch
            .engine
            .environment();
        for declaration in &expected {
            assert!(matches!(
                consumer_world.find(declaration),
                Some(ConstantInfo::Defn(_))
            ));
        }
        for declaration in &opaque {
            assert!(matches!(
                consumer_world.find(declaration),
                Some(ConstantInfo::Axiom(_))
            ));
        }
        for artifact in &mut built.artifacts {
            let decoded =
                fln::decode_olean_artifact(&artifact.bytes, fln::OleanDecodeLimits::new(16 << 20))
                    .unwrap();
            let parts = artifact.companions.as_ref().unwrap();
            let private =
                fln::decode_olean_artifact(&parts.private, fln::OleanDecodeLimits::new(16 << 20))
                    .unwrap();
            let mut own_parsers = BTreeSet::new();
            for declaration in decoded.constants.iter().filter(|constant| {
                expected.contains(constant.name()) || opaque.contains(constant.name())
            }) {
                let owner = declaration.name();
                own_parsers.insert(owner.clone());
                let implementation = private
                    .constants
                    .iter()
                    .find(|candidate| candidate.name() == owner)
                    .expect("every parser retains its checked private implementation");
                let ConstantInfo::Defn(implementation) = implementation else {
                    panic!("private parser implementations remain definitions: {owner:?}");
                };
                if opaque.contains(owner) {
                    assert!(
                        matches!(declaration, ConstantInfo::Axiom(signature)
                            if !signature.is_unsafe && signature.base == implementation.base),
                        "generated meta definitions do not inherit non-meta section exposure",
                    );
                } else {
                    assert!(
                        matches!(declaration, ConstantInfo::Defn(definition)
                            if definition == implementation),
                        "the exposed public body must be the exact checked generated definition",
                    );
                }
            }
            assert_eq!(
                own_parsers.len(),
                if artifact.name == name("Library") {
                    8
                } else {
                    2
                },
            );
            let public_metadata = metadata(&artifact.bytes);
            assert_eq!(
                public_metadata
                    .meta
                    .iter()
                    .cloned()
                    .collect::<BTreeSet<_>>(),
                own_parsers,
                "logical body exposure never changes the compile-time phase",
            );
            let before_meta = embedded_ir(&artifact.bytes);
            let executable = artifact
                .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
                    limits().kernel,
                )))
                .unwrap()
                .into_complete()
                .unwrap();
            let code = fln::decode_ir_artifact(&executable.bytes, 16 << 20).unwrap();
            assert_eq!(code.decls, before_meta.decls);
            assert_eq!(
                code.decls
                    .iter()
                    .map(|declaration| declaration.name().clone())
                    .collect::<BTreeSet<_>>(),
                own_parsers,
            );
            assert!(code.initializers.is_empty());
        }

        let cached = compile(&mut session, &files)
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(cached.reused_modules, 2);
        for (artifact, reused) in built.artifacts.iter().zip(&cached.artifacts) {
            assert_eq!(artifact.bytes, reused.bytes);
            assert_eq!(
                artifact.companions.as_ref().unwrap().private,
                reused.companions.as_ref().unwrap().private,
            );
        }

        // Fresh admission consumes only the produced artifact families and the
        // Prelude fixture. Source bytes and the producing session grant nothing.
        let mut imported = load(&built);
        imported
            .enable_imported_syntax(
                &[name("Library"), name("Main")],
                ParserRegistryLimits::default(),
            )
            .unwrap();
        let prepared = imported
            .prepare_imported_parsers(ParserRegistryLimits::default())
            .unwrap();
        let syntax = prepared
            .project_imports(
                &[name("Init.Prelude"), name("Library"), name("Main")],
                &imported.engine,
            )
            .unwrap();
        let mut grammar = FileGrammar::new(false, &[], Some(name("FreshConsumer")))
            .unwrap()
            .own_syntax_only();
        grammar.import_artifact(&syntax).unwrap();
        for (source, kind) in [
            ("def value := (exposed%)", "Exposed.atom"),
            ("def value := (2 <exposed> 3)", "Exposed.binary"),
            (
                "def value := (exposedWrapper% exposedToken%)",
                "Exposed.wrapper",
            ),
            (
                "def value := (consumerExposed% exposedToken%)",
                "Consumer.wrapper",
            ),
            ("def value := (section%)", "Exposed.sectionAtom"),
            ("def value := (opaque%)", "Exposed.opaqueAtom"),
            ("def value := (hidden%)", "Exposed.hiddenAtom"),
            ("def value := (explicitExposed%)", "Exposed.explicitAtom"),
        ] {
            assert!(
                contains(&parse(&grammar, source).unwrap(), kind),
                "{source}"
            );
        }
        let mut fresh = parser_module_session(imported);
        let checked = checked_modules(
            &mut fresh,
            &[("FreshConsumer", "module\nprelude\npublic import Main")],
        )
        .unwrap()
        .into_complete()
        .unwrap();
        for declaration in &expected {
            assert!(
                matches!(
                    checked.checked.engine.environment().find(declaration),
                    Some(ConstantInfo::Defn(_))
                ),
                "fresh consumers retain only the explicitly exposed parser bodies: {declaration:?}",
            );
        }
        for declaration in &opaque {
            assert!(matches!(
                checked.checked.engine.environment().find(declaration),
                Some(ConstantInfo::Axiom(_)),
            ));
        }

        let mut invalid = compile(
            &mut fresh,
            &[(
                "RuntimeConsumer",
                "module\nprelude\npublic import Main\npublic def copiedParser : Lean.ParserDescr := Exposed.atom",
            )],
        )
        .unwrap()
        .into_complete()
        .unwrap();
        let artifact = invalid.artifacts.last_mut().unwrap();
        let before = artifact.bytes.clone();
        let error = artifact
            .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
                limits().kernel,
            )))
            .expect_err("an exposed logical parser body is still not runtime code");
        assert_meta_phase_refusal(&error, "copiedParser");
        assert_eq!(artifact.bytes, before);
        assert_eq!(original.logical_root(&KVMap::new()), original_root);
    });
}

#[test]
fn physical_categories_publish_checked_markers_attributes_and_fresh_consumer_syntax() {
    on_stack(|| {
        let imported = prelude_import();
        let original = imported.engine.clone();
        let original_root = original.logical_root(&KVMap::new());
        let mut session = parser_module_session(imported);
        let category_base = "module\nprelude\npublic import Init.Prelude\npublic structure Lean.Parser.Category where\n";
        let library = r#"module
prelude
public import CategoryBase
namespace Library
syntax (name := preceding) "categoryBefore%" : term
declare_syntax_cat zedExpr (behavior := both)
syntax (name := zedAtom) "categoryAtom" : zedExpr
syntax (name := zedWrapper) "categoryTerm% " zedExpr : term
declare_syntax_cat alphaExpr (behavior := symbol)
syntax (name := alphaAtom) "alphaAtom" : alphaExpr
syntax (name := alphaWrapper) "alphaTerm% " alphaExpr : term
end Library
"#;
        let files = [
            ("Main", "module\nprelude\npublic import Forward\n"),
            ("Forward", "module\nprelude\npublic import Library\n"),
            ("Library", library),
            ("CategoryBase", category_base),
        ];
        let mut built = compile(&mut session, &files)
            .expect("checked category commands have complete physical export data")
            .into_complete()
            .unwrap();
        let warm = compile(&mut session, &files)
            .unwrap()
            .into_complete()
            .unwrap();
        assert_eq!(warm.reused_modules, files.len());
        for (cold, cached) in built.artifacts.iter().zip(&warm.artifacts) {
            assert_eq!(cold.bytes, cached.bytes);
            let cold = cold.companions.as_ref().unwrap();
            let cached = cached.companions.as_ref().unwrap();
            assert_eq!(cold.server, cached.server);
            assert_eq!(cold.private, cached.private);
        }

        let library = built
            .artifacts
            .iter_mut()
            .find(|artifact| artifact.name == name("Library"))
            .unwrap();
        let expected_attributes = vec![
            source_extensions::ParserAttributeEntry {
                attribute: name("zedExpr_parser"),
                category: name("zedExpr"),
                declaration: name("Lean.Parser.Category.zedExpr"),
            },
            source_extensions::ParserAttributeEntry {
                attribute: name("alphaExpr_parser"),
                category: name("alphaExpr"),
                declaration: name("Lean.Parser.Category.alphaExpr"),
            },
        ];
        let companions = library.companions.as_ref().unwrap();
        for bytes in [&library.bytes, &companions.server, &companions.private] {
            let payloads = blocks(bytes);
            assert_eq!(
                source_extensions::decode_parser_attribute_entries(
                    &payloads,
                    DecodeLimits::default(),
                )
                .unwrap(),
                expected_attributes,
                "every companion retains attribute builders in declaration order",
            );
            let rows =
                source_extensions::parsers::decode(&payloads, DecodeLimits::default()).unwrap();
            let events: Vec<_> = rows
                .entries
                .iter()
                .filter_map(|row| match &row.kind {
                    ParserEntryKind::Category { category, .. } => Some((true, category.clone())),
                    ParserEntryKind::Parser { declaration, .. } => {
                        Some((false, declaration.clone()))
                    }
                    _ => None,
                })
                .collect();
            assert_eq!(
                events,
                vec![
                    (false, name("Library.preceding")),
                    (true, name("zedExpr")),
                    (false, name("Library.zedExpr.quot")),
                    (false, name("Library.zedAtom")),
                    (false, name("Library.zedWrapper")),
                    (true, name("alphaExpr")),
                    (false, name("Library.alphaExpr.quot")),
                    (false, name("Library.alphaAtom")),
                    (false, name("Library.alphaWrapper")),
                ],
                "category dispatch is installed immediately before its quotation parser",
            );
            let code = embedded_ir(bytes);
            let meta = metadata(bytes);
            for category in &expected_attributes {
                assert!(meta.meta.contains(&category.declaration));
                assert!(matches!(
                    code.decls.iter().find(|decl| decl.name() == &category.declaration),
                    Some(IrDecl::Function { params, result: IrType::Tagged, .. })
                        if params.is_empty()
                ));
            }
            assert!(code.initializers.is_empty());
        }
        let executable = library
            .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
                limits().kernel,
            )))
            .expect("category markers stay in the meta facet without runtime recompilation")
            .into_complete()
            .unwrap();
        let runtime = fln::decode_ir_artifact(&executable.bytes, 16 << 20).unwrap();
        let embedded = embedded_ir(&library.bytes);
        for attribute in &expected_attributes {
            let marker = embedded
                .decls
                .iter()
                .find(|decl| decl.name() == &attribute.declaration)
                .unwrap();
            assert_eq!(
                runtime
                    .decls
                    .iter()
                    .find(|decl| decl.name() == marker.name()),
                Some(marker),
            );
        }

        // This door council-checks only the emitted artifacts and the pinned
        // Prelude. It has no copy of the provider's source or previous engine.
        let mut imported = load(&built);
        imported
            .enable_imported_syntax(&[name("Library")], ParserRegistryLimits::default())
            .expect("category owners and attribute builder references bind to checked imports");
        let prepared = imported
            .prepare_imported_parsers(ParserRegistryLimits::default())
            .unwrap();
        let mut imports = vec![name("Init.Prelude")];
        imports.extend(built.artifacts.iter().map(|artifact| artifact.name.clone()));
        let product = prepared
            .project_imports(&imports, &imported.engine)
            .unwrap();
        let mut grammar = FileGrammar::new(false, &[], Some(name("FreshConsumer")))
            .unwrap()
            .own_syntax_only();
        grammar.import_artifact(&product).unwrap();
        for (source, expected) in [
            (
                "def value := (categoryTerm% categoryAtom)",
                "Library.zedWrapper",
            ),
            (
                "def value := (alphaTerm% alphaAtom)",
                "Library.alphaWrapper",
            ),
        ] {
            let syntax = parse(&grammar, source).unwrap();
            assert!(contains(&syntax, expected), "{source}: {syntax:?}");
        }
        // The explicit source-consumer check/build door is exercised by the
        // internal category_source_tests module, which can supply its existing
        // test-only execution policy without requiring an external census file.
        assert_eq!(original.logical_root(&KVMap::new()), original_root);
    });
}
