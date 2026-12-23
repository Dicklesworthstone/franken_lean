//! Physical syntax abbreviations must survive a fresh checked import and remain
//! usable by downstream source publication without exposing implementation bodies.
//!
//! The existing internal execution policy is used only with the complete, empty
//! captured macro journals. No imported code executes and no caller supplies a
//! replacement parser registry or checked declaration receipt.

use super::super::{ArtifactData, PendingArtifact};
use crate::imported_ir::VerifiedPartition;
use crate::imported_macros::registrations::{
    MacroCompilationInputs, MacroRegistryLimits, MacroTreeLimits,
};
use crate::imported_macros::{MacroContext, MacroState};
use crate::imported_parsers::{ParserRegistryLimits, SourceParserProjection};
use crate::source_check::modules::imported::{SourceOleanImport, SourceOleanImportLimits};
use crate::source_check::modules::imported_macros::SourceModuleDeferredMacroInputs;
use crate::source_check::modules::{
    SourceModuleArtifact, SourceModuleBuild, SourceModuleBuildError, SourceModuleCacheLimits,
    SourceModuleCheckLimits, SourceModuleSession,
};
use crate::{
    Budget, Engine, EngineAdmissionLimits, Expr, ExprNode, KVMap, Name, OleanCheckLimits,
    OleanModuleInput, OleanWalkBudget, OleanWriteBudget, SourceCheckLimits, SourceModuleInput,
};
use fln_env::constants::ConstantInfo;
use fln_olean::ir::{IrDecl, IrType};
use fln_olean::region::{OleanView, OpaqueExtensionBlock};
use fln_olean::source_extensions::{self, parsers::ParserEntryKind};
use fln_olean::write::source::SourceMetadata;
use std::collections::BTreeSet;
use std::sync::Arc;

const STACK: usize = 128 * 1024 * 1024;
const HELPERS: &str = r#"module
prelude
public import Init.Prelude
namespace Helpers
public syntax basePiece := "physicalAlias%"
end Helpers
"#;
const PROVIDER: &str = r#"module
prelude
public import Helpers
namespace A
public syntax remotePiece := Helpers.basePiece
end A
"#;
const RELAY: &str = r#"module
prelude
public import A
namespace B
public syntax relay := A.remotePiece
syntax (name := viaRemote) "remoteAlias% " A.remotePiece : term
end B
"#;
const PUBLISHER: &str = r#"module
prelude
public import B
namespace C
syntax (name := viaRelay) "relayAlias% " B.relay : term
end C
"#;

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn limits() -> SourceModuleCheckLimits {
    SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
        Budget::for_stack_bytes(STACK),
    )))
}

fn with_inputs<T>(
    files: &[(&str, &str)],
    run: impl FnOnce(&[SourceModuleInput<'_>], &Name) -> T,
) -> T {
    let names: Vec<_> = files.iter().map(|(module, _)| name(module)).collect();
    let inputs: Vec<_> = files
        .iter()
        .zip(&names)
        .map(|((_, source), name)| SourceModuleInput {
            name,
            source: source.as_bytes(),
        })
        .collect();
    run(&inputs, &names[0])
}

fn load(artifacts: &[&SourceModuleArtifact], root: &Name) -> SourceOleanImport {
    let prelude = name("Init.Prelude");
    let mut inputs = vec![OleanModuleInput {
        name: &prelude,
        artifact: include_bytes!(
            "../../../../../../fln-conformance/fixtures/tag_attributes/prelude.olean"
        ),
        server_artifact: Some(include_bytes!(
            "../../../../../../fln-conformance/fixtures/tag_attributes/prelude.olean.server"
        )),
        private_artifact: Some(include_bytes!(
            "../../../../../../fln-conformance/fixtures/tag_attributes/prelude.olean.private"
        )),
    }];
    inputs.extend(artifacts.iter().map(|artifact| {
        let companions = artifact.companions.as_ref().unwrap();
        OleanModuleInput {
            name: &artifact.name,
            artifact: &artifact.bytes,
            server_artifact: Some(&companions.server),
            private_artifact: Some(&companions.private),
        }
    }));
    Engine::builder()
        .build_empty()
        .import_olean_modules_for_source(
            &inputs,
            std::slice::from_ref(root),
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(
                32 << 20,
                Budget::for_stack_bytes(STACK),
            )),
        )
        .unwrap()
        .into_complete()
        .expect("both seats admit the real Prelude and all supplied artifact facets")
}

fn macro_inputs(imported: &SourceOleanImport) -> SourceModuleDeferredMacroInputs {
    for (_, blocks) in &imported.macro_journals {
        assert!(
            source_extensions::macros::decode(blocks, Default::default())
                .unwrap()
                .is_empty(),
            "the internal policy cannot stand in for imported macro execution",
        );
    }
    SourceModuleDeferredMacroInputs {
        compilation: MacroCompilationInputs::new(
            Vec::new(),
            VerifiedPartition::user_fixture(),
            BTreeSet::new(),
        ),
        registry_limits: MacroRegistryLimits::default(),
        context: MacroContext {
            quotation_context: Name::anonymous(),
            current_macro_scope: 0,
            current_recursion_depth: 0,
            max_recursion_depth: 1000,
        },
        state: MacroState::default(),
        limits: MacroTreeLimits::default(),
    }
}

fn compile(imported: &SourceOleanImport, files: &[(&str, &str)]) -> SourceModuleBuild {
    let result = with_inputs(files, |inputs, entry| {
        imported.compile_source_modules_with_deferred_imported_macros(
            inputs,
            entry,
            &KVMap::new(),
            limits(),
            macro_inputs(imported),
            OleanWriteBudget::default(),
            None,
        )
    });
    assert!(result.states.is_some(), "{result:?}");
    assert_eq!(result.completed_vm_usage.steps, 0);
    result
        .outcome
        .into_complete()
        .unwrap()
        .expect("the complete source graph checks and publishes")
}

fn refused(imported: &SourceOleanImport, files: &[(&str, &str)]) -> SourceModuleBuildError {
    let root_before = imported.engine.logical_root(&KVMap::new());
    let result = with_inputs(files, |inputs, entry| {
        imported.compile_source_modules_with_deferred_imported_macros(
            inputs,
            entry,
            &KVMap::new(),
            limits(),
            macro_inputs(imported),
            OleanWriteBudget::default(),
            None,
        )
    });
    assert!(result.states.is_none(), "{result:?}");
    assert_eq!(result.completed_vm_usage.steps, 0);
    let error = result
        .outcome
        .into_complete()
        .expect("the refusal is decided")
        .expect_err("unauthorized syntax cannot publish a partial artifact");
    assert!(
        !matches!(error.disposition().0, "resource" | "internal-fault"),
        "{error:?}",
    );
    assert_eq!(imported.engine.logical_root(&KVMap::new()), root_before);
    error
}

fn projection(imported: &SourceOleanImport) -> SourceParserProjection {
    let order: Vec<_> = imported
        .parser_journals
        .iter()
        .map(|(module, _)| module.clone())
        .collect();
    imported
        .prepare_selected_imported_parsers(ParserRegistryLimits::default())
        .unwrap()
        .project_source_imports(&order, &imported.engine)
        .unwrap()
}

fn blocks(bytes: &[u8]) -> Vec<OpaqueExtensionBlock> {
    OleanView::parse(bytes)
        .unwrap()
        .extension_payloads(OleanWalkBudget::default(), 16 << 20)
        .unwrap()
}

fn assert_owned_metadata(artifact: &SourceModuleArtifact, owners: &[&str], registrations: &[&str]) {
    let expected: BTreeSet<_> = owners.iter().map(|owner| name(owner)).collect();
    let expected_registrations: BTreeSet<_> = registrations
        .iter()
        .map(|registration| name(registration))
        .collect();
    let companions = artifact.companions.as_ref().unwrap();
    for (bytes, private) in [
        (&artifact.bytes, false),
        (&companions.server, false),
        (&companions.private, true),
    ] {
        let blocks = blocks(bytes);
        let metadata = source_extensions::decode(&blocks, Default::default()).unwrap();
        assert_eq!(
            metadata.meta.iter().cloned().collect::<BTreeSet<_>>(),
            expected
        );
        assert_eq!(
            metadata.decl_meta.iter().cloned().collect::<BTreeSet<_>>(),
            if private {
                expected.clone()
            } else {
                BTreeSet::new()
            },
        );
        let parsers = source_extensions::parsers::decode(&blocks, Default::default()).unwrap();
        let actual_registrations: BTreeSet<_> = parsers
            .entries
            .iter()
            .filter_map(|entry| match &entry.kind {
                ParserEntryKind::Parser { declaration, .. } => Some(declaration.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(actual_registrations, expected_registrations);
        if expected_registrations.is_empty() {
            assert!(
                parsers.entries.is_empty(),
                "an alias-only module must not fabricate a ParserExtension row",
            );
        }
        let signatures = blocks
            .iter()
            .find(|block| block.name == name("Lean.Compiler.LCNF.impureSigExt"))
            .expect("owned parser producers have physical compiler signatures");
        assert_eq!(signatures.entries.len(), expected.len());
        let code = fln_olean::ir::decode_ir(&blocks, Default::default()).unwrap();
        assert!(code.initializers.is_empty());
        let actual: BTreeSet<_> = code
            .decls
            .iter()
            .map(|declaration| {
                let IrDecl::Function {
                    name,
                    params,
                    result,
                    ..
                } = declaration
                else {
                    panic!("parser producers require complete bodies, not extern signatures");
                };
                assert!(params.is_empty());
                assert_eq!(*result, IrType::Object);
                name.clone()
            })
            .collect();
        assert_eq!(
            actual, expected,
            "downstream publication must not duplicate imported alias ownership",
        );
    }
    let decoded =
        crate::decode_olean_artifact(&artifact.bytes, crate::OleanDecodeLimits::new(16 << 20))
            .unwrap();
    for owner in expected {
        assert!(decoded.constants.iter().any(|constant| {
            matches!(constant, ConstantInfo::Axiom(value)
                if value.base.name == owner && !value.is_unsafe)
        }));
    }
}

fn contains_constant(expression: &Expr, expected: &Name) -> bool {
    let mut pending = vec![expression];
    while let Some(expression) = pending.pop() {
        match expression.node() {
            ExprNode::Const { name, .. } if name == expected => return true,
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    false
}

fn assert_logical_reference(artifact: &SourceModuleArtifact, owner: &str, dependency: &str) {
    let private = crate::decode_olean_artifact(
        &artifact.companions.as_ref().unwrap().private,
        crate::OleanDecodeLimits::new(16 << 20),
    )
    .unwrap();
    let definition = private
        .constants
        .iter()
        .find_map(|constant| match constant {
            ConstantInfo::Defn(definition) if definition.base.name == name(owner) => {
                Some(definition)
            }
            _ => None,
        })
        .expect("the emitted private definition retains its checked body");
    assert!(
        contains_constant(&definition.value, &name(dependency)),
        "flattening parser IR must preserve the logical ParserDescr constant reference",
    );
}

fn reencode_metadata(
    artifact: &SourceModuleArtifact,
    edit: impl Fn(&mut SourceMetadata),
) -> SourceModuleArtifact {
    let change = |original: &Arc<ArtifactData>| {
        let mut metadata = original.metadata.clone();
        edit(&mut metadata);
        Arc::new(ArtifactData {
            name: original.name.clone(),
            imports: original.imports.clone(),
            constants: original.constants.clone(),
            metadata,
        })
    };
    // Keep the source-built declarations and every other metadata family exact.
    // The changed bytes acquire authority only through a new import below;
    // this captured compiler snapshot is never used to execute the mutation.
    PendingArtifact {
        public: change(&artifact.compiler.public),
        private: artifact.compiler.private.as_ref().map(change),
        compiler: Arc::clone(&artifact.compiler),
    }
    .encode(OleanWriteBudget::default())
    .unwrap()
}

fn assert_literal_constructor_bridge(imported: &SourceOleanImport) {
    let (runtime, _, _) = imported
        .engine
        .runtime_environment_with_usage(crate::IngressLimits::default())
        .unwrap();
    let module = name("NameLiteralBridge");
    let constructors = BTreeSet::from([
        name("Lean.Name.anonymous"),
        name("Lean.Name.str"),
        name("Lean.Name.num"),
    ]);
    let check = |environment: &crate::Environment, initializers: &BTreeSet<Name>, work, bytes| {
        crate::imported_parsers::check_parser_code_dependencies(
            environment,
            &module,
            &constructors,
            initializers,
            work,
            bytes,
        )
    };
    let max_work = 1 << 22;
    let max_bytes = 16 << 20;
    let (work, bytes) = check(
        &runtime.environment,
        &runtime.runtime_initializers,
        max_work,
        max_bytes,
    )
    .expect("the actual admitted pin supports its exact logical Name constructor adapter");
    assert!(work > 0 && bytes > 0);
    for (work, bytes) in [(work - 1, max_bytes), (max_work, bytes - 1)] {
        let error = check(
            &runtime.environment,
            &runtime.runtime_initializers,
            work,
            bytes,
        )
        .unwrap_err();
        assert!(error.is_resource(), "{error}");
    }

    // These private model controls add refusal conditions to the already
    // admitted pin. They grant no declaration or source-parser authority.
    for initialized in ["Lean.Name.str", "mixHash"] {
        let mut initializers = (*runtime.runtime_initializers).clone();
        initializers.insert(name(initialized));
        let error = check(&runtime.environment, &initializers, max_work, max_bytes)
            .expect_err("initialization cannot hide behind the logical constructor bridge");
        assert!(!error.is_resource(), "{error}");
    }
    let foreign = fln_elab::externs::register(
        &runtime.environment,
        &name("Lean.Name.str"),
        vec![fln_elab::externs::ExternEntry::Standard {
            backend: name("all"),
            symbol: "foreign_name_constructor".into(),
        }],
    )
    .unwrap();
    let error = check(&foreign, &runtime.runtime_initializers, max_work, max_bytes)
        .expect_err("a familiar constructor spelling cannot authorize an arbitrary extern");
    assert!(!error.is_resource(), "{error}");
}

#[test]
fn parser_choice_reimports_without_an_extra_syntax_node() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let mut session = SourceModuleSession::from_lean_imports(
                load(&[], &name("Init.Prelude")),
                KVMap::new(),
                limits(),
                SourceModuleCacheLimits::default(),
            );
            let provider = r#"module
prelude
public import Init.Prelude
public section
namespace Choices
syntax first := "first%"
syntax second := "second%"
syntax third := "third%"
/-- A transparent choice in the grammar, an ordinary named definition in the kernel. -/
meta def pick := first.binary `orelse (second.binary `orelse third)
syntax pair := "[" pick "," pick "]"
end Choices
"#;
            let artifacts = with_inputs(&[("Choices", provider)], |inputs, entry| {
                session
                    .compile(inputs, entry, OleanWriteBudget::default())
                    .unwrap()
                    .into_complete()
                    .unwrap()
                    .artifacts
            });
            drop(session);
            let owner = &artifacts[0];
            let names = [
                "Choices.first",
                "Choices.second",
                "Choices.third",
                "Choices.pick",
                "Choices.pair",
            ];
            assert_owned_metadata(owner, &names, &[]);
            for leaf in &names[..3] {
                assert_logical_reference(owner, "Choices.pick", leaf);
            }
            assert_logical_reference(owner, "Choices.pair", "Choices.pick");
            let mut imported = load(&[owner], &name("Choices"));
            imported
                .enable_imported_syntax(&[name("Choices")], ParserRegistryLimits::default())
                .unwrap();
            let relay = r#"module
prelude
public import Choices
syntax (name := select) "select% " Choices.pick : term
"#;
            let downstream = compile(&imported, &[("Relay", relay)]).artifacts;
            let parser = &downstream[0];
            assert_owned_metadata(parser, &["select"], &["select"]);
            assert_logical_reference(parser, "select", "Choices.pick");
            let mut fresh = load(&[owner, parser], &name("Relay"));
            fresh
                .enable_imported_syntax(&[name("Relay")], ParserRegistryLimits::default())
                .unwrap();
            let source = r#"module
public import Relay
local macro_rules
  | `(select% first%) => `(11)
  | `(select% second%) => `(22)
  | `(select% third%) => `(33)
public theorem testFirst : (select% first%) = 11 := by rfl
public theorem testSecond : (select% second%) = 22 := by rfl
public theorem testThird : (select% third%) = 33 := by rfl
"#;
            let checked = with_inputs(
                &[
                    ("Use", source),
                    ("Init", "module\nprelude\npublic import Init.Prelude\n"),
                ],
                |inputs, entry| {
                    fresh.check_source_modules_with_deferred_imported_macros(
                        inputs,
                        entry,
                        &KVMap::new(),
                        limits(),
                        macro_inputs(&fresh),
                        None,
                    )
                },
            );
            let result = checked.outcome.into_complete().unwrap().unwrap();
            for theorem in ["testFirst", "testSecond", "testThird"] {
                assert!(matches!(
                    result.checked.engine.environment().find(&name(theorem)),
                    Some(ConstantInfo::Thm(_))
                ));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn physical_alias_receipts_publish_through_opaque_dependencies_and_reimport() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let base = load(&[], &name("Init.Prelude"));
            assert_literal_constructor_bridge(&base);
            let mut session = SourceModuleSession::from_lean_imports(
                base,
                KVMap::new(),
                limits(),
                SourceModuleCacheLimits::default(),
            );
            let provider =
                with_inputs(&[("A", PROVIDER), ("Helpers", HELPERS)], |inputs, entry| {
                    session
                        .compile(inputs, entry, OleanWriteBudget::default())
                        .unwrap()
                        .into_complete()
                        .unwrap()
                        .artifacts
                });
            drop(session);
            let helper = &provider[0];
            let owner = &provider[1];
            assert_eq!(helper.name, name("Helpers"));
            assert_eq!(owner.name, name("A"));
            assert_owned_metadata(helper, &["Helpers.basePiece"], &[]);
            assert_owned_metadata(owner, &["A.remotePiece"], &[]);
            assert_logical_reference(owner, "A.remotePiece", "Helpers.basePiece");

            let mut imported = load(&[helper, owner], &name("A"));
            let imported_root = imported.engine.logical_root(&KVMap::new());
            imported
                .enable_imported_syntax(&[name("A")], ParserRegistryLimits::default())
                .unwrap();
            let projected = projection(&imported);
            assert_eq!(
                projected.aliases().keys().cloned().collect::<BTreeSet<_>>(),
                BTreeSet::from([name("A.remotePiece")]),
            );
            let alias = &projected.aliases()[&name("A.remotePiece")];
            assert_eq!(alias.owner().base.name, name("A.remotePiece"));
            assert!(
                alias
                    .code_dependencies()
                    .contains(&name("Helpers.basePiece"))
            );
            assert!(matches!(
                &alias.declaration().descr,
                fln_parse::extensions::Descr::NodeWithAntiquot(_, kind, _)
                    if *kind == name("A.remotePiece")
            ));
            assert!(
                projected.syntax().is_empty(),
                "source abbreviation evidence is separate from parser registrations",
            );
            drop(projected);

            // Neither provider source is supplied to this source compilation.
            let downstream = compile(&imported, &[("C", PUBLISHER), ("B", RELAY)]).artifacts;
            assert_eq!(downstream.len(), 2);
            let relay = &downstream[0];
            let publisher = &downstream[1];
            assert_eq!(relay.name, name("B"));
            assert_eq!(publisher.name, name("C"));
            assert_owned_metadata(relay, &["B.relay", "B.viaRemote"], &["B.viaRemote"]);
            assert_owned_metadata(publisher, &["C.viaRelay"], &["C.viaRelay"]);
            assert_logical_reference(relay, "B.relay", "A.remotePiece");
            assert_logical_reference(publisher, "C.viaRelay", "B.relay");
            for artifact in [relay, publisher] {
                for dependency in ["Helpers.basePiece", "A.remotePiece"] {
                    assert!(
                        matches!(
                            artifact
                                .compiler
                                .engine
                                .environment()
                                .find(&name(dependency)),
                            Some(ConstantInfo::Axiom(_))
                        ),
                        "the source consumer must keep imported alias bodies opaque"
                    );
                }
            }

            let mut fresh = load(&[helper, owner, relay, publisher], &name("C"));
            let fresh_root = fresh.engine.logical_root(&KVMap::new());
            fresh
                .enable_imported_syntax(&[name("C")], ParserRegistryLimits::default())
                .unwrap();
            let checked = with_inputs(
                &[
                    (
                        "FreshConsumer",
                        r#"module
public import C
local macro_rules | `(relayAlias% physicalAlias%) => `(71)
public theorem reimported_alias_works : (relayAlias% physicalAlias%) = 71 := by rfl
"#,
                    ),
                    ("Init", "module\nprelude\npublic import Init.Prelude\n"),
                ],
                |inputs, entry| {
                    fresh.check_source_modules_with_deferred_imported_macros(
                        inputs,
                        entry,
                        &KVMap::new(),
                        limits(),
                        macro_inputs(&fresh),
                        None,
                    )
                },
            );
            assert!(checked.states.is_some(), "{checked:?}");
            assert_eq!(checked.completed_vm_usage.steps, 0);
            let checked = checked
                .outcome
                .into_complete()
                .unwrap()
                .expect("a fresh physical consumer checks the alias-derived parser theorem");
            assert!(matches!(
                checked
                    .checked
                    .engine
                    .environment()
                    .find(&name("reimported_alias_works")),
                Some(ConstantInfo::Thm(_)),
            ));
            assert_eq!(fresh.engine.logical_root(&KVMap::new()), fresh_root);
            drop(checked);
            drop(fresh);
            drop(downstream);

            // Selection is source authority, not mere availability of checked
            // definitions. A helper used by A is still not an enabled alias.
            imported
                .enable_imported_syntax(&[], ParserRegistryLimits::default())
                .unwrap();
            assert!(projection(&imported).aliases().is_empty());
            refused(&imported, &[("B", RELAY)]);
            imported
                .enable_imported_syntax(&[name("A")], ParserRegistryLimits::default())
                .unwrap();
            refused(
                &imported,
                &[(
                    "HelperLeak",
                    r#"module
prelude
public import A
public syntax stolen := Helpers.basePiece
"#,
                )],
            );
            let private = refused(
                &imported,
                &[(
                    "PrivateLeak",
                    r#"module
prelude
public import Init.Prelude
import A
syntax (name := leaked) "privateAlias% " A.remotePiece : term
"#,
                )],
            );
            assert_eq!(
                private.disposition(),
                ("capability", false, 5),
                "{private:?}"
            );

            // An unchanged, correctly checked alias-shaped definition with
            // declMeta/compiler code alone must not acquire source authority.
            let untagged = reencode_metadata(owner, |metadata| {
                metadata
                    .meta
                    .retain(|declaration| *declaration != name("A.remotePiece"));
            });
            let untagged_private = source_extensions::decode(
                &blocks(&untagged.companions.as_ref().unwrap().private),
                Default::default(),
            )
            .unwrap();
            assert!(!untagged_private.meta.contains(&name("A.remotePiece")));
            assert!(untagged_private.decl_meta.contains(&name("A.remotePiece")));
            let mut untagged_import = load(&[helper, &untagged], &name("A"));
            untagged_import
                .enable_imported_syntax(&[name("A")], ParserRegistryLimits::default())
                .unwrap();
            assert!(projection(&untagged_import).aliases().is_empty());
            refused(&untagged_import, &[("B", RELAY)]);
            drop(untagged_import);

            // The selected A declaration is unchanged. Its unselected helper
            // has a valid noncomputable annotation, so reusing the flattened
            // logical data would silently change executable semantics.
            let overridden = reencode_metadata(helper, |metadata| {
                metadata.noncomputable.push(name("Helpers.basePiece"));
            });
            let mut overridden_import = load(&[&overridden, owner], &name("A"));
            let root_before = overridden_import.engine.logical_root(&KVMap::new());
            let error = overridden_import
                .enable_imported_syntax(&[name("A")], ParserRegistryLimits::default())
                .expect_err("an overridden transitive helper invalidates alias preparation");
            assert!(!error.is_resource(), "{error:?}");
            assert!(overridden_import.parser_selection.is_empty());
            assert_eq!(
                overridden_import.engine.logical_root(&KVMap::new()),
                root_before
            );
            assert_eq!(imported.engine.logical_root(&KVMap::new()), imported_root);
        })
        .unwrap()
        .join()
        .unwrap();
}
