use super::*;

const SYNTAX: &[u8] = br#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
namespace SyntaxOnly
syntax (name := probe) "physicalProbe! " term : term
syntax (name := taken) "physicalTaken! " term : term
scoped macro_rules | `(physicalTaken! $_x) => `(11)
end SyntaxOnly
"#;
const RULES: &[u8] = br#"module
prelude
public import SyntaxOnly
public section
macro_rules
  | `(physicalProbe! $_x:num) => `(20)
  | `(physicalProbe! $x) => `(Nat.succ $x)
"#;
const CONSUMER: &[u8] = br#"module
prelude
public import PhysicalRules
public section
theorem literalResult : Eq (physicalProbe! 7) 20 := Eq.refl 20
theorem termResult : Eq (physicalProbe! Nat.zero) 1 := Eq.refl 1
"#;

#[test]
fn source_rules_extend_a_physical_parser_and_execute_after_reimport() {
    if notation_fixture().is_none() {
        return;
    }
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let syntax = name("SyntaxOnly");
            let rules = name("PhysicalRules");
            let consumer = name("Consumer");
            let mut parser = {
                let mut session = SourceModuleSession::from_lean_imports(
                    load(&[], &name("Init.Notation")),
                    KVMap::new(),
                    limits(),
                    SourceModuleCacheLimits::default(),
                );
                let built = session
                    .compile(
                        &[SourceModuleInput {
                            name: &syntax,
                            source: SYNTAX,
                        }],
                        &syntax,
                        OleanWriteBudget::default(),
                    )
                    .unwrap()
                    .into_complete()
                    .unwrap();
                built.artifacts.into_iter().next().unwrap()
            };
            let mut imported = load(&[&parser], &syntax);
            imported
                .enable_imported_syntax(
                    std::slice::from_ref(&syntax),
                    ParserRegistryLimits::default(),
                )
                .unwrap();
            let modules = [
                SourceModuleInput {
                    name: &rules,
                    source: RULES,
                },
                SourceModuleInput {
                    name: &consumer,
                    source: CONSUMER,
                },
            ];
            let mut extension = {
                let built = imported.compile_source_modules_with_deferred_imported_macros(
                    &modules,
                    &consumer,
                    &KVMap::new(),
                    limits(),
                    macro_module_inputs(&[]),
                    OleanWriteBudget::default(),
                    None,
                );
                assert!(built.states.is_some(), "{built:?}");
                let built = built.outcome.into_complete().unwrap().unwrap();
                built
                    .artifacts
                    .into_iter()
                    .find(|artifact| artifact.name == rules)
                    .unwrap()
            };
            let code = extension
                .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
                    Budget::for_stack_bytes(STACK),
                )))
                .unwrap()
                .into_complete()
                .unwrap();
            let decoded = crate::decode_ir_artifact(&code.bytes, 32 << 20).unwrap();
            let blocks = OleanView::parse(&extension.bytes)
                .unwrap()
                .extension_payloads(OleanWalkBudget::default(), 32 << 20)
                .unwrap();
            assert!(
                source_extensions::parsers::decode(&blocks, Default::default())
                    .unwrap()
                    .is_empty()
            );
            let producer = name("_aux_PhysicalRules___macroRules_SyntaxOnly_probe_1");
            assert_eq!(
                source_extensions::macros::decode(&blocks, Default::default()).unwrap(),
                vec![MacroEntry {
                    key: name("SyntaxOnly.probe"),
                    declaration: producer.clone(),
                    scope: None
                }]
            );

            if let Some(lean) = reference() {
                let directory = reference_directory();
                let parser_code = parser
                    .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
                        Budget::for_stack_bytes(STACK),
                    )))
                    .unwrap()
                    .into_complete()
                    .unwrap();
                write_artifact(&directory, &parser, &parser_code.bytes);
                write_artifact(&directory, &extension, &code.bytes);
                std::fs::write(directory.join("Consumer.lean"), CONSUMER).unwrap();
                run(&lean, &directory, "Consumer.lean", true);
            }
            // The older compiled rule is scoped and dormant here. Omitting its IR
            // cannot turn its key into a parser with no earlier registrations.
            let conflicting = std::str::from_utf8(RULES)
                .unwrap()
                .replace("physicalProbe!", "physicalTaken!");
            let refused = imported.compile_source_modules_with_deferred_imported_macros(
                &[SourceModuleInput {
                    name: &rules,
                    source: conflicting.as_bytes(),
                }],
                &rules,
                &KVMap::new(),
                limits(),
                macro_module_inputs(&[]),
                OleanWriteBudget::default(),
                None,
            );
            assert!(refused.states.is_none(), "{refused:?}");
            let error = refused.outcome.into_complete().unwrap().unwrap_err();
            assert_eq!(error.disposition().0, "capability", "{error:?}");
            drop(imported);

            let mut fresh = load(&[&parser, &extension], &rules);
            fresh
                .enable_imported_syntax(
                    std::slice::from_ref(&syntax),
                    ParserRegistryLimits::default(),
                )
                .unwrap();
            let checked = fresh.check_source_modules_with_deferred_imported_macros(
                &modules[1..],
                &consumer,
                &KVMap::new(),
                limits(),
                macro_inputs(&decoded),
                None,
            );
            assert!(checked.states.is_some(), "{checked:?}");
            assert!(checked.completed_vm_usage.steps > 0);
            assert!(
                checked
                    .attempts
                    .iter()
                    .all(|a| a.declaration == producer && a.vm_usage.is_some())
            );
            let checked = checked.outcome.into_complete().unwrap().unwrap();
            for theorem in ["literalResult", "termResult"] {
                assert!(matches!(
                    checked.checked.engine.environment().find(&name(theorem)),
                    Some(ConstantInfo::Thm(_))
                ));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
