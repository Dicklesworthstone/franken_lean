//! One macro_rules command can generate several independently checked producers.
use super::*;

const MIXED: &[u8] = br#"module
prelude
public import Init.Notation
public meta import Init.Notation
public section
namespace A_B
syntax (name := c) "mixedTerm! " term : term
end A_B
namespace A
syntax (name := B_c) "mixedCommand! " ident : command
end A
macro_rules
  | `(mixedTerm! $_x:num) => `(11)
  | `(command| mixedCommand! $n:ident) => `(command| abbrev $n:ident : Nat := 20)
  | `(mixedTerm! $_x) => `(13)
"#;
const USE_MIXED: &[u8] = br#"module
prelude
public import Mixed
public section
mixedCommand! generated
theorem commandWorks : Eq generated 20 := Eq.refl 20
theorem firstClause : Eq (mixedTerm! 3) 11 := Eq.refl 11
theorem lastClause : Eq (mixedTerm! Nat.zero) 13 := Eq.refl 13
"#;

#[test]
fn mixed_macro_rules_preserve_first_kind_order_and_colliding_aux_names() {
    if notation_fixture().is_none() {
        return;
    }
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let mixed = name("Mixed");
            let consumer = name("UseMixed");
            let inputs = [
                SourceModuleInput {
                    name: &mixed,
                    source: MIXED,
                },
                SourceModuleInput {
                    name: &consumer,
                    source: USE_MIXED,
                },
            ];
            let mut artifact = {
                let mut session = SourceModuleSession::from_lean_imports(
                    load(&[], &name("Init.Notation")),
                    KVMap::new(),
                    limits(),
                    SourceModuleCacheLimits::default(),
                );
                let checked = session
                    .compile(&inputs, &consumer, OleanWriteBudget::default())
                    .unwrap()
                    .into_complete()
                    .unwrap();
                checked
                    .artifacts
                    .into_iter()
                    .find(|artifact| artifact.name == mixed)
                    .unwrap()
            };
            // The keys flatten to one aux_def suggestion. The first syntactic
            // occurrence takes index one even though its Name sorts after the other.
            let term = name("_aux_Mixed___macroRules_A_B_c_1");
            let command = name("_aux_Mixed___macroRules_A_B_c_2");
            let expected = [
                MacroEntry {
                    key: name("A_B.c"),
                    declaration: term.clone(),
                    scope: None,
                },
                MacroEntry {
                    key: name("A.B_c"),
                    declaration: command.clone(),
                    scope: None,
                },
            ];
            let companions = artifact.companions.as_ref().unwrap();
            for bytes in [&artifact.bytes, &companions.server, &companions.private] {
                let blocks = OleanView::parse(bytes)
                    .unwrap()
                    .extension_payloads(OleanWalkBudget::default(), 32 << 20)
                    .unwrap();
                assert_eq!(
                    source_extensions::macros::decode(&blocks, Default::default()).unwrap(),
                    expected
                );
            }
            let code = artifact
                .compile_ir(SourceModuleIrLimits::new(EngineExecutionLimits::new(
                    Budget::for_stack_bytes(STACK),
                )))
                .unwrap()
                .into_complete()
                .unwrap();
            if let Some(lean) = reference() {
                let dir = reference_directory();
                write_artifact(&dir, &artifact, &code.bytes);
                std::fs::write(dir.join("UseMixed.lean"), USE_MIXED).unwrap();
                run(&lean, &dir, "UseMixed.lean", true);
            }
            let decoded = crate::decode_ir_artifact(&code.bytes, 32 << 20).unwrap();
            let mut imported = load(&[&artifact], &mixed);
            imported
                .enable_imported_syntax(
                    std::slice::from_ref(&mixed),
                    ParserRegistryLimits::default(),
                )
                .unwrap();
            let checked = imported.check_source_modules_with_deferred_imported_macros(
                &inputs[1..],
                &consumer,
                &KVMap::new(),
                limits(),
                macro_inputs(&decoded),
                None,
            );
            assert!(checked.states.is_some(), "{checked:?}");
            assert_eq!(
                checked
                    .attempts
                    .iter()
                    .map(|attempt| attempt.declaration.clone())
                    .collect::<BTreeSet<_>>(),
                [term, command].into_iter().collect()
            );
            assert!(
                checked
                    .attempts
                    .iter()
                    .all(|attempt| attempt.vm_usage.is_some())
            );
            let checked = checked.outcome.into_complete().unwrap().unwrap();
            for theorem in ["commandWorks", "firstClause", "lastClause"] {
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
