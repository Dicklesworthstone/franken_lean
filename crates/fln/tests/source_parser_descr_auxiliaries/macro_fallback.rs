//! Authored MacroM fallback is backed by the actual checked Prelude primitive.
use super::*;

// The syntax's final `term` has precedence zero. Parenthesize each invocation
// so the theorem's equality is outside the operand matched by these rules.
const FALLBACK_SOURCE: &str = r#"
open Lean
export Lean.Macro (throwUnsupported)
syntax "chooseFallback! " term : term
macro_rules | `(chooseFallback! $x) => `(41)
macro_rules
  | `(chooseFallback! 0) => do { let action := throwUnsupported; action }
  | `(chooseFallback! $x) => `(42)
theorem older_registration : (chooseFallback! 0) = (41 : Nat) := rfl
theorem newer_registration : (chooseFallback! 1) = (42 : Nat) := rfl
macro_rules | `(num| 7) => Macro.throwUnsupported
theorem builtin_fallback : (7 : Nat) = 7 := rfl
"#;

#[test]
fn checked_prelude_throw_unsupported_drives_source_checks_and_execution() {
    on_stack(|| {
        let base = imported_prelude();
        let before = base.logical_root(&KVMap::new());
        let Some(ConstantInfo::Defn(primitive)) = base
            .environment()
            .find(&name("Lean.Macro.throwUnsupported"))
        else {
            panic!("the actual checked Prelude must supply the macro primitive");
        };
        assert_eq!(primitive.safety, DefinitionSafety::Safe);
        fln::source_check::preflight_source_files(&[FALLBACK_SOURCE.as_bytes()])
            .expect("preflight must preserve the checked primitive's fallback syntax");
        let checked = checked(&base, FALLBACK_SOURCE);
        for theorem in [
            "older_registration",
            "newer_registration",
            "builtin_fallback",
        ] {
            assert!(matches!(
                checked.environment().find(&name(theorem)),
                Some(ConstantInfo::Thm(_))
            ));
        }
        assert!(
            base.check_source_files(
                &[FALLBACK_SOURCE
                    .replace("= (41 : Nat)", "= (42 : Nat)")
                    .as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .is_err(),
            "trying the second clause after a matched throw must not prove the wrong equality"
        );
        let source =
            format!("{FALLBACK_SOURCE}\n#eval Nat.add (chooseFallback! 0) (chooseFallback! 1)\n");
        let executed = base
            .execute_source_commands_with_checks(
                source.as_bytes(),
                &KVMap::new(),
                EngineExecutionLimits::new(limits().kernel),
            )
            .unwrap()
            .into_complete()
            .expect("the source execution path resolves the same checked primitive");
        let exit = &executed
            .batch
            .executions
            .last()
            .expect("a native evaluation")
            .exit;
        assert_eq!(
            fln::closed_vm_value(exit).unwrap(),
            Some(fln::ClosedVmValue::Scalar(83))
        );

        // Prelude exposes these definitions, so a real source module's public
        // import projection retains the checked primitive as well.
        let local = FALLBACK_SOURCE
            .replace("export Lean.Macro (throwUnsupported)\n", "")
            .replace(
                "let action := throwUnsupported",
                "let action := Macro.throwUnsupported",
            )
            .replace("syntax \"", "local syntax \"")
            .replace("macro_rules", "local macro_rules")
            .replace("theorem ", "public theorem ");
        let source = format!("module\npublic import Init.Prelude\n{local}");
        let imported = prelude_import();
        // Reuse this same checked receipt for the ordinary module-execution
        // door, whose unchecked body preflight runs before checked resolution.
        let executable =
            format!("{source}\n#eval Nat.add (chooseFallback! 0) (chooseFallback! 1)\n");
        let program = with_parser_modules(
            &[
                ("Main", &executable),
                ("Init", "prelude\nimport Init.Prelude\n"),
            ],
            |inputs, entry| {
                imported.execute_lean_source_modules(
                    inputs,
                    entry,
                    &KVMap::new(),
                    SourceProgramLimits::new(EngineExecutionLimits::new(limits().kernel)),
                    None,
                )
            },
        )
        .unwrap()
        .into_complete()
        .expect("module preflight and checked execution agree on supported fallback");
        let main = program.modules.last().expect("the Main module executed");
        assert_eq!(main.module, name("Main"));
        let batch = &main.commands.batch;
        let [index] = batch.source_evaluation_indices.as_slice() else {
            panic!("exactly one fallback expression is evaluated");
        };
        assert_eq!(
            fln::closed_vm_value(&batch.executions[*index].exit).unwrap(),
            Some(fln::ClosedVmValue::Scalar(83))
        );
        let mut session = parser_module_session(imported);
        let projected = checked_modules(
            &mut session,
            &[
                ("Main", &source),
                ("Init", "prelude\nimport Init.Prelude\n"),
            ],
        )
        .unwrap()
        .into_complete()
        .expect("public Prelude imports retain the supported local macro primitive");
        assert!(matches!(
            projected
                .checked
                .engine
                .environment()
                .find(&name("older_registration")),
            Some(ConstantInfo::Thm(_))
        ));
        assert_eq!(base.logical_root(&KVMap::new()), before);
    });
}

#[test]
fn shadowed_and_counterfeit_throw_unsupported_do_not_acquire_builtin_behavior() {
    on_stack(|| {
        let base = imported_prelude();
        for shadow in [
            "namespace Shadow\ndef Macro.throwUnsupported : Nat := 0\n",
            "namespace Other\ndef throwUnsupported : Nat := 0\nend Other\nnamespace Shadow\nexport Other (throwUnsupported)\n",
        ] {
            let spelling = if shadow.contains("export Other") {
                "throwUnsupported"
            } else {
                "Macro.throwUnsupported"
            };
            let source = format!(
                "open Lean\n{shadow}syntax \"shadowedFallback! \" term : term\n\
                 macro_rules | `(shadowedFallback! $x) => `($x)\n\
                 macro_rules | `(shadowedFallback! $x) => {spelling}\n\
                 theorem refused : shadowedFallback! (41 : Nat) = 41 := rfl\nend Shadow\n"
            );
            fln::source_check::preflight_source_files(&[source.as_bytes()])
                .expect("preflight leaves lexical binding authority to checked resolution");
            assert!(
                base.check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits())
                )
                .is_err()
            );
        }
        let seed = Engine::with_source_seed(limits())
            .unwrap()
            .into_complete()
            .unwrap();
        let counterfeit = checked(&seed, "def Lean.Macro.throwUnsupported : Nat := 0");
        let source = r#"
syntax "counterfeitFallback! " term : term
macro_rules | `(counterfeitFallback! $x) => `($x)
macro_rules | `(counterfeitFallback! $x) => Lean.Macro.throwUnsupported
theorem refused : counterfeitFallback! (41 : Nat) = 41 := rfl
"#;
        fln::source_check::preflight_source_files(&[source.as_bytes()])
            .expect("syntactic fallback is not evidence for the counterfeit declaration");
        assert!(
            counterfeit
                .check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits())
                )
                .is_err()
        );
    });
}
