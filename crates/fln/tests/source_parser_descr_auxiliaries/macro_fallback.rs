//! Authored MacroM fallback is backed by the actual checked Prelude primitive.

#![forbid(unsafe_code)]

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

        // Prelude exposes MacroM/Macro abbreviations but closes its expose
        // section before namespace Lean. The public throwUnsupported interface
        // is opaque; only the checked runtime receipt supplies its real body.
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
                ("Init", "module\nprelude\npublic import Init.Prelude\n"),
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
        assert!(matches!(
            batch
                .engine
                .environment()
                .find(&name("Lean.Macro.throwUnsupported")),
            Some(ConstantInfo::Axiom(_))
        ));
        let mut session = parser_module_session(imported);
        let projected = checked_modules(
            &mut session,
            &[
                ("Main", &source),
                ("Init", "module\nprelude\npublic import Init.Prelude\n"),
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
        assert!(matches!(
            projected
                .checked
                .engine
                .environment()
                .find(&name("Lean.Macro.throwUnsupported")),
            Some(ConstantInfo::Axiom(_))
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

#[test]
fn source_cannot_override_imported_macro_dependencies() {
    on_stack(|| {
        use fln::source_check::SourceCheckError;
        use fln::source_check::modules::SourceModuleCheckError;
        use fln_elab::externs::ExternTable;

        const PREFIX: &str = r#"
open Lean
syntax "lateGuard! " term : term
macro_rules | `(lateGuard! $x) => `(41)
macro_rules | `(lateGuard! 0) => Macro.throwUnsupported
theorem beforeLateOverride : (lateGuard! 0) = (41 : Nat) := rfl
"#;
        const ATTRIBUTE: &str = "attribute [extern \"franken_lean_late_unsupported\"] Lean.Macro.Exception.unsupportedSyntax\n";
        const STILL_QUOTED: &str = "theorem stillQuoted : (lateGuard! 1) = (41 : Nat) := rfl\n";

        fn assert_no_override(engine: &Engine) {
            assert!(
                ExternTable::read(engine.environment())
                    .unwrap()
                    .get(&name("Lean.Macro.Exception.unsupportedSyntax"))
                    .is_none()
            );
        }

        fn assert_attribute_refusal(error: SourceCheckError, source: &str) {
            let SourceCheckError::Scope {
                offset, message, ..
            } = error
            else {
                panic!("the imported-declaration attribute must refuse: {error:?}");
            };
            assert_eq!(source[offset..].trim(), ATTRIBUTE.trim());
            assert_eq!(
                message,
                "executable attributes cannot modify imported declarations"
            );
        }

        let base = imported_prelude();
        let root = base.logical_root(&KVMap::new());
        let prefix = checked(&base, PREFIX);
        assert_no_override(&prefix);
        assert!(matches!(
            prefix.environment().find(&name("beforeLateOverride")),
            Some(ConstantInfo::Thm(_))
        ));
        let prefix_root = prefix.logical_root(&KVMap::new());

        // Standalone externs may target owned constructors, but source cannot
        // modify this constructor from the checked Prelude import. Prove the
        // complete preceding macro/proof prefix works before checking that
        // exact ownership refusal at the attribute command.
        let source = format!("{PREFIX}{ATTRIBUTE}");
        let error = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .expect_err("source must not override an imported primitive dependency");
        assert_attribute_refusal(error, &source);
        // Retrying the successful prefix with an ordinary theorem still uses
        // its earlier quoted clause. No partial registration or metadata can
        // escape the failed source transaction into this branch.
        let still_quoted = checked(&base, &format!("{PREFIX}{STILL_QUOTED}"));
        assert!(matches!(
            still_quoted.environment().find(&name("stillQuoted")),
            Some(ConstantInfo::Thm(_))
        ));
        assert_eq!(prefix.logical_root(&KVMap::new()), prefix_root);
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert_no_override(&base);

        // Repeat through a public module import, where the primitive's logical
        // declaration is an axiom and its checked body lives only in the
        // receipt-bound runtime overlay. That implementation access grants no
        // authority to rewrite its imported executable dependencies.
        let local_prefix = PREFIX
            .replace("syntax \"", "local syntax \"")
            .replace("macro_rules", "local macro_rules")
            .replace("theorem ", "public theorem ");
        let module_prefix = format!("module\npublic import Init.Prelude\n{local_prefix}");
        let module_source = format!("{module_prefix}{ATTRIBUTE}");
        let init = "module\nprelude\npublic import Init.Prelude\n";
        let mut session = parser_module_session(prelude_import());
        let projected = checked_modules(&mut session, &[("Main", &module_prefix), ("Init", init)])
            .unwrap()
            .into_complete()
            .expect("the module prefix uses the real imported macro primitive");
        assert_no_override(&projected.checked.engine);
        assert!(matches!(
            projected
                .checked
                .engine
                .environment()
                .find(&name("Lean.Macro.throwUnsupported")),
            Some(ConstantInfo::Axiom(_))
        ));
        let projected_root = projected.checked.engine.logical_root(&KVMap::new());
        let error = checked_modules(&mut session, &[("Main", &module_source), ("Init", init)])
            .expect_err("public imports must retain imported-dependency attribute protection");
        let SourceModuleCheckError::Source { module, error } = error else {
            panic!("the later module source command must refuse: {error:?}");
        };
        assert_eq!(module, name("Main"));
        assert_attribute_refusal(error, &module_source);
        let continued = format!("{module_prefix}public {STILL_QUOTED}");
        let still_quoted = checked_modules(&mut session, &[("Main", &continued), ("Init", init)])
            .unwrap()
            .into_complete()
            .expect("a refused attribute leaves ordinary quoted rules usable");
        assert!(matches!(
            still_quoted
                .checked
                .engine
                .environment()
                .find(&name("stillQuoted")),
            Some(ConstantInfo::Thm(_))
        ));
        assert_eq!(
            projected.checked.engine.logical_root(&KVMap::new()),
            projected_root
        );
        assert_no_override(&projected.checked.engine);
    });
}
