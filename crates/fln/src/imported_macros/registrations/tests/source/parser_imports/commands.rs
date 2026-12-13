//! Custom imported commands cross the real parser, macro VM and checker.
//!
//! The library is constructed and independently admitted, not Reference parity
//! evidence. Canonical declaration shapes come from the native parser itself;
//! the IR selects that parsed child without printing, reparsing or inventing
//! runtime layouts. Parentheses keep the nested command within one command slice.
use super::*;
use crate::source_check::SourceCheckError;
use crate::source_check::modules::SourceModuleCheckError;
use fln_core::name::LeafView;

#[derive(Clone, Copy, Debug)]
enum Payload {
    BuiltinCommand,
    Definition,
    PublicDefinition,
    Theorem,
    Example,
    Check,
    Namespace,
    Container,
}

fn structural_name(value: &Name) -> Expr {
    match value.leaf_view() {
        LeafView::Anonymous => constant("Lean.Name.anonymous"),
        LeafView::Str(component) => apply(
            "Lean.Name.str",
            [structural_name(&value.parent()), string(component)],
        ),
        LeafView::Num(component) => apply(
            "Lean.Name.num",
            [structural_name(&value.parent()), natural(component)],
        ),
    }
}

fn sequence(parts: impl IntoIterator<Item = Expr>) -> Expr {
    let mut parts = parts.into_iter();
    let Some(first) = parts.next() else {
        return apply("Lean.ParserDescr.const", [literal_name("ppSpace")]);
    };
    parts.fold(first, |left, right| {
        apply(
            "Lean.ParserDescr.binary",
            [literal_name("andthen"), left, right],
        )
    })
}

fn symbol(value: &str) -> Expr {
    apply("Lean.ParserDescr.symbol", [string(value)])
}

fn syntax_description(syntax: &Syntax) -> Expr {
    match syntax {
        Syntax::Node { kind, args, .. } => apply(
            "Lean.ParserDescr.node",
            [
                structural_name(kind),
                natural(1022),
                sequence(args.iter().map(syntax_description)),
            ],
        ),
        Syntax::Atom { val, .. } => symbol(val),
        Syntax::Ident { val, .. } if *val == name("TYPE") || *val == name("VALUE") => {
            apply("Lean.ParserDescr.cat", [literal_name("term"), natural(0)])
        }
        Syntax::Ident { val, .. } if *val == name("TARGET") => {
            apply("Lean.ParserDescr.const", [literal_name("ident")])
        }
        Syntax::Ident { .. } => panic!("the canonical template has an unmarked identifier"),
        Syntax::Missing => panic!("the canonical template must be completely parsed"),
    }
}

fn payload_description(payload: Payload) -> Expr {
    if matches!(payload, Payload::BuiltinCommand) {
        return apply(
            "Lean.ParserDescr.cat",
            [literal_name("command"), natural(0)],
        );
    }
    if matches!(payload, Payload::Namespace) {
        let syntax = fln_parse::command_scope::trees::tree(b"namespace TARGET")
            .unwrap()
            .unwrap();
        return syntax_description(&syntax);
    }
    let source = match payload {
        Payload::Definition | Payload::Container => "def TARGET : TYPE := VALUE",
        Payload::PublicDefinition => "public def TARGET : TYPE := VALUE",
        Payload::Theorem => "theorem TARGET : TYPE := VALUE",
        Payload::Example => "example : TYPE := VALUE",
        Payload::Check => "#check VALUE",
        Payload::BuiltinCommand | Payload::Namespace => unreachable!(),
    };
    let parsed = fln_parse::parse_source_command(source.as_bytes()).unwrap();
    let description = syntax_description(parsed.syntax());
    if matches!(payload, Payload::Container) {
        apply(
            "Lean.ParserDescr.node",
            [literal_name("null"), natural(1022), description],
        )
    } else {
        description
    }
}

fn command_rows(kind: &str, declaration: &str, token: &str, namespace: Option<&str>) -> Vec<Obj> {
    vec![
        scope(
            Obj::mk_ctor(wire::PARSER_ENTRY_TOKEN, vec![Obj::mk_string(token)], &[]),
            namespace,
        ),
        scope(
            Obj::mk_ctor(wire::PARSER_ENTRY_KIND, vec![inject_name(&name(kind))], &[]),
            None,
        ),
        scope(
            Obj::mk_ctor(
                wire::PARSER_ENTRY_PARSER,
                vec![
                    inject_name(&name("command")),
                    inject_name(&name(declaration)),
                    Obj::mk_nat(1000),
                ],
                &[],
            ),
            namespace,
        ),
    ]
}

fn command_fixture(payload: Payload, selected: Option<u64>) -> (SourceOleanImport, Vec<IrModule>) {
    let (imported, code, _) = command_fixture_with_foundation(payload, selected, false);
    (imported, code)
}

fn check_with_command_hygiene(
    imported: &SourceOleanImport,
    code: &[IrModule],
    source: &str,
) -> crate::source_check::modules::SourceMacroModuleCheck {
    use crate::source_check::modules::{SourceModuleCheckLimits, SourceModuleMacroInputs};

    let module = name("Main");
    imported.check_source_modules_with_imported_macros(
        &[crate::SourceModuleInput {
            name: &module,
            source: source.as_bytes(),
        }],
        &module,
        &KVMap::new(),
        SourceModuleCheckLimits::new(crate::source_check::SourceCheckLimits::new(admission())),
        SourceModuleMacroInputs {
            code,
            partition: &VerifiedPartition::user_fixture(),
            user_declarations: &users(code),
            registry_limits: MacroRegistryLimits::default(),
            context: MacroContext {
                current_macro_scope: 0,
                ..context()
            },
            state: MacroState::default(),
            limits: MacroTreeLimits::default(),
        },
        None,
    )
}

fn command_artifact_fixture(
    payload: Payload,
    selected: Option<u64>,
) -> (SourceOleanImport, Vec<IrModule>, batches::FixtureArtifacts) {
    command_fixture_with_foundation(payload, selected, true)
}

fn command_fixture_with_foundation(
    payload: Payload,
    selected: Option<u64>,
    include_foundation: bool,
) -> (SourceOleanImport, Vec<IrModule>, batches::FixtureArtifacts) {
    let mut constants = Vec::new();
    for declaration in crate::imported_parsers::fixture_declarations() {
        match declaration {
            crate::Declaration::Inductive(block) => {
                constants.extend(block.types.into_iter().map(ConstantInfo::Induct));
                constants.extend(block.ctors.into_iter().map(ConstantInfo::Ctor));
                constants.extend(block.recursors.into_iter().map(ConstantInfo::Rec));
            }
            crate::Declaration::Defn(value) => constants.push(ConstantInfo::Defn(value)),
            _ => panic!("fixed parser datatype fixture"),
        }
    }
    let payload = payload_description(payload);
    let mut rows = Vec::new();
    for (kind, declaration, token, namespace) in [
        (
            "SourceLibrary.declare",
            "SourceLibrary.commandParser",
            "declare!",
            None,
        ),
        (
            "SourceLibrary.scopedDeclare",
            "SourceLibrary.scopedCommandParser",
            "scopedDeclare!",
            Some("SourceCommands"),
        ),
    ] {
        let description = apply(
            "Lean.ParserDescr.node",
            [
                literal_name(kind),
                natural(1022),
                sequence([symbol(token), symbol("("), payload.clone(), symbol(")")]),
            ],
        );
        constants.push(definition(
            declaration,
            constant(wire::PARSER_DESCR_TYPE),
            description,
        ));
        rows.extend(command_rows(kind, declaration, token, namespace));
    }
    let mut body = natural(0);
    for binder in ["state", "context", "syntax"] {
        body = Expr::lam(name(binder), constant("Nat"), body, BinderInfo::Default);
    }
    constants.push(definition(
        "SourceLibrary.commandMacro",
        constant("Lean.Macro"),
        body,
    ));
    let registrations = selected.map(|_| {
        [
            ("SourceLibrary.declare", "SourceLibrary.commandMacro", None),
            (
                "SourceLibrary.scopedDeclare",
                "SourceLibrary.commandMacro",
                Some("SourceCommands"),
            ),
        ]
    });
    let ir = selected.map(|index| selecting_function("SourceLibrary.commandMacro", index));
    let extra_rows = registrations
        .as_ref()
        .map_or(&[][..], |rows| rows.as_slice());
    let (mut imported, code, retained) = if include_foundation {
        batches::artifact_build_fixture_with_parser_metadata(
            extra_rows,
            &constants,
            &rows,
            ir.as_slice(),
        )
    } else {
        let (imported, code) = batches::artifact_import_fixture_with_parser_metadata(
            extra_rows,
            &constants,
            &rows,
            ir.as_slice(),
        );
        (imported, code, Vec::new())
    };
    imported
        .enable_imported_syntax(&[name("SourceLibrary")], ParserRegistryLimits::default())
        .unwrap();
    (imported, code, retained)
}

#[test]
fn imported_custom_commands_admit_named_declarations_between_ordinary_commands() {
    let (imported, code) = command_fixture(Payload::Definition, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    let report = check(
        &imported,
        &code,
        &[(
            "Main",
            "prelude\nimport SourceLibrary\n\
            def before : Nat := 7\n\
            declare! (def first : Nat := 41)\n\
            declare! (def second : Nat := 42)\n\
            def after : Nat := second\n\
            theorem verified : first = 41 := by rfl",
        )],
        MacroTreeLimits::default(),
        None,
    );
    let checked = succeeded(&report);
    for (declaration, value) in [("before", 7), ("first", 41), ("second", 42), ("after", 42)] {
        assert_declared_value(&checked.checked.engine, declaration, value);
    }
    assert!(
        checked
            .checked
            .engine
            .environment()
            .contains(&name("verified"))
    );
    assert_eq!(
        report.attempts.len(),
        2,
        "each imported command expands once"
    );
    assert!(
        report
            .attempts
            .iter()
            .all(|attempt| attempt.declaration == name("SourceLibrary.commandMacro"))
    );
    // Two command expansions plus verified's native rfl enter fresh scopes;
    // pin evalTactic (Tactic/Basic.lean:194) does so before candidate lookup.
    assert_eq!(
        report.states.as_ref().unwrap()[&name("Main")].macro_scope,
        17 + 2 + 1
    );
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
    assert!(!imported.engine.environment().contains(&name("first")));
}

#[test]
fn mixed_imported_commands_expand_native_templates_in_their_declarations_once() {
    let (imported, code) = command_fixture(Payload::Definition, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    let report = check(
        &imported,
        &code,
        &[(
            "Main",
            "prelude\nimport SourceLibrary\n\
             macro \"nativeValue\" : term => `(0 + 11)\n\
             declare! (def mixedCommand : Nat := nativeValue)\n\
             theorem verified : mixedCommand = 11 := by rfl",
        )],
        MacroTreeLimits::default(),
        None,
    );
    let checked = succeeded(&report);
    assert_declared_value(&checked.checked.engine, "mixedCommand", 11);
    assert_eq!(checked.checked.theorems, 1);
    assert_eq!(report.attempts.len(), 4);
    assert_eq!(
        report.attempts[0].declaration,
        name("SourceLibrary.commandMacro")
    );
    assert!(
        report.attempts[1]
            .native_functions
            .iter()
            .any(|name| name == "source-template:quoted")
    );
    assert_eq!(
        report.states.as_ref().unwrap()[&name("Main")].macro_scope,
        22
    );
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
    assert!(
        !imported
            .engine
            .environment()
            .contains(&name("mixedCommand"))
    );
}

#[test]
fn imported_custom_command_declarations_reach_program_execution() {
    let (imported, code) = command_fixture(Payload::Definition, Some(2));
    let declarations = users(&code);
    let compilation =
        MacroCompilationInputs::new(code, VerifiedPartition::user_fixture(), declarations);
    let report = execute_graph(
        &imported,
        compilation,
        &[(
            "Main",
            "prelude\nimport SourceLibrary\n\
            declare! (def chosen : Nat := 42)\n#eval chosen",
        )],
        crate::source_check::modules::execution::SourceProgramLimits::new(execution_limits()),
        MacroRegistryLimits::default(),
        None,
    );
    let Outcome::Complete(Ok(program)) = &report.outcome else {
        panic!("{report:?}")
    };
    let batch = &program.modules[0].commands.batch;
    assert_eq!(batch.source_evaluation_indices.len(), 1);
    let index = batch.source_evaluation_indices[0];
    assert_eq!(
        crate::closed_vm_value(&batch.executions[index].exit)
            .unwrap()
            .unwrap(),
        crate::ClosedVmValue::Scalar(42)
    );
    assert_eq!(report.attempts.len(), 1);
    assert!(report.completed_vm_usage.steps > 0);
    assert!(report.states.is_some());
}

#[test]
fn builtin_command_operands_reenter_the_imported_grammar_with_original_source_positions() {
    let (imported, code) = command_fixture(Payload::BuiltinCommand, Some(2));
    let source = "prelude\r\nimport SourceLibrary\r\n\
        declare! (declare! (def chosen : Nat := 42))\r\n\
        def copied : Nat := chosen";
    let report = check(
        &imported,
        &code,
        &[("Main", source)],
        MacroTreeLimits::default(),
        None,
    );
    let checked = succeeded(&report);
    assert_declared_value(&checked.checked.engine, "chosen", 42);
    assert_declared_value(&checked.checked.engine, "copied", 42);
    assert_eq!(report.attempts.len(), 2);
    assert_eq!(
        report.states.as_ref().unwrap()[&name("Main")].macro_scope,
        19
    );

    let declarations = users(&code);
    let compilation =
        MacroCompilationInputs::new(code, VerifiedPartition::user_fixture(), declarations);
    let source = format!("{source}\r\n#eval copied");
    let executed = execute_graph(
        &imported,
        compilation,
        &[("Main", &source)],
        crate::source_check::modules::execution::SourceProgramLimits::new(execution_limits()),
        MacroRegistryLimits::default(),
        None,
    );
    let Outcome::Complete(Ok(program)) = &executed.outcome else {
        panic!("{executed:?}")
    };
    let batch = &program.modules[0].commands.batch;
    assert_eq!(batch.source_evaluation_indices.len(), 1);
    let index = batch.source_evaluation_indices[0];
    assert_eq!(
        crate::closed_vm_value(&batch.executions[index].exit)
            .unwrap()
            .unwrap(),
        crate::ClosedVmValue::Scalar(42)
    );
    assert_eq!(executed.attempts.len(), 2);
    assert!(executed.completed_vm_usage.steps > 0);
    assert!(executed.states.is_some());
}

const MUTUAL_COMMAND_SOURCE: &str = r#"prelude
import SourceLibrary
declare! (
  mutual
    def first : Bool + Nat := 3 + second
    def second : Bool + Nat := 7 + 11
  end)
theorem verified : first = 11 := by rfl
"#;

#[test]
fn imported_custom_commands_admit_mutual_groups_once_with_both_hygiene_modes() {
    let (imported, code) = command_fixture(Payload::BuiltinCommand, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    for command_hygiene in [false, true] {
        let report = if command_hygiene {
            check_with_command_hygiene(&imported, &code, MUTUAL_COMMAND_SOURCE)
        } else {
            check(
                &imported,
                &code,
                &[("Main", MUTUAL_COMMAND_SOURCE)],
                MacroTreeLimits::default(),
                None,
            )
        };
        let checked = &succeeded(&report).checked;
        assert_eq!(checked.theorems, 1);
        assert_declared_value(&checked.engine, "first", 11);
        assert_declared_value(&checked.engine, "second", 11);
        assert_eq!(
            report
                .attempts
                .iter()
                .filter(|attempt| attempt.declaration == name("SourceLibrary.commandMacro"))
                .count(),
            1,
            "the complete command expands once before its members are checked"
        );
        assert_eq!(report.attempts.len(), 9);
        assert!(report.completed_vm_usage.steps > 0);
    }
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
    for declaration in ["first", "second", "verified"] {
        assert!(!imported.engine.environment().contains(&name(declaration)));
    }
}

#[test]
fn imported_custom_command_mutual_groups_reach_program_execution() {
    let (imported, code) = command_fixture(Payload::BuiltinCommand, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    let declarations = users(&code);
    let compilation =
        MacroCompilationInputs::new(code, VerifiedPartition::user_fixture(), declarations);
    let source = format!("{MUTUAL_COMMAND_SOURCE}\n#eval first");
    let report = execute_graph(
        &imported,
        compilation,
        &[("Main", &source)],
        crate::source_check::modules::execution::SourceProgramLimits::new(execution_limits()),
        MacroRegistryLimits::default(),
        None,
    );
    let Outcome::Complete(Ok(program)) = &report.outcome else {
        panic!("{report:?}")
    };
    let batch = &program.modules[0].commands.batch;
    assert_eq!(batch.source_evaluation_indices.len(), 1);
    let index = batch.source_evaluation_indices[0];
    assert_eq!(
        crate::closed_vm_value(&batch.executions[index].exit)
            .unwrap()
            .unwrap(),
        crate::ClosedVmValue::Scalar(11)
    );
    assert!(batch.engine.environment().contains(&name("first")));
    assert!(batch.engine.environment().contains(&name("second")));
    assert_eq!(report.attempts.len(), 9);
    assert!(report.states.is_some());
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
}

#[test]
fn imported_custom_command_mutual_groups_reject_late_errors_and_share_all_budgets() {
    let (imported, code) = command_fixture(Payload::BuiltinCommand, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    for group in [
        "def first : Nat := 42\n    def second : Nat := True",
        "theorem first : True := True.intro\n    theorem second : False := True.intro",
        "def first : Nat := 42\n    theorem second : True := True.intro",
    ] {
        let source = format!(
            "prelude\nimport SourceLibrary\ndef checkedPrefix : Nat := 7\n\
             declare! (\n  mutual\n    {group}\n  end)"
        );
        for report in [
            check(
                &imported,
                &code,
                &[("Main", &source)],
                MacroTreeLimits::default(),
                None,
            ),
            check_with_command_hygiene(&imported, &code, &source),
        ] {
            assert!(
                matches!(report.outcome, Outcome::Complete(Err(_))),
                "{report:?}"
            );
            assert!(report.states.is_none());
        }
    }

    let files = [("Main", MUTUAL_COMMAND_SOURCE)];
    let complete = check(&imported, &code, &files, MacroTreeLimits::default(), None);
    let expected = succeeded(&complete).checked.result_logical_root;
    let mut exact = MacroTreeLimits::default();
    exact.dispatch.max_attempts = complete.attempts.len() as u64;
    exact.dispatch.execution.vm.max_steps = complete.completed_vm_usage.steps;
    exact.max_visits = complete.tree_usage.visits;
    exact.generation.max_nodes = complete.tree_usage.generated_nodes;
    exact.generation.max_bytes = complete.tree_usage.generated_bytes;
    let replay = check(&imported, &code, &files, exact, None);
    assert_eq!(succeeded(&replay).checked.result_logical_root, expected);
    for resource in ["attempts", "steps", "visits", "nodes", "bytes"] {
        let mut limits = exact;
        match resource {
            "attempts" => limits.dispatch.max_attempts -= 1,
            "steps" => limits.dispatch.execution.vm.max_steps -= 1,
            "visits" => limits.max_visits -= 1,
            "nodes" => limits.generation.max_nodes -= 1,
            "bytes" => limits.generation.max_bytes -= 1,
            _ => unreachable!(),
        }
        let stopped = check(&imported, &code, &files, limits, None);
        assert!(
            matches!(stopped.outcome, Outcome::Inconclusive(_)),
            "{resource}: {stopped:?}"
        );
        assert!(stopped.states.is_none(), "{resource}");
    }
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
    for declaration in ["checkedPrefix", "first", "second", "verified"] {
        assert!(!imported.engine.environment().contains(&name(declaration)));
    }
}

#[test]
fn custom_command_scopes_restore_and_do_not_escape_source_modules() {
    let (imported, code) = command_fixture(Payload::Definition, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    let report = check(
        &imported,
        &code,
        &[
            (
                "Main",
                "prelude\nimport Library\ndeclare! (def next : Nat := inside)",
            ),
            (
                "Library",
                "prelude\nimport SourceLibrary\nsection\nopen scoped SourceCommands\n\
            scopedDeclare! (def inside : Nat := 17)\nend\n\
            declare! (def afterScope : Nat := 19)",
            ),
        ],
        MacroTreeLimits::default(),
        None,
    );
    let checked = succeeded(&report);
    for (declaration, value) in [("inside", 17), ("afterScope", 19), ("next", 17)] {
        assert_declared_value(&checked.checked.engine, declaration, value);
    }
    for source in [
        "prelude\nimport SourceLibrary\nscopedDeclare! (def unavailable : Nat := 1)",
        "prelude\nimport SourceLibrary\nsection\nopen scoped SourceCommands\nscopedDeclare! (def priorValue : Nat := 1)\nend\nscopedDeclare! (def unavailable : Nat := 2)",
    ] {
        let failed = check(
            &imported,
            &code,
            &[("Main", source)],
            MacroTreeLimits::default(),
            None,
        );
        assert!(
            matches!(failed.outcome, Outcome::Complete(Err(_))),
            "{failed:?}"
        );
        assert!(failed.states.is_none());
    }
    let isolated = check(
        &imported,
        &code,
        &[
            (
                "Main",
                "prelude\nimport Library\nscopedDeclare! (def unavailable : Nat := 2)",
            ),
            (
                "Library",
                "prelude\nimport SourceLibrary\nopen scoped SourceCommands\nscopedDeclare! (def available : Nat := 1)",
            ),
        ],
        MacroTreeLimits::default(),
        None,
    );
    assert!(
        matches!(isolated.outcome, Outcome::Complete(Err(_))),
        "{isolated:?}"
    );
    assert!(isolated.states.is_none());
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
}

#[test]
fn imported_custom_commands_check_examples_without_publishing_declarations() {
    let (imported, code) = command_fixture(Payload::Example, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    let prefix = "prelude\nimport SourceLibrary\nmacro \"nativeValue\" : term => `(0 + 11)\n";
    // `namespace Scoped` registers the namespace in the environment, as the pin's
    // `registerNamespace` does, so the baseline opens and closes it too and the comparison
    // isolates the three examples.
    let without_examples =
        format!("{prefix}namespace Scoped\nvariable (P : Prop) (h : P)\nend Scoped");
    let source = format!(
        "{prefix}\
         declare! (example : Nat := nativeValue)\n\
         declare! (example : 1 = 1 := by rfl)\n\
         namespace Scoped\nvariable (P : Prop) (h : P)\n\
         declare! (example : P := h)\nend Scoped"
    );
    for command_hygiene in [false, true] {
        let run = |source: &str| {
            if command_hygiene {
                check_with_command_hygiene(&imported, &code, source)
            } else {
                check(
                    &imported,
                    &code,
                    &[("Main", source)],
                    MacroTreeLimits::default(),
                    None,
                )
            }
        };
        let baseline = run(&without_examples);
        let baseline = &succeeded(&baseline).checked;
        let report = run(&source);
        let checked = &succeeded(&report).checked;
        assert_eq!(checked.theorems, 0);
        assert_eq!(checked.result_logical_root, baseline.result_logical_root);
        assert_eq!(
            checked.engine.environment().len(),
            baseline.engine.environment().len()
        );
        assert!(!checked.engine.environment().contains(&name("_example")));
        assert_eq!(
            report
                .attempts
                .iter()
                .filter(|attempt| attempt.declaration == name("SourceLibrary.commandMacro"))
                .count(),
            3
        );
        assert!(report.attempts.iter().any(|attempt| {
            attempt
                .native_functions
                .iter()
                .any(|name| name == "source-template:quoted")
        }));
        assert!(report.completed_vm_usage.steps > 0);
    }
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
}

#[test]
fn imported_custom_command_examples_reach_program_execution() {
    let (imported, code) = command_fixture(Payload::BuiltinCommand, Some(2));
    let declarations = users(&code);
    let compilation =
        MacroCompilationInputs::new(code, VerifiedPartition::user_fixture(), declarations);
    let report = execute_graph(
        &imported,
        compilation,
        &[(
            "Main",
            "prelude\nimport SourceLibrary\n\
             declare! (declare! (example : Nat := 42))\n#eval (43 : Nat)",
        )],
        crate::source_check::modules::execution::SourceProgramLimits::new(execution_limits()),
        MacroRegistryLimits::default(),
        None,
    );
    let Outcome::Complete(Ok(program)) = &report.outcome else {
        panic!("{report:?}")
    };
    let batch = &program.modules[0].commands.batch;
    assert_eq!(batch.base_logical_root, batch.result_logical_root);
    assert!(batch.source_admissions.is_empty());
    assert_eq!(batch.source_evaluation_indices.len(), 1);
    let index = batch.source_evaluation_indices[0];
    assert_eq!(
        crate::closed_vm_value(&batch.executions[index].exit)
            .unwrap()
            .unwrap(),
        crate::ClosedVmValue::Scalar(43)
    );
    assert_eq!(report.attempts.len(), 2);
    assert!(report.completed_vm_usage.steps > 0);
    assert!(report.states.is_some());
}

#[test]
fn imported_custom_command_false_examples_reach_checking_and_roll_back() {
    let (imported, code) = command_fixture(Payload::Example, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    let source = "prelude\nimport SourceLibrary\ndef priorValue : Nat := 7\n\
                  declare! (example : 0 = 1 := by rfl)";
    for report in [
        check(
            &imported,
            &code,
            &[("Main", source)],
            MacroTreeLimits::default(),
            None,
        ),
        check_with_command_hygiene(&imported, &code, source),
    ] {
        let Outcome::Complete(Err(SourceModuleCheckError::Source { error, .. })) = &report.outcome
        else {
            panic!("{report:?}")
        };
        assert!(
            matches!(error, SourceCheckError::Command { .. }),
            "{error:?}"
        );
        assert_eq!(
            report
                .attempts
                .iter()
                .filter(|attempt| attempt.declaration == name("SourceLibrary.commandMacro"))
                .count(),
            1
        );
        assert!(report.states.is_none());
    }
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
    assert!(!imported.engine.environment().contains(&name("priorValue")));
    assert!(!imported.engine.environment().contains(&name("_example")));
}

#[test]
fn imported_custom_command_examples_preserve_typed_limits_and_cancellation() {
    struct Cancel;
    impl fln_vm::interpreter::CancellationProbe for Cancel {
        fn is_cancelled(&self) -> bool {
            true
        }
    }

    let (imported, code) = command_fixture(Payload::Example, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    let source = "prelude\nimport SourceLibrary\n\
                  declare! (example : Nat := 1)\ndeclare! (example : Nat := 2)";
    for cancelled in [false, true] {
        let mut limits = MacroTreeLimits::default();
        limits.dispatch.max_attempts = 1;
        let probe = Cancel;
        let cancellation =
            cancelled.then_some(&probe as &dyn fln_vm::interpreter::CancellationProbe);
        let report = check(&imported, &code, &[("Main", source)], limits, cancellation);
        assert!(
            matches!(report.outcome, Outcome::Inconclusive(_)),
            "{report:?}"
        );
        assert_eq!(report.attempts.len(), usize::from(!cancelled));
        assert!(report.states.is_none());
        assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
    }
}

#[test]
fn custom_command_result_must_be_one_declaration_or_example() {
    for (payload, inner) in [
        (Payload::Check, "#check Nat"),
        (Payload::Namespace, "namespace Hidden"),
        (Payload::Container, "def nested : Nat := 0"),
    ] {
        let (imported, code) = command_fixture(payload, Some(2));
        let before = imported.engine.logical_root(&KVMap::new());
        let source =
            format!("prelude\nimport SourceLibrary\ndef priorValue : Nat := 7\ndeclare! ({inner})");
        let report = check(
            &imported,
            &code,
            &[("Main", &source)],
            MacroTreeLimits::default(),
            None,
        );
        assert!(
            matches!(report.outcome, Outcome::Complete(Err(_))),
            "{report:?}"
        );
        assert_eq!(
            report.attempts.len(),
            1,
            "{payload:?}: the actual macro result must be refused: {report:?}"
        );
        assert!(report.states.is_none());
        assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
        assert!(!imported.engine.environment().contains(&name("priorValue")));
    }
    // An atom is valid Syntax, but is not a declaration. This crosses syntax
    // conversion successfully and must still fail the command-result boundary.
    let (imported, code) = command_fixture(Payload::Definition, Some(0));
    let report = check(
        &imported,
        &code,
        &[(
            "Main",
            "prelude\nimport SourceLibrary\ndeclare! (def discarded : Nat := 0)",
        )],
        MacroTreeLimits::default(),
        None,
    );
    assert!(
        matches!(report.outcome, Outcome::Complete(Err(_))),
        "{report:?}"
    );
    assert_eq!(report.attempts.len(), 1);
    assert!(report.states.is_none());
}

#[test]
fn generated_false_theorem_still_crosses_kernel_checking_and_rolls_back() {
    let (imported, code) = command_fixture(Payload::Theorem, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    let good = check(
        &imported,
        &code,
        &[(
            "Main",
            "prelude\nimport SourceLibrary\ndeclare! (theorem good : 1 = 1 := by rfl)",
        )],
        MacroTreeLimits::default(),
        None,
    );
    assert!(
        succeeded(&good)
            .checked
            .engine
            .environment()
            .contains(&name("good"))
    );
    let bad = check(
        &imported,
        &code,
        &[(
            "Main",
            "prelude\nimport SourceLibrary\ndef priorValue : Nat := 7\ndeclare! (theorem bad : 0 = 1 := by rfl)",
        )],
        MacroTreeLimits::default(),
        None,
    );
    assert!(matches!(bad.outcome, Outcome::Complete(Err(_))), "{bad:?}");
    assert_eq!(bad.attempts.len(), 1, "{bad:?}");
    assert!(bad.states.is_none());
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
    assert!(!imported.engine.environment().contains(&name("bad")));
    assert!(!imported.engine.environment().contains(&name("priorValue")));
}

#[test]
fn a_command_parser_without_an_active_macro_cannot_grant_declaration_authority() {
    let (imported, code) = command_fixture(Payload::Definition, None);
    let before = imported.engine.logical_root(&KVMap::new());
    let report = check(
        &imported,
        &code,
        &[(
            "Main",
            "prelude\nimport SourceLibrary\ndeclare! (def unauthorized : Nat := 42)",
        )],
        MacroTreeLimits::default(),
        None,
    );
    assert!(
        matches!(report.outcome, Outcome::Complete(Err(_))),
        "{report:?}"
    );
    assert!(report.attempts.is_empty());
    assert!(report.states.is_none());
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
}

#[test]
fn custom_command_errors_keep_the_original_file_byte_offset() {
    let source = "prelude\r\nimport SourceLibrary\r\ndef α : Nat := 1\r\ndeclare! (def bad : Nat := unavailable)";
    // Returning the keyword atom fails at the invocation. Returning the
    // parsed command succeeds in expansion, then the pin diagnoses its
    // unbound identifier at 4:27. Both spans refer to the original UTF-8
    // bytes, including the preceding CRLFs and the two-byte alpha.
    for selected in [0, 2] {
        let (imported, code) = command_fixture(Payload::Definition, Some(selected));
        let report = check(
            &imported,
            &code,
            &[("Main", source)],
            MacroTreeLimits::default(),
            None,
        );
        let Outcome::Complete(Err(SourceModuleCheckError::Source { error, .. })) = &report.outcome
        else {
            panic!("{report:?}")
        };
        match (selected, error) {
            (0, SourceCheckError::ImportedMacro { offset, .. }) => {
                assert_eq!(*offset, source.find("declare!").unwrap());
            }
            (2, SourceCheckError::Command { offset, error, .. }) => {
                assert_eq!(*offset, source.find("unavailable").unwrap());
                assert!(error.to_string().contains("unavailable"), "{error:?}");
            }
            _ => panic!("unexpected error for child {selected}: {error:?}"),
        }
        assert_eq!(report.attempts.len(), 1);
        assert!(report.states.is_none());
    }
}

#[test]
fn module_export_routing_uses_the_expanded_command_declaration() {
    let (imported, code) = command_fixture(Payload::PublicDefinition, Some(2));
    let report = check(
        &imported,
        &code,
        &[
            (
                "Main",
                "prelude\nimport Api\nnoncomputable def copied : Nat := visible",
            ),
            (
                "Api",
                "module\nprelude\npublic import SourceLibrary\ndeclare! (public def visible : Nat := 17)",
            ),
        ],
        MacroTreeLimits::default(),
        None,
    );
    let checked = succeeded(&report);
    assert!(
        checked
            .checked
            .engine
            .environment()
            .contains(&name("visible"))
    );
    assert!(
        checked
            .checked
            .engine
            .environment()
            .contains(&name("copied"))
    );
    assert_eq!(report.attempts.len(), 1);
    let (imported, code) = command_fixture(Payload::Definition, Some(2));
    let report = check(
        &imported,
        &code,
        &[
            (
                "Main",
                "prelude\nimport Api\ndef unavailable : Nat := hidden",
            ),
            (
                "Api",
                "module\nprelude\npublic import SourceLibrary\ndeclare! (def hidden : Nat := 17)",
            ),
        ],
        MacroTreeLimits::default(),
        None,
    );
    assert!(
        matches!(report.outcome, Outcome::Complete(Err(_))),
        "{report:?}"
    );
    assert_eq!(report.attempts.len(), 1);
    assert!(report.states.is_none());
}

#[test]
fn imported_custom_commands_build_real_artifacts_without_native_preflight_rejection() {
    let (imported, code, retained) = command_artifact_fixture(Payload::Definition, Some(2));
    let before = imported.engine.logical_root(&KVMap::new());
    let declarations = users(&code);
    let compilation =
        MacroCompilationInputs::new(code, VerifiedPartition::user_fixture(), declarations);
    let built = super::super::modules::compile_deferred(
        &imported,
        compilation,
        &[(
            "Main",
            "prelude\nimport SourceLibrary\ndeclare! (def answer : Nat := 42)",
        )],
        MacroTreeLimits::default(),
        crate::OleanWriteBudget::default(),
        None,
    );
    let Outcome::Complete(Ok(product)) = &built.outcome else {
        panic!("{built:?}")
    };
    assert_eq!(built.attempts.len(), 1);
    assert_eq!(
        built.attempts[0].declaration,
        name("SourceLibrary.commandMacro")
    );
    assert!(built.states.is_some());
    assert_eq!(product.artifacts.len(), 1);
    assert_eq!(product.artifacts[0].report.constants, 1);
    let artifact = &product.artifacts[0];
    let mut inputs: Vec<_> = retained
        .iter()
        .map(|(name, artifact)| crate::OleanModuleInput {
            name,
            artifact,
            server_artifact: None,
            private_artifact: None,
        })
        .collect();
    inputs.push(crate::OleanModuleInput {
        name: &artifact.name,
        artifact: &artifact.bytes,
        server_artifact: None,
        private_artifact: None,
    });
    let rechecked = Engine::builder()
        .build_empty()
        .check_olean_modules(
            &inputs,
            &KVMap::new(),
            crate::OleanCheckLimits::new(4 * 1024 * 1024, admission().kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert_declared_value(&rechecked.engine, "answer", 42);
    assert_eq!(imported.engine.logical_root(&KVMap::new()), before);
    assert!(!imported.engine.environment().contains(&name("answer")));
}
