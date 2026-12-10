//! Whole-function motives for structural matches inside ordinary applications.
#![forbid(unsafe_code)]

use fln::{
    Budget, ConstantInfo, Engine, EngineAdmissionLimits, EngineExecutionError,
    EngineExecutionLimits, KVMap, Name, NatDefinitionFrontendError, Outcome, SourceCheckError,
    SourceCheckLimits, VmExit,
};
use fln_elab::{NatDefinitionElabError, source::SourceInferenceError};

fn limits() -> EngineExecutionLimits {
    EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn engine() -> Engine {
    Engine::with_source_seed(EngineAdmissionLimits::new(limits().kernel))
        .unwrap()
        .into_complete()
        .unwrap()
}
fn execute(source: &str, expected: &str) {
    execute_on(&engine(), source, expected);
}
fn execute_on(base: &Engine, source: &str, expected: &str) {
    let result = base
        .execute_source_definitions(&[source.as_bytes()], &KVMap::new(), limits())
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .expect("admission and execution must complete");
    let VmExit::Returned(value) = &result.executions.last().unwrap().exit else {
        panic!("contextual recursive execution must return");
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
        Some(expected)
    );
}
fn inference(error: &SourceCheckError) -> &SourceInferenceError {
    let SourceCheckError::Command { error, .. } = error else {
        panic!("expected a semantic elaboration refusal: {error:?}");
    };
    let mut error = error.as_ref();
    while let EngineExecutionError::BatchCommand { error: inner, .. } = error {
        error = inner;
    }
    let EngineExecutionError::Frontend(NatDefinitionFrontendError::Elaborate(
        NatDefinitionElabError::Inference(reason),
    )) = error
    else {
        panic!("expected a semantic elaboration refusal: {error:?}");
    };
    reason
}

#[test]
fn whole_body_induction_hypotheses_prove_and_execute_contextual_recursion() {
    // Exact sources and values independently accepted by Lean v4.32.0/8c9756b.
    for (source, expected) in [
        (
            "def loop (n : Nat) : Nat := (match n with | .zero => 0 | .succ k => loop k) + 1\ntheorem loopThree : loop 3 = 4 := rfl\n#eval loop 3",
            "4",
        ),
        (
            "def throughFunction (n : Nat) : Nat := (match n with | .zero => fun x => x | .succ k => fun x => throughFunction k + x) 7\ntheorem throughFunctionThree : throughFunction 3 = 28 := rfl\n#eval throughFunction 3",
            "28",
        ),
        (
            "def repeated (n : Nat) : String := (match n with | .zero => \"\" | .succ k => repeated k) ++ \"x\"\n#eval String.length (repeated 2)",
            "3",
        ),
    ] {
        execute(source, expected);
    }
    let checked = engine()
        .check_source_files(
            &[b"def loop (n : Nat) : Nat := (match n with | .zero => 0 | .succ k => loop k) + 1"],
            &KVMap::new(),
            SourceCheckLimits::new(limits().admission()),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let Some(ConstantInfo::Defn(definition)) = checked
        .engine
        .environment()
        .find(&Name::from_components(["loop"]))
    else {
        panic!("an ordinary checked definition is published");
    };
    assert!(!definition.value.has_fvar());
    assert!(!definition.value.has_expr_mvar());
}

#[test]
fn smart_unfolding_keeps_the_surrounding_context() {
    // Pinned Lean v4.32.0 (2026-12-10) prints `loop._sunfold` as
    // `fun n => (match n with | Nat.zero => 0 | k.succ => loop k) + 1` and accepts both
    // theorems below by `rfl`; `loop._sunfold 3 = 3 := rfl` is "Not a definitional equality".
    // Reading the bare selected match instead of its context gives 3 for `loop`, and a
    // function-typed `_sunfold` for `throughFunction`.
    const SOURCES: &str = "def loop (n : Nat) : Nat := (match n with | .zero => 0 | .succ k => loop k) + 1\n\
        def throughFunction (n : Nat) : Nat := (match n with | .zero => fun x => x | .succ k => fun x => throughFunction k + x) 7\n";
    let base = engine();
    let accepted = format!(
        "{SOURCES}theorem loopSunfold : loop._sunfold 3 = 4 := rfl\n\
         theorem throughSunfold : throughFunction._sunfold 3 = 28 := rfl\n"
    );
    base.check_source_files(
        &[accepted.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits().admission()),
    )
    .unwrap_or_else(|error| panic!("{accepted}\n{error:?}"))
    .into_complete()
    .unwrap();
    let refused = format!("{SOURCES}theorem bad : loop._sunfold 3 = 3 := rfl\n");
    let root = base.logical_root(&KVMap::new());
    let error = base
        .check_source_files(
            &[refused.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits().admission()),
        )
        .expect_err("`loop._sunfold 3` reduces to 4, as `loop 3` does");
    // An elaboration refusal, as the pin's; never a resource stop or an internal fault.
    let disposition = error.disposition();
    assert_eq!(
        (disposition.0, disposition.2),
        ("elaboration", 1),
        "{error:?}"
    );
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn pattern_aliases_do_not_capture_outer_arguments_or_the_current_major() {
    for (source, expected) in [
        (
            "def shadow (k n : Nat) : Nat := (match n with | .zero => k | .succ k => shadow 7 k) + k\ntheorem shadowTwo : shadow 9 2 = 30 := rfl\n#eval shadow 9 2",
            "30",
        ),
        (
            "def sum (n : Nat) : Nat := (match n with | .zero => 0 | .succ n => sum n) + n\ntheorem sumThree : sum 3 = 6 := rfl\n#eval sum 3",
            "6",
        ),
    ] {
        execute(source, expected);
    }
}

#[test]
fn context_distribution_retains_the_original_shared_match_type() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    // Distributing convert into the branches without an original-body typing
    // obligation would instantiate A as Bool and Nat independently and accept.
    let bad = b"def convert {A : Type} (unused : A) : Nat := 0\ndef loop (n : Nat) : Nat := convert (match n with | .zero => true | .succ k => loop k)";
    let error = base
        .check_source_files(
            &[bad],
            &KVMap::new(),
            SourceCheckLimits::new(limits().admission()),
        )
        .expect_err("the original match cannot have both Bool and Nat type");
    assert!(
        matches!(
            inference(&error),
            SourceInferenceError::TypeMismatch { .. } | SourceInferenceError::ConversionRefused(_)
        ),
        "{error:?}"
    );
    assert_eq!(error.disposition(), ("elaboration", false, 1));
    assert_eq!(base.logical_root(&KVMap::new()), root);
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["convert"]))
    );
}

#[test]
fn surrounding_coercion_and_instance_choices_are_shared_by_every_branch() {
    // Lean v4.32.0 selects ConvertToNat Bool once. Re-elaborating convert in
    // each distributed branch would select ConvertToNat Nat in the successor
    // case and silently change loop 3 from 9 to 7.
    let base = Engine::with_coercion_seed(limits().admission())
        .unwrap()
        .into_complete()
        .unwrap();
    execute_on(
        &base,
        "class ConvertToNat (A : Type) where\n  convert : A -> Nat\ninstance convertNat : ConvertToNat Nat := ⟨fun value => 7⟩\ninstance convertBool : ConvertToNat Bool := ⟨fun value => 9⟩\ninstance natToBool : Coe Nat Bool := ⟨fun value => true⟩\ndef convert {A : Type} [ConvertToNat A] (value : A) : Nat := ConvertToNat.convert value\ndef loop (n : Nat) : Nat := convert (match n with | .zero => true | .succ k => loop k)\ntheorem selectedOnce : loop 3 = 9 := rfl\n#eval loop 3",
        "9",
    );
}

#[test]
fn contextual_recursion_cannot_hide_non_decreasing_or_escaping_calls() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    for (body, diagnostic) in [
        (
            "(match n with | .zero => 0 | .succ k => loop n) + 1",
            "recursive call is not on an immediate recursive constructor field",
        ),
        (
            "(match n with | .zero => 0 | .succ k => loop (Nat.succ k)) + 1",
            "recursive call is not on an immediate recursive constructor field",
        ),
        (
            "(match n with | .zero => 0 | .succ k => let escaped := loop; escaped k) + 1",
            "recursive function escapes without its decreasing argument",
        ),
    ] {
        let source = format!("def beforeLoop : Nat := 7\ndef loop (n : Nat) : Nat := {body}");
        let error = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits().admission()),
            )
            .expect_err("invalid recursion must not publish any declaration");
        let SourceInferenceError::Recursion(reason) = inference(&error) else {
            panic!("expected a termination refusal: {error:?}");
        };
        assert_eq!(reason.to_string(), diagnostic);
        assert_eq!(error.disposition(), ("elaboration", false, 1));
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(
            !base
                .environment()
                .contains(&Name::from_components(["beforeLoop"]))
        );
    }
}

#[test]
fn contextual_execution_stops_with_a_nonanswer_and_recovers_without_publication() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let source = b"def loop (n : Nat) : Nat := (match n with | .zero => 0 | .succ k => loop k) + 1\n#eval loop 100";
    let mut bounded = limits();
    bounded.vm.max_steps = 50;
    assert!(matches!(
        base.execute_source_definitions(&[source], &KVMap::new(), bounded)
            .unwrap(),
        Outcome::Inconclusive(_)
    ));
    assert_eq!(base.logical_root(&KVMap::new()), root);
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["loop"]))
    );
    execute(std::str::from_utf8(source).unwrap(), "101");
}

/// A recursive definition may omit its result type, as at the pin: it is a metavariable over the
/// parameters that the body solves. The pinned v4.32.0 prints `count : Nat → Nat`,
/// `pick : (α : Type) → α → Nat → α` and `sumTo : Nat → Nat → Nat`, evaluates `count 3` to 3 and
/// `sumTo 4 0` to 6, and refuses `bad` ("Failed to infer type of definition `bad`").
#[test]
fn recursive_definitions_infer_an_omitted_result_type() {
    let source = "def count (n : Nat) := match n with | .zero => 0 | .succ k => count k + 1\n\
                  def pick (α : Type) (x : α) (n : Nat) := match n with | .zero => x | .succ k => pick α x k\n\
                  def sumTo (n acc : Nat) := match n with | .zero => acc | .succ k => sumTo k (acc + k)\n\
                  theorem countThree : count 3 = 3 := rfl\n";
    let checked = engine()
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(EngineAdmissionLimits::new(limits().kernel)),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
        .engine;
    let environment = checked.environment();
    let mut printer = fln::pretty::Printer::new(environment);
    // `sumTo k (acc + k)` is not a pattern: the abstracted result is solved by constant
    // approximation in its last argument, as the pin's `numScopeArgs` permits.
    for (name, type_) in [
        ("count", "Nat → Nat"),
        ("pick", "(α : Type) → α → Nat → α"),
        ("sumTo", "Nat → Nat → Nat"),
    ] {
        let info = environment
            .find(&Name::from_components([name]))
            .unwrap_or_else(|| panic!("{name} not declared"));
        assert_eq!(
            printer.expr(&info.constant_val().type_, 0).unwrap(),
            type_,
            "{name}"
        );
    }
    execute(
        "def count (n : Nat) := match n with | .zero => 0 | .succ k => count k + 1\n#eval count 3",
        "3",
    );
    execute(
        "def sumTo (n acc : Nat) := match n with | .zero => acc | .succ k => sumTo k (acc + k)\n#eval sumTo 4 0",
        "6",
    );
    let error = engine()
        .check_source_files(
            &[b"def bad (n : Nat) := bad n".as_slice()],
            &KVMap::new(),
            SourceCheckLimits::new(EngineAdmissionLimits::new(limits().kernel)),
        )
        .expect_err("the pin cannot infer the type of `bad`");
    // Refused because nothing determines the type, not for want of an annotation.
    assert!(
        !format!("{error:?}").contains("ResultTypeRequired"),
        "{error:?}"
    );
}

/// `where` and `let rec` locals may omit their result types too. The pinned v4.32.0 prints
/// `sumList.go : Nat → Nat → Nat`, `viaLetRec.loop : Nat → Nat` and `bar.foo : Nat`, and
/// evaluates `sumList 4`, `viaLetRec 3` and `bar` to 10, 6 and 11.
#[test]
fn recursive_locals_infer_an_omitted_result_type() {
    let declarations = "def sumList (n : Nat) : Nat := go n 0\n\
                        where go (i acc : Nat) := match i with | .zero => acc | .succ k => go k (acc + i)\n\
                        def viaLetRec (n : Nat) : Nat :=\n  let rec loop (i : Nat) := match i with | .zero => 0 | .succ k => loop k + 2\n  loop n\n\
                        def bar : Nat :=\n  let rec foo := 10\n  foo + 1\n";
    let checked = engine()
        .check_source_files(
            &[declarations.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(EngineAdmissionLimits::new(limits().kernel)),
        )
        .unwrap_or_else(|error| panic!("{declarations}\n{error:?}"))
        .into_complete()
        .unwrap()
        .engine;
    let environment = checked.environment();
    let mut printer = fln::pretty::Printer::new(environment);
    for (name, type_) in [
        ("sumList.go", "Nat → Nat → Nat"),
        ("viaLetRec.loop", "Nat → Nat"),
        ("bar.foo", "Nat"),
    ] {
        let info = environment
            .find(&Name::from_components(name.split('.')))
            .unwrap_or_else(|| panic!("{name} not declared"));
        assert_eq!(
            printer.expr(&info.constant_val().type_, 0).unwrap(),
            type_,
            "{name}"
        );
    }
    for (call, value) in [("sumList 4", "10"), ("viaLetRec 3", "6"), ("bar", "11")] {
        execute(&format!("{declarations}#eval {call}"), value);
    }
}
