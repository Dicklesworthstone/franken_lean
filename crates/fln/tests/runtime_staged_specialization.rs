//! Concrete type arguments after strict callback-producing stages must reach
//! source admission, FIR/FLBC validation, and the ordinary Golem interpreter.
#![forbid(unsafe_code)]

use fln::{Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Outcome, VmExit};

fn limits() -> EngineExecutionLimits {
    EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}

fn engine() -> Engine {
    Engine::with_source_seed(EngineAdmissionLimits::new(limits().kernel))
        .unwrap()
        .into_complete()
        .unwrap()
}

fn run(source: &str, expected: &str) -> u64 {
    let report = engine()
        .execute_source_definitions(&[source.as_bytes()], &KVMap::new(), limits())
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap();
    let VmExit::Returned(value) = &report.executions.last().unwrap().exit else {
        panic!("execution did not return: {source}");
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
        Some(expected),
        "{source}"
    );
    value.usage.steps
}

const EXPENSIVE: &str =
    "def expensive (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => ih) n\n";
const STAGED: &str = "def staged (cost : Nat) : {A : Type} -> A -> A := by let paid := expensive cost; intro A x; exact x\n";
const SPEND: &str =
    "def spend (n : Nat) : Nat := match n with | .zero => 0 | .succ k => spend k + 1\n";
const PICK: &str = "def pick (cost : Nat) : {A : Type} -> A -> A -> A := by let paid := spend cost; intro A x y; exact if paid == 0 then x else y\n";
const VIA: &str = "def via (cost : Nat) : (A : Type) -> A -> A -> A := let saved : (A : Type) -> A -> A -> A := (by let paid := spend cost; intro A x y; exact if paid == 0 then x else y); saved\n";

fn assert_shared_capture(declaration: &str, specialize: &str) {
    // Calibrate with two nonzero inputs so the branch and its result are
    // identical. Zero separately proves that paid controls the selection.
    let direct = |n| run(&format!("{SPEND}#eval spend {n}"), &format!("{n}"));
    let work = direct(101) - direct(1);
    assert!(work > 100);
    for body in ["saved 41 42", "saved 20 21 + saved 21 21"] {
        let source = format!(
            "{SPEND}{declaration}def use (cost : Nat) : Nat := let saved : Nat -> Nat -> Nat := {specialize}; {body}\n"
        );
        let measure = |n, expected| run(&format!("{source}#eval use {n}"), expected);
        measure(0, "41");
        assert_eq!(
            measure(101, "42") - measure(1, "42"),
            work,
            "a live initializer must run exactly once: {source}"
        );
    }
}

#[test]
fn concrete_types_after_strict_initializers_execute_and_capture_outer_values() {
    run(
        "def make (offset : Nat) : (A : Type) -> A -> Nat := by let ready := offset + 1; intro A x; exact ready\n#eval make 41 Nat 0",
        "42",
    );
    run(
        "def make (offset : Nat) : (A : Type) -> A -> Nat := by let ready := offset + 1; intro A x; exact ready\n#eval let saved : Nat -> Nat := make 41 Nat; saved 0",
        "42",
    );
}

#[test]
fn static_types_across_multiple_strict_stages_rebase_captured_values() {
    run(
        "def first (offset : Nat) : (A : Type) -> A -> (B : Type) -> B -> A := by let ready := offset + 1; intro A x; let second := ready + 1; intro B y; exact x\n#eval first 0 Nat 42 String \"unused\"",
        "42",
    );
    run(
        "def first (offset : Nat) : (A : Type) -> A -> (B : Type) -> B -> A := by let ready := offset + 1; intro A x; let second := ready + 1; intro B y; exact x\n#eval String.length (first 0 String \"answer\" Nat 42)",
        "6",
    );
}

#[test]
fn owned_initializers_are_captured_without_crossing_the_type_telescope() {
    run(
        "def make (pfx : String) : (A : Type) -> A -> Nat -> Nat := by let text := pfx ++ \"abc\"; intro A x n; exact n + String.length text\n#eval let saved : Nat -> Nat := make \"x\" String \"ignored\"; saved 17 + saved 17",
        "42",
    );
}

#[test]
fn unused_specializations_skip_even_an_otherwise_live_initializer() {
    let source = format!(
        "{EXPENSIVE}{STAGED}def use (cost : Nat) : Nat := let saved : Nat -> Nat := @staged cost Nat; 42\n"
    );
    let cheap = run(&format!("{source}#eval use 0"), "42");
    let costly = run(&format!("{source}#eval use 100"), "42");
    assert_eq!(costly, cheap);
    let unused = format!(
        "{SPEND}{PICK}def use (cost : Nat) : Nat := let saved : Nat -> Nat -> Nat := @pick cost Nat; 42\n"
    );
    assert_eq!(
        run(&format!("{unused}#eval use 0"), "42"),
        run(&format!("{unused}#eval use 100000"), "42")
    );
}

#[test]
fn repeated_calls_share_the_completed_stage_and_uncalled_lambdas_remain_lazy() {
    let definitions = format!(
        "{EXPENSIVE}{STAGED}def use (cost : Nat) : Nat := let saved : Nat -> Nat := @staged cost Nat; saved 42\n"
    );
    let twice = definitions.replace("saved 42", "saved 20 + saved 22");
    let once_delta = run(&format!("{definitions}#eval use 100"), "42")
        - run(&format!("{definitions}#eval use 0"), "42");
    let twice_delta =
        run(&format!("{twice}#eval use 100"), "42") - run(&format!("{twice}#eval use 0"), "42");
    // In staged, paid is unused even when the returned function is called.
    assert_eq!((once_delta, twice_delta), (0, 0));
    assert_shared_capture(PICK, "@pick cost Nat");

    let lazy = format!(
        "{EXPENSIVE}{STAGED}def use (cost : Nat) : Nat := let later : Nat -> Nat := fun n => @staged cost Nat n; 42\n"
    );
    assert_eq!(
        run(&format!("{lazy}#eval use 0"), "42"),
        run(&format!("{lazy}#eval use 100000"), "42"),
        "specialization executed work inside an uncalled lambda"
    );
}

#[test]
fn failed_admission_and_resource_stops_leave_deterministic_clean_retries() {
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let source = format!("{EXPENSIVE}{STAGED}#eval @staged 5 Nat 42");
    let invalid = source.replace("Nat 42", "Nat true");
    assert!(
        base.execute_source_definitions(&[invalid.as_bytes()], &options, limits())
            .is_err()
    );
    let mut bounded = limits();
    bounded.ingress.max_nodes = 1;
    assert!(
        base.execute_source_definitions(&[source.as_bytes()], &options, bounded)
            .is_err()
    );
    let mut bounded = limits();
    bounded.vm.max_steps = 2000;
    bounded.vm.max_stack_depth = 256;
    let erased = source.replace("@staged 5", "@staged 100000");
    let completed = base
        .execute_source_definitions(&[erased.as_bytes()], &options, bounded)
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(
        fln::closed_vm_value(&completed.executions.last().unwrap().exit).unwrap(),
        Some(fln::ClosedVmValue::Scalar(42))
    );
    let source = format!("{SPEND}{PICK}#eval @pick 5 Nat 41 42");
    let costly = source.replace("@pick 5", "@pick 100000");
    assert!(matches!(
        base.execute_source_definitions(&[costly.as_bytes()], &options, bounded)
            .unwrap(),
        Outcome::Inconclusive(_)
    ));
    assert_eq!(base.logical_root(&options), root);
    let execute = || {
        base.execute_source_definitions(&[source.as_bytes()], &options, limits())
            .unwrap()
            .into_complete()
            .unwrap()
    };
    let first = execute();
    let second = execute();
    assert_eq!(
        fln::closed_vm_value(&first.executions.last().unwrap().exit).unwrap(),
        Some(fln::ClosedVmValue::Scalar(42))
    );
    assert_eq!(
        first.executions.last().unwrap().flbc_artifact,
        second.executions.last().unwrap().flbc_artifact
    );
    assert_eq!(base.logical_root(&options), root);
}

const ALIASED: &str = "def aliased (cost : Nat) : (A : Type) -> A -> A := let saved : (A : Type) -> A -> A := (by let paid := expensive cost; intro A x; exact x); saved\n";

#[test]
fn returned_local_polymorphic_callbacks_execute_at_distinct_types() {
    run(&format!("{EXPENSIVE}{ALIASED}#eval aliased 5 Nat 42"), "42");
    run(
        &format!("{EXPENSIVE}{ALIASED}#eval String.length (aliased 5 String \"answer\")"),
        "6",
    );
    run(
        "def make (pfx : String) : (A : Type) -> A -> Nat := let saved : (A : Type) -> A -> Nat := (by let text := pfx ++ \"abc\"; intro A x; exact String.length text); saved\n#eval make \"x\" Nat 42",
        "4",
    );
}

#[test]
fn returning_an_initialized_alias_keeps_strictness_and_shared_callback_work() {
    let definitions = format!(
        "{EXPENSIVE}{ALIASED}def use (cost : Nat) : Nat := let saved : Nat -> Nat := aliased cost Nat; saved 42\n"
    );
    let once_delta = run(&format!("{definitions}#eval use 100"), "42")
        - run(&format!("{definitions}#eval use 0"), "42");
    assert_eq!(once_delta, 0, "the unused alias prefix was evaluated");
    for source in [
        definitions.replace("saved 42", "saved 20 + saved 22"),
        definitions.replace("saved 42", "42"),
    ] {
        let delta = run(&format!("{source}#eval use 100"), "42")
            - run(&format!("{source}#eval use 0"), "42");
        assert_eq!(delta, once_delta, "return aliases changed initialization");
    }
    assert_shared_capture(VIA, "via cost Nat");
    run(
        &format!("{SPEND}{VIA}#eval String.length (via 100 String \"bad\" \"ok\")"),
        "2",
    );
}
