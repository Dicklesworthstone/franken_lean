//! Pending candidate dictionaries preserve the original dependent application.
#![forbid(unsafe_code)]

use fln::{
    Budget, DefinitionFrontendError, Engine, EngineAdmissionLimits, EngineExecutionError,
    EngineExecutionLimits, KVMap, Name, SourceCheckLimits,
};
use fln_elab::{NatDefinitionElabError, source::SourceInferenceError};

fn limits() -> SourceCheckLimits {
    SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )))
}

fn checked(base: &Engine, source: &str) -> Engine {
    base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .expect(source)
        .into_complete()
        .expect("source admission must complete")
        .engine
}

fn base() -> Engine {
    with_receiver(None)
}

fn with_receiver(explicit_status: Option<&str>) -> Engine {
    let seed = Engine::with_source_seed(limits().admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let source = "class PendingCarrier (f : Nat -> Nat) where
           value : Nat
         instance chosen (f : Nat -> Nat) : PendingCarrier f := { value := f 1 }
         class PendingMark (f : Nat -> Nat) (n : Nat) where
           value : Nat
         instance marked (f : Nat -> Nat) [c : PendingCarrier f] :
           PendingMark f (@PendingCarrier.value f c) := { value := 42 }";
    if let Some(status) = explicit_status {
        // Set reducibility in the defining file, before separate registration.
        let source = source.replacen("instance chosen", "def chosen", 1);
        checked(&seed, &format!("{source}\nattribute [{status}] chosen"))
    } else {
        checked(&seed, source)
    }
}

// At v4.36.0 trace.Meta.synthInstance reports #[] for the global query:
// the projection key on marked does not match the free-variable head f.
// A local candidate enters tryResolve without global discrimination. Its
// receiver still has to be synthesized before the result types agree.
const GLOBAL: &str = "def inferred (f : Nat -> Nat) : PendingMark f (f 1) := inferInstance";
const LOCAL: &str = "def fromLocal (f : Nat -> Nat)
  [candidate : [c : PendingCarrier f] -> PendingMark f (@PendingCarrier.value f c)] :
  PendingMark f (f 1) := inferInstance";
const INFERRED: &str =
    "def inferred (f : Nat -> Nat) : PendingMark f (f 1) := @fromLocal f (@marked f)";

fn synthesis_refused(base: &Engine, source: &str, at: usize) {
    let root = base.logical_root(&KVMap::new());
    let error = base
        .check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .expect_err("expected instance synthesis to fail");
    assert_synthesis_error(&error, at);
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

fn assert_synthesis_error(error: &fln::SourceCheckError, at: usize) {
    assert_eq!(error.disposition(), ("elaboration", false, 1), "{error:?}");
    assert!(
        matches!(
            error,
            fln::SourceCheckError::Command { command, error, .. }
                if *command == at && matches!(error.as_ref(),
                    EngineExecutionError::Frontend(DefinitionFrontendError::Elaborate(
                        NatDefinitionElabError::Inference(SourceInferenceError::InstanceSynthesisRequired(_))
                    )))
        ),
        "{error:?}"
    );
}

#[test]
fn a_candidate_projection_synthesizes_its_receiver_before_application_congruence() {
    let base = base();
    // Kernel-check the explicit dictionary independently of search, then require
    // synthesis to find that same term while matching the dependent result.
    let base = checked(
        &base,
        "def explicit (f : Nat -> Nat) : PendingMark f (f 1) := @marked f (chosen f)",
    );
    synthesis_refused(&base, GLOBAL, 0);
    let result = checked(
        &base,
        &format!(
            "{LOCAL}
             {INFERRED}
             theorem same (f : Nat -> Nat) : inferred f = explicit f := by rfl"
        ),
    );
    let source = "def result : Nat :=
      @PendingMark.value (fun n : Nat => n + 1) 2 (inferred (fun n : Nat => n + 1))\n#eval result";
    let executed = result
        .execute_source_commands_with_checks(
            source.as_bytes(),
            &KVMap::new(),
            EngineExecutionLimits::new(limits().admission.kernel),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .expect("the selected checked dictionary executes");
    assert_eq!(executed.batch.source_evaluation_indices.len(), 1);
    let index = executed.batch.source_evaluation_indices[0];
    let fln::VmExit::Returned(returned) = &executed.batch.executions[index].exit else {
        panic!("the dictionary field must return a Nat");
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&returned.value).as_deref(),
        Some("42")
    );
}

#[test]
fn registering_an_implicit_reducible_receiver_does_not_open_it_for_search() {
    // Lean 4.36 finds chosen in either case. Only [instance_reducible] lets
    // search unfold the receiver to compare its projected value with f 1.
    for status in ["implicit_reducible", "instance_reducible"] {
        let base = with_receiver(Some(status));
        let registered = checked(
            &base,
            "attribute [instance] chosen
             def found (f : Nat -> Nat) : PendingCarrier f := inferInstance
             theorem found_chosen (f : Nat -> Nat) : found f = chosen f := by rfl
             def explicit (f : Nat -> Nat) : PendingMark f (f 1) := @marked f (chosen f)",
        );
        if status == "implicit_reducible" {
            synthesis_refused(&registered, LOCAL, 0);
        } else {
            checked(&registered, LOCAL);
        }
    }
}

#[test]
fn failed_projection_search_keeps_the_environment_atomic_and_preserves_resource_stops() {
    let base = with_receiver(Some("instance_reducible"));
    let provisional =
        "def provisional (f : Nat -> Nat) : PendingMark f (f 1) := @marked f (chosen f)";
    let rejected = "def rejected (f : Nat -> Nat) : PendingMark f (f 1) := inferInstance";
    synthesis_refused(&base, &format!("{provisional}\n{rejected}"), 1);
    synthesis_refused(&base, &format!("{provisional}\n{LOCAL}"), 1);
    for name in ["provisional", "rejected", "fromLocal"] {
        assert!(!base.environment().contains(&Name::from_components([name])));
    }
    // Registration restores the local search. The global key still mismatches.
    let base = checked(&base, "attribute [instance] chosen");
    synthesis_refused(&base, GLOBAL, 0);
    let selected = checked(&base, LOCAL);
    checked(&selected, INFERRED);
    let root = base.logical_root(&KVMap::new());
    let mut stopped = 0;
    for steps in [100, 1_000] {
        let mut low = limits();
        low.admission.kernel = low.admission.kernel.narrowed(steps, 256);
        // With enough fuel the global lookup finishes with a definitive
        // synthesis failure. The local lookup can actually solve the goal.
        let global = base.check_source_files(&[GLOBAL.as_bytes()], &KVMap::new(), low);
        if steps == 1_000 {
            assert_synthesis_error(&global.expect_err("the global key cannot match"), 0);
        } else {
            assert!(match global {
                Ok(fln::Outcome::Inconclusive(_)) => true,
                Err(error) => {
                    matches!(error.disposition(), ("resource" | "inconclusive", false, 3))
                }
                _ => false,
            });
        }
        match base.check_source_files(&[LOCAL.as_bytes()], &KVMap::new(), low) {
            Ok(fln::Outcome::Inconclusive(_)) => stopped += 1,
            Err(error) => {
                assert!(
                    matches!(error.disposition(), ("resource" | "inconclusive", false, 3)),
                    "steps={steps}: {error:?}"
                );
                stopped += 1;
            }
            Ok(fln::Outcome::Complete(_)) => {}
            other => panic!("search must preserve the resource outcome: {other:?}"),
        }
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }
    assert!(stopped > 0);
}

#[test]
fn a_function_valued_candidate_dictionary_is_synthesized_before_its_projected_field() {
    let seed = Engine::with_source_seed(limits().admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let base = checked(
        &seed,
        "class IndexedCarrier (f : Nat -> Nat) (n : Nat) where
           value : Nat
         instance indexedChosen (f : Nat -> Nat) (n : Nat) : IndexedCarrier f n :=
           { value := f 1 }
         class IndexedMark (f : Nat -> Nat) (n : Nat) where
           value : Nat
         instance indexedMarked (f : Nat -> Nat) [c : (n : Nat) -> IndexedCarrier f n] :
           IndexedMark f (@IndexedCarrier.value f 0 (c 0)) := { value := 42 }",
    );
    let base = checked(
        &base,
        "def explicit (f : Nat -> Nat) : IndexedMark f (f 1) :=
           @indexedMarked f (indexedChosen f)",
    );
    synthesis_refused(
        &base,
        "def inferred (f : Nat -> Nat) : IndexedMark f (f 1) := inferInstance",
        0,
    );
    checked(
        &base,
        "def fromLocal (f : Nat -> Nat)
           [candidate : [c : (n : Nat) -> IndexedCarrier f n] -> IndexedMark f (@IndexedCarrier.value f 0 (c 0))] :
           IndexedMark f (f 1) := inferInstance
         def inferred (f : Nat -> Nat) : IndexedMark f (f 1) := @fromLocal f (@indexedMarked f)
         theorem same (f : Nat -> Nat) : inferred f = explicit f := by rfl
         theorem computes :
           @IndexedMark.value (fun n : Nat => n + 1) 2 (inferred (fun n : Nat => n + 1)) = 42 := by rfl",
    );
}
