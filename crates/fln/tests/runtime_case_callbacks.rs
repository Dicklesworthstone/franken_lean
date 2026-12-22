//! Case-only elimination of recursive data preserves staged callback execution.
#![forbid(unsafe_code)]
use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, FlbcExecutionLimits, KVMap,
    Outcome, VmExit, execute_flbc_artifact,
};

const DEFINITIONS: &str = r#"
inductive Chain where
  | nil : Chain
  | cons : Nat -> Chain -> Chain
def spend (n : Nat) : Nat := match n with | .zero => 0 | .succ k => spend k + 1
def choose (xs : Chain) : (Bool -> Nat -> Nat) -> Nat -> Nat :=
  match xs with
  | .nil => fun fallback n => fallback false n
  | .cons head tail => fun fallback n => n + 1
"#;

fn limits() -> EngineExecutionLimits {
    EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn engine() -> Engine {
    Engine::with_source_seed(EngineAdmissionLimits::new(limits().kernel))
        .unwrap()
        .into_complete()
        .unwrap()
}
fn returned(exit: &VmExit, expected: u64) -> u64 {
    let VmExit::Returned(value) = exit else {
        panic!("expected return, got {exit:?}");
    };
    assert_eq!(
        fln::nat_decimal(&value.value).as_deref(),
        Some(expected.to_string().as_str())
    );
    value.usage.steps
}
fn execute(source: &str, expected: u64) -> u64 {
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let run = base
        .execute_source_definitions(&[source.as_bytes()], &options, limits())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
        .into_complete()
        .unwrap();
    let execution = run.executions.last().unwrap();
    let steps = returned(&execution.exit, expected);
    let replay = execute_flbc_artifact(
        &execution.flbc_artifact,
        &options,
        FlbcExecutionLimits::default(),
    )
    .unwrap()
    .into_complete()
    .unwrap();
    assert_eq!(returned(&replay, expected), steps);
    assert_eq!(base.logical_root(&options), root);
    reference(source, expected);
    steps
}
fn program(input: &str, cost: u64) -> String {
    format!(
        "{DEFINITIONS}\n#eval choose ({input}) (fun (_ : Bool) => let paid : Nat := spend {cost}; fun (n : Nat) => n + paid) 41"
    )
}

#[test]
fn a_recursive_datatype_case_keeps_a_known_staged_callback() {
    for input in ["Chain.nil", "Chain.cons 7 Chain.nil"] {
        execute(&program(input, 1), 42);
    }
}
#[test]
fn bound_arguments_reach_the_selected_case_before_callback_join() {
    for input in ["Chain.nil", "Chain.cons 7 Chain.nil"] {
        execute(
            &format!(
                "{DEFINITIONS}\n#eval let n : Nat := 41; choose ({input}) (fun (_ : Bool) => let paid : Nat := spend 1; fun (n : Nat) => n + paid) n"
            ),
            42,
        );
    }
}
#[test]
fn the_selected_callback_stage_runs_and_an_unselected_stage_stays_lazy() {
    let idle = execute(&program("Chain.nil", 0), 41);
    let busy = execute(&program("Chain.nil", 30), 71);
    assert!(
        busy > idle + 30,
        "strict stage disappeared: {idle} / {busy}"
    );
    let unused_idle = execute(&program("Chain.cons 7 Chain.nil", 0), 42);
    let unused_busy = execute(&program("Chain.cons 7 Chain.nil", 30), 42);
    assert_eq!(
        unused_idle, unused_busy,
        "unselected callback body executed"
    );
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let mut bounded = limits();
    bounded.vm.max_steps = idle;
    assert!(matches!(
        base.execute_source_definitions(
            &[program("Chain.nil", 30).as_bytes()],
            &KVMap::new(),
            bounded
        )
        .unwrap(),
        Outcome::Inconclusive(_)
    ));
    assert_eq!(base.logical_root(&KVMap::new()), root);
}
#[test]
fn a_case_callback_retains_outer_captures_and_heap_values() {
    execute(
        &format!(
            r#"{DEFINITIONS}
def run (suffix : String) (delta : Nat) : Nat :=
  choose Chain.nil (fun (_ : Bool) => let saved : String := suffix ++ suffix; fun (n : Nat) => n + String.length saved + delta) 30
#eval run "abc" 6
"#
        ),
        42,
    );
}
#[test]
fn real_induction_hypotheses_and_partial_data_results_keep_the_existing_path() {
    execute(
        &format!(
            r#"{DEFINITIONS}
def sum (xs : Chain) : Nat := match xs with
  | .nil => 0
  | .cons x tail => x + sum tail
#eval sum (Chain.cons 20 (Chain.cons 22 Chain.nil))
"#
        ),
        42,
    );
    execute(
        &format!(
            r#"{DEFINITIONS}
#eval let selected := choose (Chain.cons 7 Chain.nil); selected (fun (_ : Bool) (n : Nat) => n + 1) 41
"#
        ),
        42,
    );
}
#[test]
fn malformed_callbacks_and_compilation_stops_leave_a_fresh_retry_identical() {
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let source = program("Chain.nil", 1);
    let mut tiny = limits();
    tiny.ingress.max_nodes = 1;
    assert!(
        base.execute_source_definitions(&[source.as_bytes()], &options, tiny)
            .is_err()
    );
    assert_eq!(base.logical_root(&options), root);
    let bad = format!("{DEFINITIONS}\n#eval choose Chain.nil (fun (s : String) (n : Nat) => n) 41");
    assert!(
        base.execute_source_definitions(&[bad.as_bytes()], &options, limits())
            .is_err()
    );
    assert_eq!(base.logical_root(&options), root);
    let first = base
        .execute_source_definitions(&[source.as_bytes()], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let second = base
        .execute_source_definitions(&[source.as_bytes()], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(
        first.executions.last().unwrap().flbc_artifact,
        second.executions.last().unwrap().flbc_artifact
    );
    returned(&first.executions.last().unwrap().exit, 42);
}

fn reference(source: &str, expected: u64) {
    use std::{
        path::PathBuf,
        process::Command,
        sync::{
            OnceLock,
            atomic::{AtomicUsize, Ordering},
        },
    };
    static PIN: OnceLock<Option<PathBuf>> = OnceLock::new();
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let pin = PIN.get_or_init(|| {
        let row = include_str!("../../../SUITE.lock")
            .lines()
            .find(|line| line.starts_with("reference leanprover/lean4 "))
            .unwrap();
        let field = |key: &str| {
            row.split_whitespace()
                .find_map(|word| word.strip_prefix(key))
                .unwrap()
        };
        let library = std::env::var_os("FLN_REFERENCE_LIB")
            .map(PathBuf::from)
            .or_else(|| {
                std::env::var_os("HOME").map(|home| {
                    PathBuf::from(home)
                        .join(".elan/toolchains")
                        .join(format!("leanprover--lean4---{}", field("tag=")))
                        .join("lib/lean")
                })
            });
        let executable = library
            .and_then(|lib| Some(lib.parent()?.parent()?.join("bin/lean")))
            .filter(|path| path.is_file());
        let Some(executable) = executable else {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "pinned Lean required"
            );
            eprintln!("SKIP: case-callback differential requires the pinned compiler");
            return None;
        };
        let result = Command::new(&executable).arg("--version").output().unwrap();
        let version = String::from_utf8(result.stdout).unwrap();
        assert!(
            result.status.success()
                && version.contains(field("tag=").trim_start_matches('v'))
                && version.contains(field("commit=")),
            "{version}"
        );
        Some(executable)
    });
    let Some(pin) = pin else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("fln-case-callbacks-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{}.lean", NEXT.fetch_add(1, Ordering::Relaxed)));
    std::fs::write(
        &path,
        format!("set_option linter.unusedVariables false\n{source}\n"),
    )
    .unwrap();
    let result = Command::new(pin).arg(path).output().unwrap();
    assert!(
        result.status.success(),
        "{source}\n{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(
        String::from_utf8(result.stdout).unwrap().trim(),
        expected.to_string()
    );
}

#[test]
fn computed_arguments_after_a_staged_callback_keep_the_case_interface() {
    for input in ["Chain.nil", "Chain.cons 7 Chain.nil"] {
        execute(
            &format!(
                "{DEFINITIONS}\n#eval choose ({input}) (fun (_ : Bool) => let paid : Nat := spend 1; fun (n : Nat) => n + paid) (spend 41)"
            ),
            42,
        );
    }
}

#[test]
fn an_additional_flat_callback_keeps_its_type_at_a_case_join() {
    execute(
        &format!(
            r#"{DEFINITIONS}
def both (xs : Chain) : (Bool -> Nat -> Nat) -> ((Nat -> Nat) -> Nat) -> Nat :=
  match xs with
  | .nil => fun staged use => use (fun n => staged false n)
  | .cons head tail => fun staged use => use (fun n => n + 1)
#eval both Chain.nil (fun (_ : Bool) => let paid : Nat := spend 1; fun n => n + paid) (fun f => f 41)
"#
        ),
        42,
    );
}

#[test]
fn computed_operands_on_both_sides_of_a_callback_are_not_reordered_or_duplicated() {
    for input in ["Chain.nil", "Chain.cons 9 Chain.nil"] {
        execute(
            &format!(
                r#"{DEFINITIONS}
def mixed (xs : Chain) : Nat -> (Bool -> Nat -> Nat) -> Nat -> Nat :=
  match xs with
  | .nil => fun before callback after => callback false (before + after)
  | .cons head tail => fun before callback after => before + after + 1
#eval mixed ({input}) (spend 20) (fun (_ : Bool) => let paid : Nat := spend 1; fun n => n + paid) (spend 21)
"#
            ),
            42,
        );
    }
}

#[test]
fn literal_producer_stages_keep_used_operands_and_allow_unused_beta_erasure() {
    let source = |cost, used| {
        let body = if used { "n + prior" } else { "42" };
        format!(
            r#"{DEFINITIONS}
#eval (match Chain.cons 7 Chain.nil with
  | .nil => fun (callback : Bool -> Nat -> Nat) => let prior : Nat := spend 2; fun (n : Nat) => callback false (n + prior)
  | .cons head tail => fun (callback : Bool -> Nat -> Nat) => let prior : Nat := spend 2; fun (n : Nat) => {body})
  (fun (_ : Bool) => let unused : Nat := spend 30; fun n => n + unused) (spend {cost})
"#
        )
    };
    // A literal lambda's genuinely unused operand is erased by the pin,
    // including diagnostic computations. A strict producer prefix does not
    // make that operand used. Keep this distinct from the used-operand check.
    let erased_small = execute(&source(0, false), 42);
    let erased_large = execute(&source(30, false), 42);
    assert_eq!(erased_large, erased_small, "literal beta erasure");

    let small = execute(&source(0, true), 2);
    let large = execute(&source(30, true), 32);
    assert!(
        large > small + 30,
        "used computed argument was erased: {small} / {large}"
    );
    execute(
        &format!(
            r#"{DEFINITIONS}
#eval (match Chain.nil with
  | .nil => fun (callback : Bool -> Nat -> Nat) => let prior : Nat := spend 2; fun (n : Nat) => callback false (n + prior)
  | .cons head tail => fun (callback : Bool -> Nat -> Nat) (n : Nat) => n)
  (fun (_ : Bool) => let paid : Nat := spend 1; fun n => n + paid) (spend 39)
"#
        ),
        42,
    );
}

#[test]
fn computed_heap_operands_keep_outer_captures_through_the_selected_branch() {
    execute(
        &format!(
            r#"{DEFINITIONS}
def strings (xs : Chain) : (Bool -> String -> Nat) -> String -> Nat :=
  match xs with
  | .nil => fun callback s => callback false s
  | .cons head tail => fun callback s => String.length s

def run (suffix : String) : Nat :=
  strings Chain.nil (fun (_ : Bool) => let kept : String := suffix ++ suffix; fun s => String.length (kept ++ s)) (suffix ++ suffix)
#eval run "abcdef"
"#
        ),
        24,
    );
}

#[test]
fn partially_applied_cases_preserve_the_callback_until_its_real_return_stage() {
    for input in ["Chain.nil", "Chain.cons 7 Chain.nil"] {
        execute(
            &format!(
                "{DEFINITIONS}\n#eval let next := choose ({input}) (fun (_ : Bool) => let paid : Nat := spend 1; fun (n : Nat) => n + paid); next 41"
            ),
            42,
        );
    }
}

#[test]
fn partially_applied_case_callbacks_retain_owned_captures() {
    execute(
        &format!(
            r#"{DEFINITIONS}
def strings (xs : Chain) : (Bool -> String -> Nat) -> String -> Nat :=
  match xs with
  | .nil => fun callback s => callback false s
  | .cons head tail => fun callback s => String.length s
def run (suffix : String) : Nat :=
  let selected := strings Chain.nil (fun (_ : Bool) => let saved := suffix ++ suffix; fun s => String.length (saved ++ s))
  selected (suffix ++ suffix)
#eval run "abcdef"
"#
        ),
        24,
    );
}

#[test]
fn partial_case_results_discard_dead_work_and_preserve_live_callback_prefixes() {
    let source = |input: &str, cost: u64, body: &str| {
        format!(
            r#"{DEFINITIONS}
#eval let next : Nat -> Nat := (match ({input}) with | .nil => fun (callback : Bool -> Nat -> Nat) => callback false | .cons head tail => fun (callback : Bool -> Nat -> Nat) (n : Nat) => n) (fun (_ : Bool) => let paid := spend {cost}; fun (n : Nat) => n + paid); {body}
"#
        )
    };
    // The pin's generated _eval for the unused binding contains just
    // the result 42. Neither the case nor its callback reaches the VM.
    let literal = execute(&format!("{DEFINITIONS}\n#eval 42"), 42);
    for input in ["Chain.nil", "Chain.cons 7 Chain.nil"] {
        for cost in [0, 30] {
            assert_eq!(execute(&source(input, cost, "42"), 42), literal);
        }
    }

    let idle = execute(&source("Chain.nil", 0, "next 42"), 42);
    let live = source("Chain.nil", 30, "next 42");
    let busy = execute(&live, 72);
    assert!(
        busy > idle + 30,
        "partial callback prefix was discarded: {idle} / {busy}"
    );
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let mut bounded = limits();
    bounded.vm.max_steps = idle;
    assert!(matches!(
        base.execute_source_definitions(&[live.as_bytes()], &options, bounded)
            .unwrap(),
        Outcome::Inconclusive(_)
    ));
    assert_eq!(base.logical_root(&options), root);
    let idle = execute(&source("Chain.cons 7 Chain.nil", 0, "next 42"), 42);
    let busy = execute(&source("Chain.cons 7 Chain.nil", 30, "next 42"), 42);
    assert_eq!(idle, busy, "unselected callback prefix executed");
}

#[test]
fn profiling_respects_the_callers_ingress_budget() {
    // Isolate the environment switch from the rest of the test process.
    const CHILD: &str = "FLN_CALLBACK_PROFILE_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let base = engine();
        let options = KVMap::new();
        let root = base.logical_root(&options);
        let source = program("Chain.nil", 1);
        let mut tiny = limits();
        tiny.ingress.max_nodes = 1;
        assert!(
            base.execute_source_definitions(&[source.as_bytes()], &options, tiny)
                .is_err()
        );
        assert_eq!(base.logical_root(&options), root);
        let run = base
            .execute_source_definitions(&[source.as_bytes()], &options, limits())
            .unwrap()
            .into_complete()
            .unwrap();
        returned(&run.executions.last().unwrap().exit, 42);
        println!("callback budget checked");
        return;
    }
    for value in ["1", "10000000"] {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "profiling_respects_the_callers_ingress_budget",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .env("FLN_DIAG_PROF", value)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(String::from_utf8_lossy(&output.stdout).contains("callback budget checked"));
    }
}

#[test]
fn partially_applied_cases_replay_repeated_calls_and_keep_original_captures() {
    execute(
        &format!(
            r#"{DEFINITIONS}
def run (delta : Nat) : Nat :=
  let selected := choose Chain.nil (fun (_ : Bool) => let paid := spend delta; fun n => n + paid)
  selected 19 + selected 21
#eval run 1
"#
        ),
        42,
    );
}

#[test]
fn consuming_an_argument_makes_a_mixed_stage_case_join_uniform() {
    for (choice, expected) in [("Choice.empty", 42), ("Choice.offset 5", 47)] {
        execute(
            &format!(
                r#"
inductive Choice where
  | empty
  | offset (value : Nat)
def expensive (n : Nat) : Nat := match n with | .zero => 0 | .succ k => expensive k
def partiallySelected (choice : Choice) (stage : Nat) : Nat -> Nat :=
  ((match choice with
    | .empty => fun (x y : Nat) => x * 10 + y
    | .offset value => fun (x : Nat) => by
      let spent := expensive stage
      exact fun (y : Nat) => x * 10 + y + value + spent) : Nat -> Nat -> Nat) 4
#eval partiallySelected ({choice}) 0 2
"#
            ),
            expected,
        );
    }
}

#[test]
fn partial_case_resource_stops_leave_deterministic_replayable_results() {
    let source = format!(
        "{DEFINITIONS}\n#eval let next := choose Chain.nil (fun (_ : Bool) => let paid := spend 1; fun (n : Nat) => n + paid); next 41"
    );
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let mut low = limits();
    low.ingress.max_nodes = 1;
    let mut error = base
        .execute_source_definitions(&[source.as_bytes()], &options, low)
        .unwrap_err();
    while let fln::EngineExecutionError::BatchCommand { error: inner, .. } = error {
        error = *inner;
    }
    assert!(matches!(
        error,
        fln::EngineExecutionError::Ingress(fln_comp::ingress::IngressError::ResourceLimit { .. })
    ));
    assert_eq!(base.logical_root(&options), root);
    let mut low = limits();
    low.vm.max_steps = 1;
    assert!(matches!(
        base.execute_source_definitions(&[source.as_bytes()], &options, low)
            .unwrap(),
        Outcome::Inconclusive(_)
    ));
    let first = base
        .execute_source_definitions(&[source.as_bytes()], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let second = base
        .execute_source_definitions(&[source.as_bytes()], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let first = first.executions.last().unwrap();
    let second = second.executions.last().unwrap();
    assert_eq!(first.flbc_artifact, second.flbc_artifact);
    returned(&first.exit, 42);
    assert_eq!(base.logical_root(&options), root);
}
