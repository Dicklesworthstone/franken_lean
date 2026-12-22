//! Ground data instantiations run through admission, FIR, FLBC and the real VM.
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
    let batch = engine()
        .execute_source_definitions(&[source.as_bytes()], &KVMap::new(), limits())
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap();
    let VmExit::Returned(value) = &batch.executions.last().unwrap().exit else {
        panic!("expected VM return")
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
        Some(expected),
        "{source}"
    );
    value.usage.steps
}

#[test]
fn builtin_collections_execute_their_real_recursors() {
    for (source, value) in [
        ("#eval List.length [1, 2, 3]", "3"),
        ("#eval List.foldl (fun (a b : Nat) => a - b) 10 [5, 2]", "3"),
        ("#eval List.foldr (fun (a b : Nat) => a - b) 10 [5, 2]", "5"),
        ("#eval Option.getD (Option.some 42) 7", "42"),
        ("#eval Option.getD (Option.none : Option Nat) 42", "42"),
        (
            "#eval Option.getD (List.head? (List.reverse [1, 2, 42])) 0",
            "42",
        ),
    ] {
        run(source, value);
    }
}

#[test]
fn closed_polymorphic_callbacks_execute_at_distinct_types() {
    let definitions = "def polyId (A : Type) (x : A) : A := x\n\
        def polyUse (n : Nat) (f : (A : Type) -> A -> A) (s : String) : Nat :=\n\
          Nat.add (f Nat n) (String.length (f String s))\n";
    for callback in ["(fun A x => x)", "(fun A => polyId A)", "polyId"] {
        run(
            &format!("{definitions}#eval polyUse 36 {callback} \"answer\""),
            "42",
        );
    }
    run(
        "def polyCount (n : Nat) (f : (A : Type) -> A -> Nat) : Nat := f Nat n + f String \"x\"\n#eval polyCount 7 (fun A x => 20) + polyCount 9 (fun A x => 1)",
        "42",
    );
}

#[test]
fn polymorphic_callback_initializers_discard_dead_work() {
    let definitions = "def expensive (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => ih) n\n\
        def polyOnce (f : (A : Type) -> A -> A) : Nat := f Nat 42\n\
        def polyTwice (f : (A : Type) -> A -> A) : Nat := f Nat 36 + String.length (f String \"answer\")\n";
    let mut deltas = Vec::new();
    for body in ["polyOnce saved", "polyTwice saved", "42"] {
        let source = format!(
            "{definitions}def use (cost : Nat) : Nat := let saved : (A : Type) -> A -> A := (by let paid := expensive cost; intro A x; exact x); {body}\n"
        );
        deltas.push(
            run(&format!("{source}#eval use 100"), "42")
                - run(&format!("{source}#eval use 0"), "42"),
        );
    }
    // Pinned v4.32.0 retains this let in the elaborated term but removes its
    // unused initializer during compilation. A noinline initializer containing
    // dbg_trace runs only in the direct-call control, never in these callbacks.
    // The following test consumes its capture to check actual work and sharing.
    assert!(
        deltas.iter().all(|delta| *delta == 0),
        "a dead callback initializer executed: {deltas:?}"
    );
    for (domain, tail, body) in [
        (
            "A -> A",
            "fun x => x",
            "let saved : Nat -> Nat := f Nat; saved 20 + saved 22",
        ),
        (
            "A -> A",
            "fun x => x",
            "let saved : Nat -> Nat := f Nat; 42",
        ),
        ("Nat", "42", "f Nat"),
    ] {
        let source = |cost| {
            format!(
                "{definitions}def stage (f : (A : Type) -> {domain}) : Nat := {body}\n#eval stage (fun A => let paid := expensive {cost}; {tail})"
            )
        };
        let delta = run(&source(100), "42") - run(&source(0), "42");
        assert_eq!(delta, 0, "a dead type-application initializer executed");
    }
}

#[test]
fn polymorphic_callback_initializers_share_live_captured_work() {
    // Every step contributes to the returned sum. Reading this capture tests
    // both missing work and recomputation at separate carrier instantiations.
    let definitions = "def expensive (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => ih + k) n\n\
        def polyOnce (f : (A : Type) -> A -> Nat) : Nat := f Nat 42\n\
        def polyTwice (f : (A : Type) -> A -> Nat) : Nat := f Nat 36 + f String \"answer\"\n";
    let mut shared_delta = None;
    for callback in [
        "(by let paid := expensive cost; intro A x; exact paid)",
        "(let paid := expensive cost; fun A x => paid)",
    ] {
        let mut deltas = Vec::new();
        for (body, expensive_result, cheap_result) in [
            ("polyOnce saved", "4950", "0"),
            ("polyTwice saved", "9900", "0"),
            ("42", "42", "42"),
        ] {
            let source = format!(
                "{definitions}def use (cost : Nat) : Nat := let saved : (A : Type) -> A -> Nat := {callback}; {body}\n"
            );
            deltas.push(
                run(&format!("{source}#eval use 100"), expensive_result)
                    - run(&format!("{source}#eval use 0"), cheap_result),
            );
        }
        assert!(deltas[0] > 100, "live captured work did not execute");
        assert_eq!(
            deltas[1], deltas[0],
            "specializing at two carrier types duplicated the capture: {deltas:?}"
        );
        assert_eq!(deltas[2], 0, "an ignored callback evaluated its capture");
        match shared_delta {
            Some(expected) => assert_eq!(deltas[0], expected),
            None => shared_delta = Some(deltas[0]),
        }
    }
}

#[test]
fn polymorphic_callback_specialization_keeps_lazy_bodies_and_extern_authority() {
    let definitions = "def expensive (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => ih) n\n\
        def ignore (f : (A : Type) -> A -> A) : Nat := 42\n\
        def ignoreNat (f : (A : Type) -> Nat) : Nat := 42\n";
    let source =
        |cost| format!("{definitions}#eval ignore (fun A x => let paid := expensive {cost}; x)");
    assert_eq!(run(&source(0), "42"), run(&source(100000), "42"));
    let source =
        |cost| format!("{definitions}#eval ignoreNat (fun A => let paid := expensive {cost}; 42)");
    assert_eq!(run(&source(0), "42"), run(&source(100000), "42"));
    let source = b"@[extern \"missing_polymorphic_callback\"] def blocked (A : Type) (x : A) : A := x\ndef use (f : (A : Type) -> A -> A) : Nat := f Nat 42\n#eval use blocked";
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let error = base
        .execute_source_definitions(&[source], &KVMap::new(), limits())
        .expect_err("an extern callback must not execute its logical fallback");
    assert!(
        format!("{error:?}").contains("native extern attribute does not match the supported ABI"),
        "{error:?}"
    );
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn named_intrinsics_and_scalar_constructors_are_first_class_callbacks() {
    for (source, value) in [
        ("#eval List.foldl Nat.sub 10 [5, 2]", "3"),
        ("#eval List.foldr Nat.sub 10 [5, 2]", "5"),
        (
            "#eval List.foldl Nat.add 37 (List.map String.length [\"ab\", \"cde\"])",
            "42",
        ),
        (
            "#eval Option.getD (Option.map Nat.succ (Option.some 41)) 0",
            "42",
        ),
        (
            "#eval List.foldl Nat.add 0 (List.map (Nat.sub 10) [3, 5])",
            "12",
        ),
    ] {
        run(source, value);
    }
}

#[test]
fn constructor_callbacks_keep_ground_result_types_and_supplied_fields() {
    run(
        "#eval Option.getD (Option.bind (Option.some 42) Option.some) 0",
        "42",
    );
    run(
        "#eval List.foldl Nat.add 0 (List.map List.length (List.map (List.cons 37) [[1, 2], []]))",
        "4",
    );
    run(
        "inductive Box where | make (n : Nat)\ndef apply (f : Nat -> Box) (n : Nat) : Nat := match f n with | .make a => a\n#eval apply Box.make 42",
        "42",
    );
    run(
        "inductive Pair (A B : Type) where | make (first : A) (second : B)\ndef read (p : Pair String Nat) : Nat := match p with | .make a b => String.length a + b\n#eval List.foldl Nat.add 0 (List.map read (List.map (Pair.make \"abc\") [7, 29]))",
        "42",
    );
}

#[test]
fn partial_callbacks_keep_runtime_captures_strict_and_shared() {
    let prefix = "def work (n : Nat) : Nat := match n with | .zero => 0 | .succ k => work k + 1\ndef ignore (f : Nat -> Nat) : Nat := 42\n";
    let idle = run(&format!("{prefix}#eval ignore (Nat.add 0)"), "42");
    let busy = run(&format!("{prefix}#eval ignore (Nat.add (work 30))"), "42");
    assert!(
        busy > idle + 30,
        "captured argument was not evaluated: {idle} vs {busy}"
    );
    let shared = run(
        &format!("{prefix}#eval let f : Nat -> Nat := Nat.add (work 30); f 1 + f 1"),
        "62",
    );
    let duplicated = run(
        &format!("{prefix}#eval Nat.add (work 30) 1 + Nat.add (work 30) 1"),
        "62",
    );
    assert!(
        shared < duplicated,
        "partial closure duplicated its capture: {shared} vs {duplicated}"
    );
    run(
        "def capture (pfx : String) : Nat := let f : String -> String := String.append pfx; String.length (f \"a\") + String.length (f \"b\")\n#eval capture \"abc\"",
        "8",
    );
}

#[test]
fn stopped_callback_conversion_leaves_no_partial_result_and_can_be_retried() {
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let source = b"#eval List.foldl Nat.add 0 (List.map Nat.succ [19, 21])";
    let mut limited = limits();
    limited.ingress.max_lambda_bindings = 0;
    assert!(
        base.execute_source_definitions(&[source], &options, limited)
            .is_err()
    );
    limited = limits();
    limited.vm.max_steps = 1;
    assert!(matches!(
        base.execute_source_definitions(&[source], &options, limited)
            .unwrap(),
        Outcome::Inconclusive(_)
    ));
    assert_eq!(base.logical_root(&options), root);
    let one = base
        .execute_source_definitions(&[source], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let two = base
        .execute_source_definitions(&[source], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(
        one.executions.last().unwrap().flbc_artifact,
        two.executions.last().unwrap().flbc_artifact
    );
    assert_eq!(base.logical_root(&options), root);
    let VmExit::Returned(value) = &one.executions.last().unwrap().exit else {
        panic!("native return")
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
        Some("42")
    );
}

#[test]
fn nested_data_and_distinct_instantiations_have_distinct_layouts() {
    run("#eval List.length [[1, 2], [3], []]", "3");
    run(
        "#eval List.length [Option.some 1, Option.none, Option.some 42]",
        "3",
    );
    run(
        "#eval List.length [true, false] + List.length [1, 2, 3] + List.length [\"a\", \"b\", \"c\"]",
        "8",
    );
    run(
        "#eval List.foldl (fun (acc : Nat) (xs : List Nat) => acc + List.length xs) 37 [[1, 2], [3, 4, 5]]",
        "42",
    );
}

#[test]
fn polymorphic_callbacks_change_the_output_collection_representation() {
    run(
        "def measure.{u} {A : Type u} (f : A -> Nat) (xs : List A) : Nat := match xs with | .nil => 0 | .cons a tail => f a + measure f tail\n#eval measure (fun (s : String) => String.length s) [\"hello\", \"world\"]",
        "10",
    );
    run(
        "#eval List.foldl (fun (a b : Nat) => a + b) 37 (List.map (fun (s : String) => String.length s) [\"ab\", \"cde\"])",
        "42",
    );
    run(
        "#eval Option.getD (Option.map (fun (s : String) => String.length s) (Option.some \"abcdef\")) 0",
        "6",
    );
}

#[test]
fn user_families_and_record_matches_are_not_name_special_cases() {
    run(
        "inductive Choice (A B : Type) where | left (a : A) | right (b : B)\ndef read (x : Choice Nat String) : Nat := match x with | .left a => a | .right b => String.length b\n#eval read (Choice.left 37) + read (Choice.right \"hello\")",
        "42",
    );
    run(
        "structure Box (A : Type) where\n  value : A\ndef read (b : Box Nat) : Nat := match b with | .mk a => a\n#eval read { value := 42 }",
        "42",
    );
    run(
        "inductive Sequence (A : Type) where | nil | cons (x : A) (xs : Sequence A)\ndef size {A : Type} (xs : Sequence A) : Nat := match xs with | .nil => 0 | .cons x tail => size tail + 1\n#eval size (Sequence.cons \"hello\" (Sequence.cons \"world\" Sequence.nil))",
        "2",
    );
}

#[test]
fn runtime_fields_stay_strict_even_when_the_match_ignores_them() {
    let prefix = "def work (n : Nat) : Nat := match n with | .zero => 0 | .succ k => work k + 1\ndef ignore (x : Option Nat) : Nat := match x with | .none => 42 | .some n => 42\n";
    let idle = run(&format!("{prefix}#eval ignore (Option.some 0)"), "42");
    let busy = run(
        &format!("{prefix}#eval ignore (Option.some (work 30))"),
        "42",
    );
    assert!(
        busy > idle + 30,
        "runtime field was erased: {idle} vs {busy}"
    );
}

// Value parameters. Like the pinned compiler, a constructor object stores only
// its fields, so one layout serves every value of a parameter whose type is
// not a sort. Every program below is accepted by pinned `lean` v4.32.0, whose
// `#eval` prints the asserted value.
#[test]
fn value_parameters_are_not_stored_in_constructor_objects() {
    run(
        "inductive Box (n : Nat) : Type where | make : Box n\ndef k (b : Box 3) : Nat := 42\n#eval k Box.make",
        "42",
    );
    run(
        "inductive Box (n : Nat) : Type where | make : Box n\ndef size (n : Nat) (b : Box n) : Nat := match b with | .make => n + 40\n#eval size 2 Box.make",
        "42",
    );
    run(
        "inductive Cell (n : Nat) : Type where | make (v : Nat) : Cell n\ndef read (n : Nat) (c : Cell n) : Nat := match c with | .make v => v + n\n#eval read 2 (Cell.make 40)",
        "42",
    );
    run(
        "inductive Pair (A : Type) (n : Nat) : Type where | mk (a : A) (b : Nat) : Pair A n\ndef second (A : Type) (n : Nat) (p : Pair A n) : Nat := match p with | .mk _ b => b\n#eval second String 9 (Pair.mk \"x\" 42)",
        "42",
    );
}

#[test]
fn fields_whose_types_mention_a_value_parameter_share_one_layout() {
    let tags = "inductive Tag (n : Nat) : Type where | mk (v : Nat) : Tag n\ndef tagValue (n : Nat) (t : Tag n) : Nat := match t with | .mk w => w\n";
    // A family field at the parameter and a proof about it both erase it.
    run(
        &format!(
            "{tags}inductive Bounded (n : Nat) : Type where | mk (t : Tag n) (v : Nat) (h : v = n) : Bounded n\ndef total (n : Nat) (b : Bounded n) : Nat := match b with | .mk t v _ => tagValue n t + v\n#eval total 2 (Bounded.mk (Tag.mk 40) 2 (by rfl))"
        ),
        "42",
    );
    // A function field whose domain mentions the parameter.
    run(
        &format!(
            "{tags}inductive Reader (n : Nat) : Type where | mk (f : Tag n -> Nat) (t : Tag n) : Reader n\ndef apply (n : Nat) (r : Reader n) : Nat := match r with | .mk f t => f t\n#eval apply 5 (Reader.mk (fun t => tagValue 5 t + 2) (Tag.mk 40))"
        ),
        "42",
    );
}

#[test]
fn promoted_indices_run_equations_with_wildcard_parameter_patterns() {
    // The pin promotes this uniform written index to a parameter
    // (`fixedIndicesToParams`): `Ladder.rung : (n : Nat) -> Ladder n -> Ladder n`.
    let ladder = "inductive Ladder : Nat -> Type where | base (n : Nat) : Ladder n | rung (n : Nat) (rest : Ladder n) : Ladder n\n";
    run(
        &format!(
            "{ladder}def depth (n : Nat) : Ladder n -> Nat | .base _ => 0 | .rung _ rest => depth n rest + 1\ndef copy (n : Nat) : Ladder n -> Ladder n | .base _ => Ladder.base n | .rung _ rest => Ladder.rung n (copy n rest)\n#eval depth 7 (copy 7 (Ladder.rung 7 (Ladder.rung 7 (Ladder.base 7))))"
        ),
        "2",
    );
    run(
        &format!(
            "{ladder}def climb (n : Nat) : Ladder n -> Nat | .base _ => n | .rung _ rest => n + climb n rest\n#eval climb 14 (Ladder.rung 14 (Ladder.rung 14 (Ladder.base 14)))"
        ),
        "42",
    );
    run(
        &format!(
            "{ladder}def drain (n : Nat) : Ladder n -> Nat -> Nat | .base _, acc => acc | .rung _ rest, acc => drain n rest (acc + n)\n#eval drain 21 (Ladder.rung 21 (Ladder.rung 21 (Ladder.base 21))) 0"
        ),
        "42",
    );
    // Only the first index is promoted; the second stays an index. A child's
    // index and the parameter both reach each recursive call.
    run(
        "inductive Steps : Nat -> Nat -> Type where | stop (n : Nat) : Steps n 0 | step (n : Nat) (k : Nat) (rest : Steps n k) : Steps n (Nat.succ k)\ndef total (n m : Nat) : Steps n m -> Nat | .stop _ => n | .step _ k rest => n + total n k rest\n#eval total 14 2 (Steps.step 14 1 (Steps.step 14 0 (Steps.stop 14)))",
        "42",
    );
}

#[test]
fn mutual_and_nested_value_parameter_families_execute() {
    run(
        "mutual\ninductive Even (n : Nat) : Type where | zero : Even n | next (o : Odd n) : Even n\ninductive Odd (n : Nat) : Type where | next (e : Even n) : Odd n\nend\ndef shape (n : Nat) (o : Odd n) : Nat := match o with | .next e => match e with | .zero => n | .next _ => n + 1\n#eval shape 41 (Odd.next (Even.next (Odd.next Even.zero)))",
        "42",
    );
    run(
        "inductive Cell (n : Nat) : Type where | make (v : Nat) : Cell n\ndef read (n : Nat) (c : Cell n) : Nat := match c with | .make v => v + n\ndef sumCells (n : Nat) (xs : List (Cell n)) : Nat := match xs with | [] => 0 | c :: rest => read n c + sumCells n rest\n#eval sumCells 1 [Cell.make 39, Cell.make 1]",
        "42",
    );
}

#[test]
fn value_parameter_arguments_are_erased_like_type_arguments() {
    // `Cell.make 42` elaborates to `@Cell.make (work 30) 42`. The parameter is
    // dropped without being evaluated; only the field is a runtime value.
    let prefix = "def work (n : Nat) : Nat := match n with | .zero => 0 | .succ k => work k + 1\ninductive Cell (n : Nat) : Type where | make (v : Nat) : Cell n\n";
    let reader = |parameter: &str| {
        format!(
            "{prefix}def first (c : Cell ({parameter})) : Nat := match c with | .make v => v\n#eval first (Cell.make 42)"
        )
    };
    let idle = run(&reader("0"), "42");
    let erased = run(&reader("work 30"), "42");
    assert!(
        erased < idle + 30,
        "value parameter was evaluated: {idle} vs {erased}"
    );
}

#[test]
fn a_field_representation_computed_from_a_value_parameter_is_refused() {
    // The pin runs this with a boxed field of unknown type and prints 5. Here
    // no single layout serves both `Nat` and `String`, so the program is a
    // typed refusal that publishes nothing, never a guessed representation.
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let source = b"inductive Dep (b : Bool) : Type where | mk (x : if b then Nat else String) : Dep b\ndef get (d : Dep true) : Nat := match d with | .mk x => x\n#eval get (Dep.mk (5 : Nat))";
    // The source elaborates; compiler ingress refuses the representation.
    let error = base
        .execute_source_definitions(&[source], &options, limits())
        .expect_err("value-dependent field representation");
    assert!(format!("{error:?}").contains("Ingress("), "{error:?}");
    assert_eq!(base.logical_root(&options), root);
}

#[test]
fn reused_recursive_results_remain_shared_after_type_specialization() {
    let source = "def make (n : Nat) : List Nat := match n with | .zero => [] | .succ k => n :: make k\ndef double (xs : List Nat) : Nat := match xs with | .nil => 1 | .cons n tail => double tail + double tail\n#eval double (make 25)";
    let steps = run(source, "33554432");
    assert!(steps < 30000, "recursive hypothesis recomputed: {steps}");
}

#[test]
fn repeated_calls_on_a_child_share_heap_naturals() {
    let source =
        "def make (n : Nat) : List Nat := match n with | .zero => [] | .succ k => n :: make k
def triple (xs : List Nat) : Nat := match xs with
  | .nil => 1
  | .cons _ tail => triple tail + triple tail + triple tail
#eval triple (make 42)";
    // Both the result and the last shared child (3^41) exceed a machine word.
    let steps = run(source, "109418989131512359209");
    assert!(steps < 30_000, "recursive child recomputed: {steps}");
}

#[test]
fn specialization_stops_and_late_errors_do_not_publish_an_engine() {
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let source = b"#eval List.length [1, 2, 3, 4, 5]";
    let mut small = limits();
    small.vm.max_steps = 20;
    assert!(matches!(
        base.execute_source_definitions(&[source], &options, small)
            .unwrap(),
        Outcome::Inconclusive(_)
    ));
    let mut small = limits();
    small.ingress.fir.max_constructors = 0;
    assert!(
        base.execute_source_definitions(&[source], &options, small)
            .is_err()
    );
    assert!(
        base.execute_source_definitions(
            &[b"#eval List.length [1, 2]\ntheorem bad : 0 = 1 := by rfl"],
            &options,
            limits(),
        )
        .is_err()
    );
    assert_eq!(base.logical_root(&options), root);
    base.execute_source_definitions(&[source], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(base.logical_root(&options), root);
}

#[test]
fn repeated_compilation_keeps_bytecode_and_logical_declarations_identical() {
    let base = engine();
    let options = KVMap::new();
    let source = b"#eval List.length [\"hello\"] + List.length [[1, 2], [3]]";
    let one = base
        .execute_source_definitions(&[source], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let two = base
        .execute_source_definitions(&[source], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    for (a, b) in one.executions.iter().zip(&two.executions) {
        assert_eq!(a.flbc_artifact, b.flbc_artifact);
        assert_eq!(a.declaration, b.declaration);
    }
    assert_eq!(
        one.engine.logical_root(&options),
        two.engine.logical_root(&options)
    );
}
