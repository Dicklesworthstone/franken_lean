//! Local structural recursion goes through ordinary source and dual admission.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, SourceCheckLimits};

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn engine() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}
fn checked(base: &Engine, source: &str) -> Engine {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    )
    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
    .into_complete()
    .unwrap()
    .engine
}

/// The pin elaborates the rest of a definition with its `let rec` as a local without a value
/// (`elabLetRec`, Lean/Elab/LetRec.lean:140-147): `rfl : bar = 5` inside `foo` is a type mismatch
/// there (3:22). Once `foo` is complete the value is visible, so `foo = 6` by `rfl` holds for the
/// `where` form, which is the same `let rec` (2026-10-11).
#[test]
fn a_let_rec_is_opaque_inside_its_definition_and_transparent_after_it() {
    let base = engine();
    let inside = "def foo : Nat :=\n  let rec bar : Nat := 5\n  have h : bar = 5 := rfl\n  bar\n";
    let Err(error) = base.check_source_files(
        &[inside.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    ) else {
        panic!("unfolded a let rec inside its own definition");
    };
    assert_eq!(error.disposition(), ("elaboration", false, 1), "{error:?}");
    checked(
        &base,
        "def foo : Nat := bar + 1\nwhere bar : Nat := 5\ntheorem t : foo = 6 := rfl\n",
    );
}

/// `let rec` opacity survives the term's lexical scope, including occurrences
/// in parameter and result types. The pinned elaborator retains a
/// synthetic-opaque metavariable until the enclosing declaration is complete.
#[test]
fn local_recursive_types_do_not_unfold_while_the_enclosing_declaration_elaborates() {
    let base = engine();
    let before = base.logical_root(&KVMap::new());
    for source in [
        "def bad (x : (let rec ty (n : Nat) : Type := match n with | .zero => Nat | .succ k => ty k; ty 2)) : Nat := x",
        "def bad (x : Nat) : (let rec ty (n : Nat) : Type := match n with | .zero => Nat | .succ k => ty k; ty 2) := x",
        "def bad (x : (let rec ty : Type := Nat; ty)) : Nat := x",
        "def bad : Nat := let x : (let rec ty : Type := Nat; ty) := (7 : Nat); 0",
        "def bad : Nat := let m : Nat := (let rec n : Nat := 5; n); have h : m = 5 := rfl; m",
        "axiom bad : (let rec ty : Type := Nat; ty)",
        "inductive Bad where | mk (x : (let rec ty : Type := Nat; ty))",
    ] {
        let error = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .expect_err("a local recursive type cannot reveal its value during elaboration");
        assert_eq!(
            error.disposition(),
            ("elaboration", false, 1),
            "{source}\n{error:?}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), before);
    }
    checked(
        &base,
        "def constant (x : (let rec ty : Type := Nat; ty)) : Nat := 0\ntheorem computed : constant (7 : Nat) = 0 := by rfl",
    );
}

#[test]
fn deferred_local_recursion_closes_lexical_captures_before_admission() {
    checked(
        &engine(),
        "def result (n : Nat) : Nat := let base : Nat := n + 1; let rec get : Nat := base; get\ntheorem computed : result 6 = 7 := by rfl\ndef typeOf (A : Type) : Type := let rec ty : Type := A; ty\ndef value : typeOf Nat := (7 : Nat)\ntheorem valueComputed : value = (7 : Nat) := by rfl",
    );
}

#[test]
fn deferred_local_recursion_captures_instances_selected_by_its_continuation() {
    execute(
        "class Choice (A : Type) where chosen : A\ndef choose {A : Type} [Choice A] : A := Choice.chosen\ndef captureLate [Choice Nat] : Nat := let rec get (flag : Bool) : _ := choose; get false\n#eval @captureLate ⟨7⟩",
        "7",
    );
}

#[test]
fn public_header_freezing_keeps_local_functions_opaque_in_proof_bodies() {
    use fln::SourceModuleInput;
    use fln::source_check::modules::{SourceModuleCheckError, SourceModuleCheckLimits};

    let base = engine();
    let name = Name::from_components(["Main"]);
    let check = |source: &str| {
        base.check_source_modules(
            &[SourceModuleInput {
                name: &name,
                source: source.as_bytes(),
            }],
            &name,
            &KVMap::new(),
            SourceModuleCheckLimits::new(SourceCheckLimits::new(limits())),
        )
    };
    let accepted = check(
        "module\nprelude\npublic theorem exampleOpaque (x : (let rec ty : Type := Nat; ty)) : (1 : Nat) = 1 := rfl",
    )
    .unwrap()
    .into_complete()
    .unwrap();
    assert!(
        accepted
            .checked
            .engine
            .environment()
            .contains(&Name::from_components(["exampleOpaque"]))
    );
    let before = base.logical_root(&KVMap::new());
    let source = "module\nprelude\npublic theorem bad (x : (let rec ty : Type := Nat; ty)) : (1 : Nat) = 1 := by exact (let n : Nat := x; rfl)";
    let error = check(source)
        .expect_err("freezing a public header cannot disclose let-rec values to its body");
    let SourceModuleCheckError::Source { error, .. } = error else {
        panic!("expected a source elaboration error: {error:?}");
    };
    assert_eq!(
        error.disposition(),
        ("elaboration", false, 1),
        "{source}\n{error:?}"
    );
    assert_eq!(base.logical_root(&KVMap::new()), before);
}

#[test]
fn suspended_recursion_hypotheses_remain_hidden_from_local_proof_search() {
    execute(
        "inductive Branch where | base | left (child : Branch) | right (child : Branch)\ndef value (fallback : Nat) (x : Branch) : Nat := match x with | .base => 0 | .left child => value fallback child | .right child => let rec h (flag : Bool) : Nat := (by assumption); h false\n#eval value 7 (Branch.right Branch.base)",
        "7",
    );
}

#[test]
fn local_recursors_capture_outer_values_and_compute_without_global_helpers() {
    let base = engine();
    let result = checked(
        &base,
        "def repeatN (base n : Nat) : Nat := let rec loop (k : Nat) : Nat := match k with | .zero => base | .succ j => loop j + 1; loop n\ntheorem computes : repeatN 10 5 = 15 := by rfl",
    );
    assert!(
        !result
            .environment()
            .contains(&Name::from_components(["loop"]))
    );
    assert!(
        !result
            .environment()
            .contains(&Name::from_components(["repeat", "loop"]))
    );
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["repeat"]))
    );
}

#[test]
fn local_recursive_accumulators_vary_and_completed_functions_can_escape() {
    checked(
        &engine(),
        "def mk (base : Nat) : Nat -> Nat := let rec loop (k acc : Nat) : Nat := match k with | .zero => acc | .succ j => loop j (acc + 1); fun n => loop n base\ntheorem computes : mk 30 12 = 42 := by rfl",
    );
}

#[test]
fn structural_calls_generalize_an_unmatched_earlier_accumulator() {
    checked(
        &engine(),
        "def front (a n : Nat) : Nat := match n with | .zero => a | .succ k => front (a + 1) k\ntheorem computes : front 10 32 = 42 := by rfl",
    );
}

#[test]
fn local_structural_calls_generalize_an_unmatched_earlier_accumulator() {
    checked(
        &engine(),
        "def result : Nat := let rec go (a n : Nat) : Nat := match n with | .zero => a | .succ k => go (a + 1) k; go 10 32\ntheorem computes : result = 42 := by rfl",
    );
}

#[test]
fn structural_generalization_propagates_through_dependent_parameter_domains() {
    checked(
        &engine(),
        "def front (a : Nat) (h : a = a) (n : Nat) : Nat := match n with | .zero => a | .succ k => front (a + 1) rfl k\ntheorem computes : front 10 rfl 32 = 42 := by rfl",
    );
}

#[test]
fn structural_generalization_accumulates_parameters_discovered_in_different_branches() {
    checked(
        &engine(),
        "inductive Path where | stop : Path | left (rest : Path) : Path | right (rest : Path) : Path\ndef count (a b : Nat) (p : Path) : Nat := match p with | .stop => a + b | .left rest => count (a + 1) b rest | .right rest => count a (b + 2) rest\ntheorem computes : count 10 20 (Path.left (Path.right Path.stop)) = 33 := by rfl",
    );
}

#[test]
fn nested_local_generalization_preserves_owners_and_tactic_choices() {
    checked(
        &engine(),
        "def result : Nat := by first | exact (let rec go (a n : Nat) : Nat := match n with | .zero => a | .succ k => let rec inner (b m : Nat) : Nat := match m with | .zero => b | .succ j => inner (b + 1) j; go (inner a 1) k; go 10 32) | exact 0\ntheorem computes : result = 42 := by rfl",
    );
}

#[test]
fn outer_recursive_calls_inside_local_helpers_keep_their_owner() {
    checked(
        &engine(),
        "def front (a n : Nat) : Nat := match n with | .zero => a | .succ k => let rec inner (a n : Nat) : Nat := match n with | .zero => front (a + 1) k | .succ j => inner a j; inner a 1\ntheorem computes : front 10 3 = 13 := by rfl",
    );
}

#[test]
fn ordinary_tactic_failure_after_generalization_still_tries_the_next_alternative() {
    checked(
        &engine(),
        "def result : Nat := by first | exact (let rec go (a n : Nat) : Nat := match n with | .zero => a | .succ k => go (a + 1) k; true) | exact 42\ntheorem computes : result = 42 := by rfl",
    );
}

#[test]
fn generalized_earlier_accumulators_execute_on_golem() {
    execute(
        "def front (a n : Nat) : Nat := match n with | .zero => a | .succ k => front (a + 1) k\n#eval front 10 32",
        "42",
    );
    execute(
        "def result : Nat := let rec go (a n : Nat) : Nat := match n with | .zero => a | .succ k => go (a + 1) k; go 10 32\n#eval result",
        "42",
    );
}

#[test]
fn changed_earlier_arguments_do_not_hide_nondecreasing_calls() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def bad (a n : Nat) : Nat := match n with | .zero => a | .succ k => bad (a + 1) n",
        "def bad (a n : Nat) : Nat := match n with | .zero => a | .succ k => bad ((fun ignored : Nat => a + 1) (bad a n)) k",
        "def bad : Nat := let rec go (a n : Nat) : Nat := match n with | .zero => a | .succ k => go (a + 1) n; go 0 3",
    ] {
        let problem = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .unwrap_err();
        assert_eq!(problem.disposition().2, 1, "{problem:?}");
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }
    checked(&base, "def recovered : Nat := 42");
}

#[test]
fn local_recursive_names_shadow_outer_locals_and_globals_only_in_the_value() {
    checked(
        &engine(),
        "def f (n : Nat) : Nat := 99\ndef outer (f : Nat -> Nat) : Nat := let rec f (n : Nat) : Nat := match n with | .zero => 0 | .succ k => f k + 1; f 3\ntheorem computes : outer f = 3 := by rfl\ntheorem restored : f 3 = 99 := by rfl",
    );
}

#[test]
fn inferred_local_domains_do_not_hide_self_from_written_annotations() {
    let base = checked(&engine(), "def loop : Type := Nat");
    let before = base.logical_root(&KVMap::new());
    let source = "def bad : Nat := let rec loop : Nat -> Nat := fun (n : loop) => n; loop 0";
    let problem = base
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .expect_err("the written domain must see the recursive function, not the outer type");
    assert_eq!(problem.disposition(), ("elaboration", false, 1));
    assert_eq!(base.logical_root(&KVMap::new()), before);
    assert!(!base.environment().contains(&Name::from_components(["bad"])));
}

#[test]
fn captured_functions_and_implicit_local_parameters_preserve_scope() {
    checked(
        &engine(),
        "def repeatN {A : Type} (step : A -> A) (seed : A) (n : Nat) : A := let rec loop {B : Type} (f : B -> B) (zero : B) (k : Nat) : B := match k with | .zero => zero | .succ j => f (loop f zero j); loop step seed n\ntheorem computes : repeatN (fun n : Nat => n + 2) 1 3 = 7 := by rfl",
    );
}

#[test]
fn nested_local_recursors_restore_the_enclosing_recursion_state() {
    checked(
        &engine(),
        "def outer (n : Nat) : Nat := let rec loop (k : Nat) : Nat := match k with | .zero => 0 | .succ j => let rec inner (m : Nat) : Nat := match m with | .zero => 1 | .succ q => inner q + 1; loop j + inner 2; loop n\ntheorem computes : outer 4 = 12 := by rfl",
    );
}

#[test]
fn ordinary_let_helpers_and_header_shadowing_do_not_become_recursive() {
    checked(
        &engine(),
        "def outer : Nat := let rec id (id : Nat) : Nat := id; let helper (n : Nat) : Nat := id n; helper 7\ntheorem computes : outer = 7 := by rfl",
    );
}

#[test]
fn local_recursion_can_produce_types_and_proofs() {
    checked(
        &engine(),
        "def ty (n : Nat) : Type := let rec loop (k : Nat) : Type := match k with | .zero => Nat | .succ j => loop j; loop n\ndef value : ty 3 := (7 : Nat)\ntheorem result : value = (7 : Nat) := by rfl\ntheorem reflexive (n : Nat) : n = n := let rec proof (k : Nat) : k = k := match k with | .zero => by rfl | .succ j => (by rfl); proof n",
    );
}

#[test]
fn invalid_recursive_values_are_not_erased_even_when_the_binding_is_unused() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def bad : Nat := let rec f (n : Nat) : Nat := match n with | .zero => 0 | .succ k => f n; 7",
        "def bad : Nat := let rec f (n : Nat) : Nat := f n; 7",
        "def bad : Nat := let rec f (n : Nat) : Nat := match n with | .zero => true | .succ k => f k; 7",
        "def bad : Nat := let rec f (n : Nat) : Nat := match n with | .zero => 0 | .succ k => let ignore : Nat := f n; f k; 7",
        "theorem bad : 0 = 1 := let rec f (n : Nat) : 0 = 1 := match n with | .zero => by rfl | .succ k => f k; f 1",
    ] {
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits())
            )
            .is_err(),
            "{source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }
    checked(
        &base,
        "def recovery : Nat := let rec f (n : Nat) : Nat := match n with | .zero => 0 | .succ k => f k + 1; f 3",
    );
}

#[test]
fn structural_selection_retries_the_second_match_column() {
    checked(
        &engine(),
        "def add (x y : Nat) : Nat := let rec go (a b : Nat) : Nat := match a, b with | _, .zero => a | _, .succ k => go a k + 1; go x y\ntheorem computes : add 10 5 = 15 := by rfl",
    );
}

#[test]
fn later_structural_candidates_can_change_earlier_accumulators() {
    checked(
        &engine(),
        "def add (x y : Nat) : Nat := let rec go (a b : Nat) : Nat := match a, b with | _, .zero => a | _, .succ k => go (a + 1) k; go x y\ntheorem computes : add 10 5 = 15 := by rfl",
    );
}

#[test]
fn nonrecursive_local_rec_matches_need_no_decreasing_parameter() {
    checked(
        &engine(),
        "def outer (n : Nat) : Nat := let rec choose (x : Nat) : Nat := match n with | .zero => x | .succ k => x + k; choose 10\ntheorem computes : outer 6 = 15 := by rfl",
    );
}

#[test]
fn nested_candidate_stacks_restore_outer_candidates() {
    checked(
        &engine(),
        "def outer (n : Nat) : Nat := let rec go (a b : Nat) : Nat := match a, b with | _, .zero => a | _, .succ k => let rec inner (x y : Nat) : Nat := match x, y with | _, .zero => x | _, .succ j => inner (x + 1) j; go (inner a 2) k; go 0 n\ntheorem computes : outer 3 = 6 := by rfl",
    );
}

#[test]
fn proof_alternatives_recover_from_failed_recursive_helpers() {
    checked(
        &engine(),
        "def chosen : Nat := by first | exact (let rec loop (n : Nat) : Nat := match n with | .zero => 0 | .succ k => loop n; loop 2) | exact 9\ntheorem computes : chosen = 9 := by rfl",
    );
    checked(
        &engine(),
        "def chosen : Nat := let rec loop (n : Nat) : Nat := match n with\n | .zero => by\n     first | exact missing | exact 0\n | .succ k => loop k + 1; loop 3\ntheorem computes : chosen = 3 := by rfl",
    );
}

#[test]
fn parenthesized_recursive_matrices_keep_candidate_information() {
    checked(
        &engine(),
        "def add (x y : Nat) : Nat := (let rec go (a b : Nat) : Nat := ((match a, b with | _, .zero => a | _, .succ k => go (a + 1) k)); go x y)\ntheorem computes : add 10 5 = 15 := by rfl",
    );
}

#[test]
fn all_failed_candidates_and_failed_continuations_preserve_the_input() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def bad : Nat := let rec go (a b : Nat) : Nat := match a, b with | .zero, _ => 0 | .succ x, .zero => 0 | .succ x, .succ y => go a b; 0",
        "def bad : Nat := let rec go (a b : Nat) : Nat := match a, b with | _, .zero => a | _, .succ k => let unused : Nat := go a b; go a k; 0",
        "def bad : Nat := let rec go (a b : Nat) : Nat := match a, b with | _, .zero => a | _, .succ k => go a k; missing",
        "def bad : Nat := let rec go (a b : Nat) : Nat := match a, b with | _, .zero => true | _, .succ k => go a k; 0",
    ] {
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits())
            )
            .is_err(),
            "{source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }
    checked(
        &base,
        "def recovery : Nat := let rec go (a b : Nat) : Nat := match a, b with | _, .zero => a | _, .succ k => go (a + 1) k; go 20 22",
    );
}

#[test]
fn local_candidate_resource_stops_are_not_tactic_success() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let source = "def result : Nat := by first | exact (let rec go (a b : Nat) : Nat := match a, b with | _, .zero => a | _, .succ k => go (a + 1) k; go 20 22) | exact 0";
    let mut low = SourceCheckLimits::new(limits());
    low.admission.kernel = low.admission.kernel.narrowed(0, 32);
    match base.check_source_files(&[source.as_bytes()], &KVMap::new(), low) {
        Ok(fln::Outcome::Inconclusive(_)) => {}
        Err(error) => assert!(
            matches!(error.disposition(), ("resource" | "inconclusive", false, 3)),
            "{error:?}"
        ),
        result => panic!("resource stop swallowed: {result:?}"),
    }
    assert_eq!(base.logical_root(&KVMap::new()), root);
    checked(&base, source);
}

#[test]
fn generalization_resource_stops_do_not_select_a_successful_tactic_fallback() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let source = "def result : Nat := by first | exact (let rec go (a b n : Nat) : Nat := match n with | .zero => a + b | .succ k => go (a + 1) (b + 2) k; go 10 20 4) | exact 0\ntheorem computes : result = 42 := by rfl";
    let mut stopped = 0;
    for steps in [100, 1_000, 10_000] {
        let mut low = SourceCheckLimits::new(limits());
        low.admission.kernel = low.admission.kernel.narrowed(steps, 256);
        match base.check_source_files(&[source.as_bytes()], &KVMap::new(), low) {
            Ok(fln::Outcome::Inconclusive(_)) => stopped += 1,
            Err(error) => {
                assert!(
                    matches!(error.disposition(), ("resource" | "inconclusive", false, 3)),
                    "steps={steps}: {error:?}"
                );
                stopped += 1;
            }
            Ok(fln::Outcome::Complete(_)) => {}
            result => panic!("steps={steps}: {result:?}"),
        }
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }
    assert!(
        stopped > 0,
        "the bounded controls must actually exhaust work"
    );
    checked(&base, source);
}

#[test]
fn newline_layout_separates_recursive_values_and_continuations() {
    checked(
        &engine(),
        "def sum (n : Nat) : Nat :=\n  let rec go (acc k : Nat) : Nat :=\n    match acc, k with\n    | _, .zero => acc\n    | _, .succ j => go (acc + 1) j\n  go 10 n\ntheorem computes : sum 5 = 15 := by rfl",
    );
}

#[test]
fn newline_layout_keeps_nested_local_definitions_and_branch_scopes() {
    checked(
        &engine(),
        "def result (n : Nat) : Nat :=\n  let rec go (k : Nat) : Nat :=\n    match k with\n    | .zero => 0\n    | .succ j =>\n      let rec inner (q : Nat) : Nat :=\n        match q with\n        | .zero => 1\n        | .succ r => inner r + 1\n      let amount : Nat := inner 2\n      go j + amount\n  let final : Nat := go n\n  final\ntheorem computes : result 4 = 12 := by rfl",
    );
}

#[test]
fn newline_continuations_preserve_parentheses_and_ordinary_let_scopes() {
    checked(
        &engine(),
        "def result : Nat := (\n  let rec id (n : Nat) : Nat := n\n  let plus (n : Nat) : Nat := n + 2\n  plus (id 40))\ntheorem computes : result = 42 := by rfl",
    );
}

fn execute(source: &str, expected: &str) {
    let result = engine()
        .execute_source_definitions(
            &[source.as_bytes()],
            &KVMap::new(),
            fln::EngineExecutionLimits::new(limits().kernel),
        )
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
        .into_complete()
        .unwrap();
    let fln::VmExit::Returned(result) = &result.executions.last().unwrap().exit else {
        panic!("recursive program did not return")
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&result.value).as_deref(),
        Some(expected)
    );
}

#[test]
fn recursive_local_programs_execute_on_the_native_vm() {
    execute(
        "def count (base n : Nat) : Nat :=\n  let rec go (acc k : Nat) : Nat :=\n    match acc, k with\n    | _, .zero => acc\n    | _, .succ j => go (acc + 1) j\n  go base n\n#eval count 10 32",
        "42",
    );
    execute(
        "#eval let rec go (k : Nat) : Nat := match k with | .zero => 0 | .succ j => go j + 1; go 42",
        "42",
    );
}

#[test]
fn recursive_local_programs_capture_owned_strings_and_functions() {
    execute(
        "def repeatN (suffix : String) (n : Nat) : Nat :=\n  let rec go (k : Nat) : String :=\n    match k with\n    | .zero => suffix\n    | .succ j => go j ++ suffix\n  String.length (go n)\n#eval repeatN \"abc\" 3",
        "12",
    );
    execute(
        "def repeatN (step : Nat -> Nat) (seed n : Nat) : Nat := let rec go (k : Nat) : Nat := match k with | .zero => seed | .succ j => step (go j); go n\n#eval repeatN (fun n : Nat => n + 2) 2 20",
        "42",
    );
}

#[test]
fn local_recursion_eliminates_user_defined_data_with_captured_parameters() {
    checked(
        &engine(),
        "inductive Chain (A : Type) where | nil | cons (head : A) (tail : Chain A)\ndef size {A : Type} (xs : Chain A) : Nat :=\n  let rec go (ys : Chain A) : Nat :=\n    match ys with\n    | .nil => 0\n    | .cons x tail => go tail + 1\n  go xs\ntheorem computes : size (Chain.cons 1 (Chain.cons 2 Chain.nil)) = 2 := by rfl",
    );
}

#[test]
fn local_recursion_retains_access_to_its_enclosing_recursive_definition() {
    checked(
        &engine(),
        "def outside (n : Nat) : Nat := match n with\n| .zero => 0\n| .succ k =>\n  let rec inside (m : Nat) : Nat := match m with\n    | .zero => outside k\n    | .succ j => inside j + 1\n  inside 2\ntheorem computes : outside 3 = 6 := by rfl",
    );
}

#[test]
fn recursive_definition_captures_survive_multiple_local_levels() {
    checked(
        &engine(),
        "def outside (n : Nat) : Nat := match n with | .zero => 0 | .succ k => let rec middle (x : Nat) : Nat := match x with | .zero => outside k | .succ j => let rec inner (y : Nat) : Nat := match y with | .zero => outside k | .succ q => inner q + 1; middle j + inner 1; middle 1\ntheorem computes : outside 3 = 7 := by rfl",
    );
}

#[test]
fn enclosing_recursive_names_keep_namespace_and_lexical_shadowing() {
    checked(
        &engine(),
        "namespace Area\ndef outside (n : Nat) : Nat := match n with | .zero => 0 | .succ k => let rec inside (m : Nat) : Nat := match m with | .zero => Area.outside k | .succ j => inside j + 1; inside 2\ntheorem computes : outside 3 = 6 := by rfl\ndef shadow (n : Nat) : Nat := match n with | .zero => 0 | .succ k => let prior : Nat := shadow k; let rec inside (shadow : Nat -> Nat) (m : Nat) : Nat := match m with | .zero => shadow prior | .succ j => inside shadow j + 1; inside (fun x : Nat => x + 1) 1\ntheorem shadowed : shadow 3 = 6 := by rfl\nend Area",
    );
}

#[test]
fn enclosing_recursive_calls_still_require_structural_descent_inside_helpers() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def outside (n : Nat) : Nat := match n with | .zero => 0 | .succ k => let rec inside (m : Nat) : Nat := match m with | .zero => outside n | .succ j => inside j + 1; inside 2",
        "def outside (n : Nat) : Nat := match n with | .zero => 0 | .succ k => let rec inside (m : Nat) : Nat := match m with | .zero => let unused : Nat := outside n; outside k | .succ j => inside j + 1; 0",
        "def outside (n : Nat) : Nat := match n with | .zero => 0 | .succ k => let rec inside (m : Nat) : Nat := match m with | .zero => outside | .succ j => inside j; 0",
    ] {
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits())
            )
            .is_err(),
            "{source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }
    checked(
        &base,
        "def recovery (n : Nat) : Nat := match n with | .zero => 0 | .succ k => let rec inside (m : Nat) : Nat := match m with | .zero => recovery k | .succ j => inside j + 1; inside 2\ntheorem computes : recovery 3 = 6 := by rfl",
    );
}

// The decreasing match is scoped under a dependent conditional's proof lambda,
// as in Init.Prelude's Array.appendCore/Array.extract. The proof is consumed by
// a checked dependent call rather than merely discarded by the fixture. The
// bounded seed has checked equality decisions, but not Prelude's Nat order.
// Stop at equality here; the full Prelude probe retains its original LT goal.
const LOCAL_COURSE_COUNT: &str = r#"
def boundedAdvance (limit index : Nat) (_ : Not (index = limit)) : Nat := Nat.succ index
def countUntil (limit fuel : Nat) : Nat :=
  let rec loop (i j : Nat) : Nat :=
    dite (Not (j = limit))
      (fun hlt =>
        match i with
        | 0 => j
        | Nat.succ k => loop k (boundedAdvance limit j hlt))
      (fun _ => j)
  loop fuel 0
"#;

#[test]
fn local_course_recursion_under_dependent_branches_keeps_proofs_and_execution() {
    execute(
        &format!(
            "{LOCAL_COURSE_COUNT}\ntheorem stopAtLimit : countUntil 2 3 = 2 := rfl\ntheorem stopAtFuel : countUntil 3 2 = 2 := rfl\n#eval countUntil 2 3"
        ),
        "2",
    );
}

#[test]
fn local_course_recursion_generalizes_an_earlier_changing_accumulator() {
    execute(
        &format!(
            r#"{LOCAL_COURSE_COUNT}
def countFrom (limit start fuel : Nat) : Nat :=
  let rec loop (j i : Nat) : Nat :=
    dite (Not (j = limit))
      (fun hlt =>
        match i with
        | 0 => j
        | Nat.succ k => loop (boundedAdvance limit j hlt) k)
      (fun _ => j)
  loop start fuel
theorem counted : countFrom 3 1 4 = 3 := rfl
#eval countFrom 3 1 4
"#
        ),
        "3",
    );
}

#[test]
fn local_course_candidates_reject_nondecreasing_calls_and_invalid_proofs() {
    let base = checked(&engine(), LOCAL_COURSE_COUNT);
    let before = base.logical_root(&KVMap::new());
    for (source, recursive) in [
        (
            "def bad (limit fuel : Nat) : Nat := let rec loop (i j : Nat) : Nat := dite (Not (j = limit)) (fun _ => match i with | 0 => j | Nat.succ k => loop i j) (fun _ => j); loop fuel 0",
            true,
        ),
        (
            "def bad (limit fuel : Nat) : Nat := let rec loop (i j : Nat) : Nat := dite (Not (j = limit)) (fun _ => match i with | 0 => j | Nat.succ k => let unused := loop i j; loop k (Nat.succ j)) (fun _ => j); loop fuel 0",
            true,
        ),
        (
            "def bad (limit fuel : Nat) : Nat := let rec loop (i j : Nat) : Nat := dite (Not (j = limit)) (fun _ => match i with | 0 => let wrong : 0 = 1 := (by rfl); j | Nat.succ k => loop k (Nat.succ j)) (fun _ => j); loop fuel 0",
            false,
        ),
        ("theorem bad : countUntil 2 3 = 3 := by rfl", false),
    ] {
        let problem = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .expect_err(source);
        assert_eq!(
            problem.disposition(),
            ("elaboration", false, 1),
            "{source}: {problem:?}"
        );
        let diagnostic = format!("{problem:?}");
        if recursive {
            assert!(
                diagnostic.contains("Recursion(NotDecreasing)"),
                "{source}: {diagnostic}"
            );
        } else {
            assert!(
                diagnostic.contains("TypeMismatch")
                    || diagnostic.contains("ConversionRefused")
                    || diagnostic.contains("Tactic(ApplyMismatch)"),
                "{source}: {diagnostic}"
            );
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);
        assert!(!base.environment().contains(&Name::from_components(["bad"])));
    }
}

const INFERRED_EQUATION_DATA: &str = r#"
inductive Chain (A : Type) where
  | nil : Chain A
  | cons (head : A) (tail : Chain A) : Chain A
structure Buffer where
  count : Nat
def Buffer.push (r : Buffer) (n : Nat) : Buffer := ⟨r.count + n⟩
"#;

#[test]
fn inferred_equation_local_recursion_preserves_record_accumulators() {
    execute(
        &format!(
            r#"{INFERRED_EQUATION_DATA}
def collect (xs : Chain Nat) : Buffer :=
  let rec loop
    | Chain.nil, r => r
    | Chain.cons n tail, r => loop tail (r.push n)
  loop xs ⟨0⟩
theorem computed : (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count = 5 := by rfl
#eval (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count
"#
        ),
        "5",
    );
}

#[test]
fn pending_accumulator_keeps_the_intervening_let_scope() {
    execute(
        &format!(
            r#"{INFERRED_EQUATION_DATA}
def collect (xs : Chain Nat) (start : Nat) : Buffer :=
  let rec loop
    | Chain.nil, r => r
    | Chain.cons n tail, r => loop tail (r.push n)
  let seed := start + 1
  let initial := seed + 2
  loop xs ⟨initial⟩
theorem computed : (collect (Chain.cons 2 Chain.nil) 7).count = 12 := by rfl
#eval (collect (Chain.cons 2 Chain.nil) 7).count
"#
        ),
        "12",
    );
}

#[test]
fn an_invalid_delayed_accumulator_cannot_select_another_tactic() {
    let base = checked(&engine(), INFERRED_EQUATION_DATA);
    let before = base.logical_root(&KVMap::new());
    let source = |field| {
        format!(
            r#"
def collect (xs : Chain Nat) (start : Nat) : Buffer := by
  first
  | exact (
      let rec loop
        | Chain.nil, r => r
        | Chain.cons n tail, r => loop tail (r.push n)
      let seed := start + 1
      loop xs ⟨{field}⟩)
  | exact ⟨99⟩
"#
        )
    };
    // The field is checked after the recursive body has supplied its type.
    // No choice of the unknown parameter of Chain.nil can turn it into Nat.
    let problem = base
        .check_source_files(
            &[source("Chain.nil").as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .expect_err("a delayed field error must survive first");
    assert_eq!(problem.disposition(), ("elaboration", false, 1));
    assert_eq!(base.logical_root(&KVMap::new()), before);
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["collect"]))
    );
    checked(
        &base,
        &format!(
            "{}\ntheorem computed : (collect (Chain.cons 2 Chain.nil) 7).count = 10 := by rfl",
            source("seed")
        ),
    );
}

#[test]
fn inferred_equation_local_recursion_preserves_polymorphic_record_accumulators() {
    // List in the original Prelude is universe polymorphic. A fixed Type
    // family does not expose the delayed application failure at toByteArray.
    for annotation in ["", " : _", " : Chain Nat -> _"] {
        execute(
            &format!(
                r#"
universe u
inductive Chain (A : Type u) where
  | nil : Chain A
  | cons (head : A) (tail : Chain A) : Chain A
structure Buffer where
  count : Nat
def Buffer.push (r : Buffer) (n : Nat) : Buffer := ⟨r.count + n⟩
def collect (xs : Chain Nat) : Buffer :=
  let rec loop{annotation}
    | Chain.nil, r => r
    | Chain.cons n tail, r => loop tail (r.push n)
  loop xs ⟨0⟩
theorem computed : (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count = 5 := by rfl
#eval (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count
"#
            ),
            "5",
        );
    }
}

#[test]
fn recursive_calls_use_the_declared_argument_names_before_replay() {
    // The body calls its argument `items`. Callers see the declared `xs`,
    // even while the accumulator type still has to be inferred.
    checked(
        &engine(),
        r#"
inductive Chain (A : Type) where
  | nil : Chain A
  | cons (head : A) (tail : Chain A) : Chain A
def count {A : Type} (bs : Chain A) : Nat :=
  let rec loop : (A : Type) → (xs : Chain A) → _ := fun B items r =>
    match items with
    | Chain.nil => r
    | Chain.cons _ tail => loop B tail (Nat.succ r)
  loop (xs := bs) A Nat.zero
theorem computed : count (Chain.cons 2 Chain.nil) = 1 := by rfl
"#,
    );
}

#[test]
fn inferred_recursive_headers_preserve_dependent_names_and_opaque_tails() {
    execute(
        r#"
universe u
inductive Chain (A : Type u) where
  | nil : Chain A
  | cons (head : A) (tail : Chain A) : Chain A
structure Buffer where
  count : Nat
def Buffer.push {A : Type u} (r : Buffer) (n : A) : Buffer := ⟨Nat.succ r.count⟩
def collect {A : Type u} (bs : Chain A) : Buffer :=
  let rec loop : (A : Type u) → (xs : Chain A) → _ := fun B items r =>
    match items with
    | Chain.nil => r
    | Chain.cons b tail => loop B tail (r.push b)
  loop (xs := bs) A ⟨0⟩
theorem computed : (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count = 2 := by rfl
#eval (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count
"#,
        "2",
    );
    let base = engine();
    let before = base.logical_root(&KVMap::new());
    let source = r#"
def bad : Nat :=
  let rec hidden : Type := Nat → Nat
  let rec get : Nat → hidden := fun n r => r
  get 0 1
"#;
    let problem = base
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .expect_err("an opaque local type is not an assignable header hole");
    assert_eq!(problem.disposition(), ("elaboration", false, 1));
    assert_eq!(base.logical_root(&KVMap::new()), before);
    assert!(!base.environment().contains(&Name::from_components(["bad"])));
}

#[test]
fn inferred_equation_local_recursion_preserves_nat_accumulators() {
    execute(
        r#"
def sumTo (n : Nat) : Nat :=
  let rec loop
    | Nat.zero, r => r
    | Nat.succ k, r => loop k (r + k + 1)
  loop n 0
theorem computed : sumTo 3 = 6 := by rfl
#eval sumTo 3
"#,
        "6",
    );
}

#[test]
fn inferred_equation_local_recursion_rejects_nondecreasing_calls_and_wrong_fields() {
    let base = checked(&engine(), INFERRED_EQUATION_DATA);
    let before = base.logical_root(&KVMap::new());
    for (source, recursive) in [
        (
            r#"
def bad (xs : Chain Nat) : Buffer :=
  let rec loop
    | Chain.nil, r => r
    | Chain.cons n tail, r => loop (Chain.cons n tail) (r.push n)
  loop xs ⟨0⟩
"#,
            true,
        ),
        (
            r#"
def bad (xs : Chain Nat) : Buffer :=
  let rec loop
    | Chain.nil, r => r
    | Chain.cons _ tail, r => loop tail (r.push "wrong")
  loop xs ⟨0⟩
"#,
            false,
        ),
        (
            r#"
def bad (xs : Chain Nat) : Nat :=
  let rec loop
    | Chain.nil => 0
    | Chain.cons _ tail => loop tail
  let first := loop xs
  let second := loop (Chain.cons true Chain.nil)
  first + second
"#,
            false,
        ),
    ] {
        let problem = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .expect_err(source);
        assert_eq!(
            problem.disposition(),
            ("elaboration", false, 1),
            "{source}: {problem:?}"
        );
        let diagnostic = format!("{problem:?}");
        if recursive {
            assert!(
                diagnostic.contains("Recursion(NotDecreasing)"),
                "{source}: {diagnostic}"
            );
        } else {
            assert!(
                diagnostic.contains("TypeMismatch") || diagnostic.contains("ConversionRefused"),
                "{source}: {diagnostic}"
            );
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);
        assert!(!base.environment().contains(&Name::from_components(["bad"])));
    }
}

#[test]
fn inferred_equation_local_recursion_preserves_delayed_field_arguments_and_captures() {
    for (definition, expected) in [
        (
            r#"
def collect (xs : Chain Nat) : Buffer :=
  let initial := Buffer.mk 7
  let rec loop
    | Chain.nil, r => r
    | Chain.cons n tail, r =>
      let next := r.push (n + 1)
      loop tail next
  loop xs initial
theorem computed : (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count = 14 := by rfl
#eval (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count
"#,
            "14",
        ),
        (
            r#"
def collect (xs : Chain Nat) : Buffer :=
  let rec loop
    | Chain.nil, r => r
    | Chain.cons n tail, r => loop tail (r.push ((fun x => x + 1) n))
  loop xs ⟨0⟩
theorem computed : (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count = 7 := by rfl
#eval (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count
"#,
            "7",
        ),
        (
            r#"
def collect (xs : Chain Nat) : Buffer :=
  let rec loop
    | Chain.nil, r => r
    | Chain.cons _ tail, r => loop tail (r.push ((loop tail r).count))
  loop xs ⟨1⟩
theorem computed : (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count = 6 := by rfl
#eval (collect (Chain.cons 2 (Chain.cons 3 Chain.nil))).count
"#,
            "6",
        ),
    ] {
        execute(&format!("{INFERRED_EQUATION_DATA}\n{definition}"), expected);
    }
}

#[test]
fn inferred_equation_local_recursion_checks_delayed_fields_even_in_unused_values() {
    let base = checked(&engine(), INFERRED_EQUATION_DATA);
    let before = base.logical_root(&KVMap::new());
    for (source, recursive) in [
        (
            r#"
def bad (xs : Chain Nat) : Buffer :=
  let rec loop
    | Chain.nil, r => r
    | Chain.cons n tail, r => loop tail (r.push ((loop (Chain.cons n tail) r).count))
  loop xs ⟨0⟩
"#,
            true,
        ),
        (
            r#"
def bad (xs : Chain Nat) : Nat :=
  let rec loop
    | Chain.nil, r => r
    | Chain.cons _ tail, r => loop tail (r.push "wrong")
  let unused : Buffer := loop xs ⟨0⟩
  0
"#,
            false,
        ),
        (
            r#"
def bad (xs : Chain Nat) : Nat :=
  let rec loop
    | Chain.nil, r => r
    | Chain.cons n tail, r => loop tail (r.push ((loop (Chain.cons n tail) r).count))
  let unused : Buffer := loop xs ⟨0⟩
  0
"#,
            true,
        ),
    ] {
        let problem = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .expect_err(source);
        assert_eq!(
            problem.disposition(),
            ("elaboration", false, 1),
            "{source}: {problem:?}"
        );
        let diagnostic = format!("{problem:?}");
        if recursive {
            assert!(
                diagnostic.contains("Recursion(NotDecreasing)"),
                "{source}: {diagnostic}"
            );
        } else {
            assert!(
                diagnostic.contains("TypeMismatch") || diagnostic.contains("ConversionRefused"),
                "{source}: {diagnostic}"
            );
        }
        assert_eq!(base.logical_root(&KVMap::new()), before);
        assert!(!base.environment().contains(&Name::from_components(["bad"])));
    }
}
