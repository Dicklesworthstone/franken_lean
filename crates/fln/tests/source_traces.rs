//! Raw trace observations travel beside ordinary checked source admission.
#![forbid(unsafe_code)]
use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name,
    SourceCommandBatchExecution,
};

fn engine() -> Engine {
    Engine::with_source_seed(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )))
    .unwrap()
    .into_complete()
    .unwrap()
}
fn run(base: &Engine, source: &str) -> SourceCommandBatchExecution {
    base.execute_source_commands_with_checks(
        source.as_bytes(),
        &KVMap::new(),
        EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
    )
    .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
    .into_complete()
    .unwrap()
}
fn texts(result: &SourceCommandBatchExecution) -> Vec<&str> {
    result
        .traces
        .iter()
        .map(|row| row.message.as_str())
        .collect()
}

#[test]
fn snapshots_group_hypotheses_and_retain_let_values_without_executing_examples() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let source = "example (a b : Nat) (h : a = b) : a = b := by\n  let x : Nat := 7\n  trace_state\n  exact h\n  trace_state\n";
    let result = run(&base, source);
    assert_eq!(
        texts(&result),
        ["a b : Nat\nh : a = b\nx : Nat := 7\n⊢ a = b", ""]
    );
    assert_eq!(result.batch.engine.logical_root(&KVMap::new()), root);
    assert!(result.batch.executions.is_empty());
    assert_eq!(result.checks.len(), 1);
}

#[test]
fn failed_choices_retain_raw_observations_but_not_failed_proofs() {
    let result = run(
        &engine(),
        "example (h : True) : True := by\n  first | (trace_state; fail) | exact h\n  trace_state",
    );
    assert_eq!(texts(&result), ["h : True\n⊢ True", ""]);
}

#[test]
fn theorem_traces_have_original_crlf_offsets_and_keep_checked_declarations() {
    let base = engine();
    let source = "-- 𝛼\r\ntheorem traced (h : True) : True := by\r\n  trace_state\r\n  exact h\r\n";
    let result = run(&base, source);
    assert_eq!(texts(&result), ["h : True\n⊢ True"]);
    assert_eq!(result.traces[0].at.0, source.find("trace_state").unwrap());
    assert!(
        result
            .batch
            .engine
            .environment()
            .contains(&Name::from_components(["traced"]))
    );
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["traced"]))
    );
}

#[test]
fn attributed_and_noncomputable_definitions_keep_the_same_effects() {
    let source = "@[simp] theorem traced : True := by trace_state; constructor\nnoncomputable def value : Nat := by trace_state; exact 7";
    let base = engine();
    let observed = run(&base, source);
    let plain = run(&base, &source.replace("trace_state; ", ""));
    assert_eq!(texts(&observed), ["⊢ True", "⊢ Nat"]);
    assert_eq!(
        observed.batch.engine.logical_root(&KVMap::new()),
        plain.batch.engine.logical_root(&KVMap::new())
    );
}

#[test]
fn failed_later_source_returns_no_trace_batch_or_engine_successor() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    assert!(base.execute_source_commands_with_checks(
        b"theorem first : True := by trace_state; constructor\ntheorem bad : False := by trace_state; constructor",
        &KVMap::new(), EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))).is_err());
    assert_eq!(base.logical_root(&KVMap::new()), root);
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["first"]))
    );
    assert_eq!(
        texts(&run(&base, "example : True := by trace_state; constructor")),
        ["⊢ True"]
    );
}

#[test]
fn constructor_goals_keep_their_case_tags_and_focus_boundaries() {
    let result = run(
        &engine(),
        "example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by\n  constructor\n  trace_state\n  · trace_state; exact hp\n  · trace_state; exact hq",
    );
    let left = "case left\nP Q : Prop\nhp : P\nhq : Q\n⊢ P";
    let right = "case right\nP Q : Prop\nhp : P\nhq : Q\n⊢ Q";
    assert_eq!(
        texts(&result),
        [
            format!("{left}\n\n{right}"),
            left.to_owned(),
            right.to_owned()
        ]
    );
}

/// The pinned lean prints exactly these states. `apply` leaves the goal `?s a b` with
/// `?s := fun a b => a = b`, which `instantiateMVars` beta-reduces; its only unassigned
/// new goal inherits the untagged parent's tag, so no `case h`. Under the tagged `left`,
/// `appendParentTag` prefixes each unassigned goal, but reads the binder info by the
/// goal's position among them: `three`'s leading instance binder leaves `h` unprefixed.
#[test]
fn apply_goals_are_beta_reduced_and_tagged_as_the_pin_tags_them() {
    let base = engine();
    assert_eq!(
        texts(&run(
            &base,
            "inductive Rel (s : Nat → Nat → Prop) : Nat → Nat → Prop where\n  | intro {a b : Nat} : s a b → Rel s a b\n\nexample (y : Nat) : Rel (fun a b => a = b) y y := by\n  apply Rel.intro\n  trace_state\n  rfl\n"
        )),
        ["y : Nat\n⊢ y = y"]
    );
    let pair = "theorem two {p : Prop} (h : p) (k : p) : p ∧ p := ⟨h, k⟩\ntheorem three [Inhabited Nat] {p : Prop} (h : p) (k : p) : p ∧ p := ⟨h, k⟩\n";
    let goal = "example (y : Nat) : (y = y ∧ y = y) ∧ True := by\n  constructor\n  · apply NAME\n    trace_state\n    all_goals rfl\n  · exact True.intro\n";
    let state =
        |first: &str| format!("case {first}\ny : Nat\n⊢ y = y\n\ncase left.k\ny : Nat\n⊢ y = y");
    assert_eq!(
        texts(&run(
            &base,
            &format!("{pair}{}", goal.replace("NAME", "two"))
        )),
        [state("left.h")]
    );
    assert_eq!(
        texts(&run(
            &base,
            &format!("{pair}{}", goal.replace("NAME", "three"))
        )),
        [state("h")]
    );
}

#[test]
fn automatic_and_shadowed_introductions_have_distinct_readable_names() {
    let base = engine();
    assert_eq!(
        texts(&run(
            &base,
            "example : (x : Nat) -> x = x := by intro; trace_state; rfl"
        )),
        ["x✝ : Nat\n⊢ x✝ = x✝"]
    );
    assert_eq!(
        texts(&run(
            &base,
            "example (x : Nat) : (x : Nat) -> x = x := by intro x; trace_state; rfl"
        )),
        ["x✝ x : Nat\n⊢ x = x"]
    );
}

#[test]
fn entry_points_without_a_trace_output_channel_refuse_instead_of_dropping_it() {
    let base = engine();
    let source = b"theorem traceWithoutOwner : True := by trace_state; constructor";
    assert!(
        base.admit_source_declaration(
            source,
            &KVMap::new(),
            EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
        )
        .is_err()
    );
}

#[test]
fn literal_messages_share_order_and_backtracking_without_goal_inspection() {
    let base = engine();
    let source = "example (P : Prop) (h : P) : P := by\n  first | (trace \"first branch\"; fail) | exact h\n  trace \"after proof\"\n  trace_state\n";
    let result = run(&base, source);
    assert_eq!(texts(&result), ["first branch", "after proof", ""]);
    assert_eq!(
        result
            .traces
            .iter()
            .map(|t| t.is_goal_state)
            .collect::<Vec<_>>(),
        [false, false, true]
    );
    assert_eq!(result.traces[0].at.0, source.find("trace \"").unwrap());
    assert_eq!(
        result.batch.engine.logical_root(&KVMap::new()),
        base.logical_root(&KVMap::new())
    );
}

#[test]
fn trace_message_decoding_preserves_unicode_escapes_and_empty_messages() {
    let result = run(
        &engine(),
        r#"example : True := by
  trace "first\nsecond\t\"λ\"\\"
  trace ""
  constructor
"#,
    );
    assert_eq!(texts(&result), ["first\nsecond\t\"λ\"\\", ""]);
}

#[test]
fn literal_trace_refuses_terms_extra_tokens_and_missing_diagnostic_owners() {
    let base = engine();
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    assert!(
        base.admit_source_declaration(
            b"theorem bad : True := by trace \"visible\"; constructor",
            &KVMap::new(),
            limits,
        )
        .is_err()
    );
    for source in [
        "example : True := by trace; constructor",
        "example : True := by trace True; constructor",
        "example : True := by trace \"one\" \"two\"; constructor",
        "example : True := by trace (\"one\"); constructor",
    ] {
        assert!(
            base.execute_source_commands_with_checks(
                source.as_bytes(),
                &KVMap::new(),
                EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
            )
            .is_err(),
            "{source}"
        );
    }
    let fresh = run(&base, "example : True := by trace \"fresh\"; constructor");
    assert_eq!(texts(&fresh), ["fresh"]);
}

#[test]
fn pinned_trace_state_backtracking_fixture_matches_its_unchanged_expected_output() {
    // Unmodified tests/elab input and expected output from the Reference pin
    // in SUITE.lock. Neither is regenerated from the native implementation.
    let source = include_str!("fixtures/traceStateBacktracking.lean");
    let expected = include_str!("fixtures/traceStateBacktracking.lean.out.expected");
    let result = run(&engine(), source);
    let actual = result
        .traces
        .iter()
        .map(|row| format!("{}\n", row.message))
        .collect::<String>();
    assert_eq!(actual, expected);
}

/// `cases` and `induction` tag each branch with its minor premise (`appendTag`), inside `with`
/// alternatives too; `rcases` only where there is more than one constructor; `·` keeps the tag
/// it focuses and `constructor` extends it. Each expected text is the pinned v4.32.0's
/// `trace_state` output (2026-10-21).
#[test]
fn elimination_goals_carry_the_pins_case_tags() {
    let base = engine();
    for (source, expected) in [
        (
            "inductive N where\n  | z\n  | s (n : N)\n\nexample (n : N) : n = n := by\n  induction n with\n  | z => trace_state; rfl\n  | s m ih => trace_state; rfl\n",
            vec![
                "case z\n⊢ N.z = N.z",
                "case s\nm : N\nih : m = m\n⊢ m.s = m.s",
            ],
        ),
        (
            "example (p q : Prop) (h : p ∨ q) : q ∨ p := by\n  rcases h with hp | hq\n  trace_state\n  · exact Or.inr hp\n  · exact Or.inl hq\n",
            vec!["case inl\np q : Prop\nhp : p\n⊢ q ∨ p\n\ncase inr\np q : Prop\nhq : q\n⊢ q ∨ p"],
        ),
        (
            "example (p q : Prop) (h : p ∧ q) : q := by\n  rcases h with ⟨hp, hq⟩\n  trace_state\n  exact hq\n",
            vec!["p q : Prop\nhp : p\nhq : q\n⊢ q"],
        ),
        (
            "example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by\n  constructor\n  · exact hp\n  · constructor\n    trace_state\n    case left => exact hq\n    case right => exact hr\n",
            vec![
                "case right.left\np q r : Prop\nhp : p\nhq : q\nhr : r\n⊢ q\n\ncase right.right\np q r : Prop\nhp : p\nhq : q\nhr : r\n⊢ r",
            ],
        ),
    ] {
        assert_eq!(texts(&run(&base, source)), expected, "{source}");
    }
}

/// A field `cases`/`induction` leaves unnamed shows as its minor premise's binder made
/// inaccessible (`n✝`, `n_ih✝`, `left✝`), as the pin names it. Each expected text is the pinned
/// v4.32.0's `trace_state` output (2026-10-21).
#[test]
fn unnamed_elimination_fields_show_the_pins_inaccessible_names() {
    let base = engine();
    let types = "inductive N where\n  | z\n  | s (n : N)\n\ninductive T where\n  | leaf\n  | node (l r : T)\n\n";
    for (proof, expected) in [
        (
            "example (n : N) : n = n := by\n  induction n\n  trace_state\n  all_goals rfl\n",
            "case z\n⊢ N.z = N.z\n\ncase s\nn✝ : N\nn_ih✝ : n✝ = n✝\n⊢ n✝.s = n✝.s",
        ),
        (
            "example (n : N) : n = n := by\n  cases n\n  trace_state\n  all_goals rfl\n",
            "case z\n⊢ N.z = N.z\n\ncase s\nn✝ : N\n⊢ n✝.s = n✝.s",
        ),
        (
            "example (p q : Prop) (h : p ∧ q) : q := by\n  cases h\n  trace_state\n  assumption\n",
            "case intro\np q : Prop\nleft✝ : p\nright✝ : q\n⊢ q",
        ),
        (
            "example (t : T) : t = t := by\n  induction t\n  trace_state\n  all_goals rfl\n",
            "case leaf\n⊢ T.leaf = T.leaf\n\ncase node\nl✝ r✝ : T\nl_ih✝ : l✝ = l✝\nr_ih✝ : r✝ = r✝\n⊢ l✝.node r✝ = l✝.node r✝",
        ),
    ] {
        let source = format!("{types}{proof}");
        assert_eq!(texts(&run(&base, &source)), [expected], "{proof}");
    }
}

#[test]
fn observed_attributed_definition_and_example_preserve_auxiliary_declarations() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());

    // 1. Observed `example` combining `trace_state` with `as_aux_lemma`: must admit
    //    the auxiliary theorem in the scratch successor and leave base root untouched.
    let example = run(
        &base,
        "example (p : Prop) (h : p) : p := by\n  trace_state\n  as_aux_lemma => exact h\n",
    );
    assert_eq!(texts(&example), ["p : Prop\nh : p\n⊢ p"]);
    assert_eq!(example.batch.engine.logical_root(&KVMap::new()), root);
    assert_eq!(example.checks.len(), 1);

    // 2. Observed attributed definition (`@[simp]`, routed through
    //    `admit_observed_source_definition`) combining `trace_state` with `as_aux_lemma`:
    //    must admit the auxiliary lemma before checking the primary declaration instead
    //    of dropping `auxiliary_declarations`.
    let defn = run(
        &base,
        "@[simp] theorem obsAux (a : Nat) : a = a := by\n  trace_state\n  as_aux_lemma => rfl\n",
    );
    assert_eq!(texts(&defn), ["a : Nat\n⊢ a = a"]);
    assert!(
        defn.batch
            .engine
            .environment()
            .contains(&Name::from_components(["obsAux"]))
    );
    let added = defn
        .batch
        .engine
        .environment()
        .constants()
        .count()
        .saturating_sub(base.environment().constants().count());
    assert!(
        added >= 2,
        "expected auxiliary lemma + obsAux admitted into environment, got only {added} new constants"
    );
}
