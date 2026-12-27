//! Real parser, elaborator, kernel and independent-checker record construction.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, Outcome, SourceCheckLimits};

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn engine() -> Engine {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
}
fn check(engine: &Engine, source: &str) -> fln::SourceFileCheck {
    let result = engine.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    );
    assert!(
        matches!(result, Ok(Outcome::Complete(_))),
        "{source}\n{result:?}"
    );
    result.unwrap().into_complete().unwrap()
}
#[test]
fn named_fields_are_reordered_to_the_constructor_telescope() {
    check(
        &engine(),
        "structure Point where\n  x : Nat\n  y : Nat\ndef point : Point := { y := 9, x := 7 }\ntheorem x_ok : Point.x point = 7 := by rfl\ntheorem y_ok : Point.y point = 9 := by rfl",
    );
}
/// Fields may be separated by line breaks as well as commas, and a line break may trail the last
/// field before a `}` on its own line: the pin's empty separator, read as a `,`.
#[test]
fn line_breaks_separate_fields_as_commas_do() {
    check(
        &engine(),
        "structure Point where\n  x : Nat\n  y : Nat\ndef p : Point := {\n  x := 7,\n  y := 9\n}\ndef q : Point := { x := 1\n                   y := 2 }\ntheorem p_ok : Point.y p = 9 := by rfl\ntheorem q_ok : Point.y q = 2 := by rfl",
    );
}
#[test]
fn dependent_fields_see_actual_earlier_values_even_when_written_last() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    // The pin preserves wrapped.carrier during numeral instance synthesis.
    // Keep the original source as a refusal control beside its typed positive.
    let original = "structure Package where\n  carrier : Type\n  value : carrier\ndef wrapped : Package := { value := 23, carrier := Nat }\ntheorem value_ok : Package.value wrapped = 23 := by rfl";
    let Err(error) = base.check_source_files(
        &[original.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    ) else {
        panic!("accepted an unannotated dependent-field numeral");
    };
    assert_eq!(error.disposition(), ("elaboration", false, 1), "{error:?}");
    assert_eq!(base.logical_root(&KVMap::new()), root);
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["wrapped"]))
    );
    check(
        &base,
        "structure Package where\n  carrier : Type\n  value : carrier\ndef wrapped : Package := { value := 23, carrier := Nat }\ntheorem value_ok : Package.value wrapped = (23 : Nat) := by rfl",
    );
}
#[test]
fn nested_literals_and_method_lambdas_receive_expected_types() {
    check(
        &engine(),
        "structure Box (A : Type) where\n  value : A\n  transform (x : A) : A\nstructure Outer where\n  inner : Box Nat\ndef wrapped : Outer := { inner := { transform := fun x => x + 1, value := 4 } }\ntheorem value_ok : Box.transform (Outer.inner wrapped) (Box.value (Outer.inner wrapped)) = 5 := by rfl",
    );
}
#[test]
fn literals_construct_registered_class_dictionaries() {
    check(
        &engine(),
        "class Choice (A : Type) where\n  value : A\ninstance selected : Choice Nat := { value := 17 }\ndef answer : Nat := Choice.value\ntheorem answer_ok : answer = 17 := by rfl",
    );
}
#[test]
fn recursive_dictionaries_can_be_written_with_named_fields() {
    check(
        &engine(),
        "class Choice (A : Type) where\n  value : A\ninstance selected : Choice Nat := { value := 11 }\ninstance functions {A : Type} [Choice A] : Choice (Nat -> A) := { value := fun x => Choice.value }\ndef answer : Nat -> Nat -> Nat := Choice.value\ntheorem answer_ok : answer 2 3 = 11 := by rfl",
    );
}
#[test]
fn field_puns_resolve_locals_without_promoting_field_names_to_scope() {
    check(
        &engine(),
        "structure Point where\n  x : Nat\n  y : Nat\ndef point (x y : Nat) : Point := { y, x }\ntheorem point_ok : Point.x (point 4 5) = 4 := by rfl",
    );
}
#[test]
fn both_record_and_parenthesized_annotations_supply_the_expected_type() {
    check(
        &engine(),
        "structure Point where\n  x : Nat\ndef one := { x := 3 : Point }\ndef two := ({ x := 4 } : Point)\ntheorem one_ok : Point.x one = 3 := by rfl\ntheorem two_ok : Point.x two = 4 := by rfl",
    );
}
#[test]
fn literal_types_can_be_definitionally_equal_aliases() {
    check(
        &engine(),
        "structure Point where\n  x : Nat\ndef Alias := Point\ndef one : Alias := { x := 8 }\ntheorem one_ok : Point.x one = 8 := by rfl",
    );
}
#[test]
fn empty_and_trailing_comma_literals_have_exact_constructor_arity() {
    check(
        &engine(),
        "structure EmptyRecord\nstructure Point where\n  x : Nat\ndef empty : EmptyRecord := {}\ndef point : Point := { x := 8, }\ntheorem empty_ok : empty = EmptyRecord.mk := by rfl",
    );
}
/// Declarations under which `{}` has a second reading, `EmptyCollection.emptyCollection`.
const EMPTY_COLLECTION: &str = "universe u\nclass EmptyCollection (A : Type u) where\n  emptyCollection : A\ninductive Bag where\n  | nil : Bag\n  | cons (head : Nat) (tail : Bag) : Bag\ninstance bags : EmptyCollection Bag := { emptyCollection := Bag.nil }\nstructure Filled where\n  size : Nat := 3\nstructure Held where\n  bag : Bag\nstructure Bare where\n  bag : Bag\ninstance helds : EmptyCollection Held := { emptyCollection := Held.mk Bag.nil }\n";
fn refusal(base: &Engine, source: &str) -> String {
    let root = base.logical_root(&KVMap::new());
    let Err(error) = base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits()),
    ) else {
        panic!("accepted {source}");
    };
    assert_eq!(error.disposition(), ("elaboration", false, 1), "{error:?}");
    assert_eq!(base.logical_root(&KVMap::new()), root);
    error.to_string()
}
/// At the pin `{}` is a choice between the empty structure instance and `∅`. Whichever one
/// elaborates is the term, wherever the expected type becomes known.
#[test]
fn empty_braces_take_whichever_reading_elaborates() {
    let base = check(&engine(), EMPTY_COLLECTION).engine;
    for source in [
        // Only `∅`: the type is not a structure, or a field has no value.
        "def b : Bag := {}\ntheorem ok : b = Bag.nil := by rfl",
        "def h : Held := {}\ntheorem ok : h = Held.mk Bag.nil := by rfl",
        // Only the structure instance: there is no `EmptyCollection Filled`.
        "def f : Filled := {}\ntheorem ok : f.size = 3 := by rfl",
        // The type comes from a parameter, a field, or an ascription.
        "def keep (n : Nat) (b : Bag) : Bag := Bag.cons n b\ndef k : Bag := keep 4 {}\ntheorem ok : k = Bag.cons 4 Bag.nil := by rfl",
        "def n : Bare := { bag := {} }\ntheorem ok : n = Bare.mk Bag.nil := by rfl",
        "theorem ok : ({} : Bag) = Bag.nil := by rfl",
        "def l : Bag := let b : Bag := {}; Bag.cons 1 b\ntheorem ok : l = Bag.cons 1 Bag.nil := by rfl",
    ] {
        check(&base, source);
    }
}
/// Neither the first reading's failure nor the second's success may change what is proved.
#[test]
fn empty_braces_refuse_both_readings_neither_reading_and_false_statements() {
    let base = check(&engine(), EMPTY_COLLECTION).engine;
    let both = check(
        &base,
        "instance filled : EmptyCollection Filled := { emptyCollection := Filled.mk 9 }",
    )
    .engine;
    let text = refusal(&both, "def f : Filled := {}");
    assert!(text.contains("Ambiguous term"), "{text}");
    let text = refusal(&base, "def b : Bare := {}");
    assert!(text.contains("overloaded, errors"), "{text}");
    assert!(text.contains("missing record field bag"), "{text}");
    refusal(
        &base,
        "theorem no : ({} : Bag) = Bag.cons 1 Bag.nil := by rfl",
    );
    // A written field, however wrong, is no longer `{}`.
    let text = refusal(&base, "def h : Held := { bag := 4 }");
    assert!(!text.contains("overloaded, errors"), "{text}");
    let text = refusal(&base, "def h : Held := { size := 4 }");
    assert!(!text.contains("overloaded, errors"), "{text}");
}
/// Running out of budget in one reading says nothing about it, so the other is not taken.
#[test]
fn a_budget_stop_in_empty_braces_is_not_a_failed_reading() {
    let base = check(&engine(), EMPTY_COLLECTION).engine;
    let mut limited = limits();
    limited.kernel = limited.kernel.narrowed(0, limited.kernel.depth);
    for source in [
        "def f : Filled := {}",
        "def h : Held := {}",
        "def b : Bag := {}",
    ] {
        let root = base.logical_root(&KVMap::new());
        let result = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limited),
        );
        assert!(
            matches!(result, Ok(Outcome::Inconclusive(_))),
            "{source}: {result:?}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        check(&base, source);
    }
}
#[test]
fn incomplete_unknown_duplicate_and_wrong_typed_fields_cannot_publish() {
    let base = check(&engine(), "structure Point where\n  x : Nat\n  y : Nat").engine;
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def bad : Point := { x := 1 }",
        "def bad : Point := { x := 1, y := 2, z := 3 }",
        "def bad : Point := { x := 1, y := 2, x := 3 }",
        "def bad : Point := { x := 1, y := Type }",
        "def bad := { x := 1, y := 2 }",
        "def bad : Point := { x := _, y := 2 }",
        "def bad : Point := { x := 1, y := x }",
        "def bad : Nat := { x := 1 }",
        "def bad : Point := { x := 1, y := 2 : Nat }",
    ] {
        assert!(
            !matches!(
                base.check_source_files(
                    &[source.as_bytes()],
                    &KVMap::new(),
                    SourceCheckLimits::new(limits())
                ),
                Ok(Outcome::Complete(_))
            ),
            "accepted {source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(!base.environment().contains(&Name::from_components(["bad"])));
    }
    check(&base, "def recovered : Point := { x := 1, y := 2 }");
}
#[test]
fn dependent_wrong_type_is_vetoed_instead_of_retyping_the_field() {
    let base = check(
        &engine(),
        "structure Package where\n  carrier : Type\n  value : carrier",
    )
    .engine;
    let source = b"def bad : Package := { carrier := Nat, value := \"text\" }";
    assert!(!matches!(
        base.check_source_files(&[source], &KVMap::new(), SourceCheckLimits::new(limits())),
        Ok(Outcome::Complete(_))
    ));
}
#[test]
fn resource_nonanswers_are_preserved_for_literal_declarations() {
    use fln_elab::constraint::unify::UnificationError;
    use fln_elab::source::SourceInferenceError;

    let base = check(&engine(), "structure Point where\n  x : Nat").engine;
    // Alpha-equivalent types need no conversion query, and neither does a value whose type is
    // the one its hole asks for: the numeral reaches K1 at admission only.
    let literal = b"def p : Point := { x := 1 }";
    let mut limited = limits();
    limited.kernel = limited.kernel.narrowed(0, limited.kernel.depth);
    let parsed = fln_parse::parse_definition(literal).unwrap();
    fln_elab::elaborate_definition_in_with_budget(
        parsed.syntax(),
        base.environment(),
        limited.kernel,
    )
    .expect("the literal elaborates without a question to K1");
    let result = base.admit_source_declaration(literal, &KVMap::new(), limited);
    assert!(matches!(result, Ok(Outcome::Inconclusive(_))), "{result:?}");
    // The universe of `ite` is still open when its value is assigned, so K1 is asked then. A
    // field with a reducible alias needs conversion. Preserve the exact nonanswer from each
    // path at admission.
    let assigned = b"def choice : Point := { x := if 1 = 1 then 1 else 2 }";
    check_literal_stop(&base, assigned, |error| match error {
        SourceInferenceError::Unification(error) => match *error {
            UnificationError::AssignmentCheck { outcome, .. } => *outcome,
            other => panic!("expected K1 assignment check: {other:?}"),
        },
        other => panic!("expected assignment: {other:?}"),
    });
    check(
        &base,
        "def p : Point := { x := 1 }\ntheorem recovered : p.x = 1 := by rfl",
    );
    let base = check(&base, "abbrev Coord := Nat").engine;
    let converted = "def q : Point := { x := (Nat.zero : Coord) }";
    check_literal_stop(&base, converted.as_bytes(), |error| match error {
        SourceInferenceError::TypeObligation(outcome) => *outcome,
        other => panic!("expected K1 conversion: {other:?}"),
    });
    check(&base, converted);
}

fn check_literal_stop(
    base: &Engine,
    source: &[u8],
    extract: impl FnOnce(
        fln_elab::source::SourceInferenceError,
    ) -> Outcome<fln_kernel::verdict::Verdict>,
) {
    let root = base.logical_root(&KVMap::new());
    let mut limited = limits();
    limited.kernel = limited.kernel.narrowed(0, limited.kernel.depth);
    let parsed = fln_parse::parse_definition(source).unwrap();
    let raw = fln_elab::elaborate_definition_in_with_budget(
        parsed.syntax(),
        base.environment(),
        limited.kernel,
    )
    .unwrap_err();
    let fln_elab::NatDefinitionElabError::Inference(error) = raw else {
        panic!("expected inference to reach K1: {raw:?}");
    };
    let outcome = extract(error);
    let Outcome::Inconclusive(expected) = outcome else {
        panic!("expected a kernel resource stop: {outcome:?}");
    };
    assert!(matches!(
        &expected.cause,
        fln_core::outcome::InconclusiveCause::ResourceExhausted { usage }
            if usage.reason == fln_core::diag::ResourceReason::ExecutionSteps
                && usage.allowed == 0 && usage.observed == 1
    ));
    let result = base.admit_source_declaration(source, &KVMap::new(), limited);
    let Ok(Outcome::Inconclusive(actual)) = result else {
        panic!("expected facade nonanswer: {result:?}");
    };
    assert_eq!(actual, expected);
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn public_source_entry_points_agree_on_kernel_budget_stops_and_retry() {
    use fln::source_check::modules::SourceModuleCheckLimits;
    use fln::{EngineExecutionLimits, SourceModuleInput};
    use fln_core::outcome::InconclusiveCause;

    fn erase<T, E: std::fmt::Debug>(result: Result<Outcome<T>, E>) -> Result<Outcome<()>, String> {
        result
            .map(|outcome| outcome.map_complete(|_| ()))
            .map_err(|error| format!("{error:?}"))
    }
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let module = Name::from_components(["Main"]);
    let definition = b"def value : Nat := 1";
    let modules = [SourceModuleInput {
        name: &module,
        source: definition,
    }];
    let terminal = b"#check (1 : Nat)";
    let terminal_modules = [SourceModuleInput {
        name: &module,
        source: terminal,
    }];
    for stopped in [true, false] {
        let mut admission = limits();
        if stopped {
            admission.kernel = admission.kernel.narrowed(0, admission.kernel.depth);
        }
        let execution = EngineExecutionLimits::new(admission.kernel);
        let source_limits = SourceCheckLimits::new(admission);
        let results = [
            (
                "declaration",
                erase(base.admit_source_declaration(definition, &options, admission)),
            ),
            (
                "command",
                erase(base.admit_source_command(definition, &options, admission)),
            ),
            (
                "files",
                erase(base.check_source_files(&[definition], &options, source_limits)),
            ),
            (
                "check",
                erase(base.check_source_command(terminal, &options, admission)),
            ),
            (
                "execute definition",
                erase(base.execute_source_definition(definition, &options, execution)),
            ),
            (
                "execute definitions",
                erase(base.execute_source_definitions(&[definition], &options, execution)),
            ),
            (
                "execute nat",
                erase(base.execute_nat_definition(definition, &options, execution)),
            ),
            (
                "execute nats",
                erase(base.execute_nat_definitions(&[definition], &options, execution)),
            ),
            (
                "mixed stream",
                erase(base.execute_source_commands_with_checks(
                    b"#eval (1 : Nat)",
                    &options,
                    execution,
                )),
            ),
            (
                "terminal",
                erase(base.check_terminal_source_command(terminal, &options, execution)),
            ),
            (
                "execute modules",
                erase(base.execute_source_modules(&modules, &module, &options, execution)),
            ),
            (
                "terminal modules",
                erase(base.check_terminal_source_modules(
                    &terminal_modules,
                    &module,
                    &options,
                    execution,
                )),
            ),
            (
                "mixed modules",
                erase(base.execute_source_modules_with_entry_checks(
                    &terminal_modules,
                    &module,
                    &options,
                    execution,
                )),
            ),
            (
                "check modules",
                erase(base.check_source_modules(
                    &modules,
                    &module,
                    &options,
                    SourceModuleCheckLimits::new(source_limits),
                )),
            ),
        ];
        for (route, result) in results {
            if stopped {
                let Ok(Outcome::Inconclusive(reason)) = result else {
                    panic!("{route} lost the kernel nonanswer: {result:?}");
                };
                let InconclusiveCause::ResourceExhausted { usage } = reason.cause else {
                    panic!("{route} changed the cause: {reason:?}");
                };
                assert_eq!(usage.allowed, 0, "{route}");
                assert!(usage.observed > usage.allowed, "{route}");
            } else {
                assert!(
                    matches!(result, Ok(Outcome::Complete(()))),
                    "{route}: {result:?}"
                );
            }
        }
        assert_eq!(base.logical_root(&options), root);
        assert!(
            !base
                .environment()
                .contains(&Name::from_components(["value"]))
        );
    }
    // Semantic errors keep their error channel after an exhausted attempt.
    assert!(
        base.admit_source_declaration(b"def wrong : Nat := true", &options, limits())
            .is_err()
    );
    assert!(
        base.check_source_command(b"#check missing", &options, limits())
            .is_err()
    );
}

#[test]
fn scoped_records_inductives_variables_and_inspection_keep_kernel_nonanswers() {
    use fln::SourceModuleInput;
    use fln::source_check::inspect::ObservationKind;
    use fln::source_check::modules::{
        SourceModuleCacheLimits, SourceModuleCheckLimits, SourceModuleSession,
    };
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let module = Name::from_components(["Main"]);
    let mut limited = limits();
    limited.kernel = limited.kernel.narrowed(0, limited.kernel.depth);
    for source in [
        "structure Cell where\n value : Nat := 1",
        "inductive Cell where | mk (value : Nat)",
        "mutual\n inductive Cell where | mk (value : Nat)\nend",
        "mutual\n inductive Cell where | mk (value : Nat)\n inductive Other where | mk (value : Nat)\nend",
        "example : 1 = 1 := by rfl",
        "namespace Here\ndef value : Nat := 1\nend Here",
        "section\nvariable (n : Nat)\ndef value : Nat := n\nend",
    ] {
        let result = base.check_source_files(
            &[source.as_bytes()],
            &options,
            SourceCheckLimits::new(limited),
        );
        assert!(
            matches!(result, Ok(Outcome::Inconclusive(_))),
            "{source}: {result:?}"
        );
        check(&base, source);
        assert_eq!(base.logical_root(&options), root);
    }
    let source = b"theorem pending (P : Prop) (h : P) : P := by exact h";
    for admission in [limited, limits()] {
        let mut session = SourceModuleSession::new(
            base.clone(),
            options.clone(),
            SourceModuleCheckLimits::new(SourceCheckLimits::new(admission)),
            SourceModuleCacheLimits::default(),
        );
        let result = session.inspect(
            &[SourceModuleInput {
                name: &module,
                source,
            }],
            &module,
            source.len(),
            ObservationKind::Goals,
        );
        if admission.kernel == limited.kernel {
            match result {
                Ok(Outcome::Inconclusive(_)) => {}
                Ok(Outcome::Complete(_)) => panic!("inspection bypassed the kernel budget"),
                other => panic!("inspection lost its kernel nonanswer: {other:?}"),
            }
        } else {
            let complete = result.unwrap().into_complete().unwrap();
            assert!(complete.observation.is_some());
            assert!(
                !complete
                    .prefix
                    .checked
                    .checked
                    .engine
                    .environment()
                    .contains(&Name::from_components(["pending"]))
            );
        }
    }
    assert_eq!(base.logical_root(&options), root);
}

#[test]
fn proof_fields_use_the_ordinary_tactic_and_kernel_path() {
    check(
        &engine(),
        "structure Witness where\n  value : Nat\n  equal : value = 7\ndef witness : Witness := { equal := by rfl, value := 7 }\ntheorem value_ok : Witness.value witness = 7 := by rfl",
    );
}

#[test]
fn named_field_access_carries_receiver_and_dependent_field_types() {
    check(
        &engine(),
        "structure Package where\n  carrier : Type\n  value : carrier\ndef packed : Package := { carrier := Nat, value := 23 }\ndef read (p : Package) : p.carrier := p.value\ntheorem value_ok : packed.value = (23 : Nat) := by rfl\ntheorem read_ok : read packed = (23 : Nat) := by rfl",
    );
}
#[test]
fn postfix_field_access_handles_parenthesized_terms_and_nested_paths() {
    check(
        &engine(),
        "structure Point where\n  x : Nat\nstructure Outer where\n  point : Point\ndef make (n : Nat) : Outer := { point := { x := n } }\ntheorem nested : (make 7).point.x = 7 := by rfl\ntheorem literal : ({ x := 8 } : Point).x = 8 := by rfl",
    );
}
#[test]
fn field_methods_stay_functions_and_preserve_application_precedence() {
    check(
        &engine(),
        "structure Box (A : Type) where\n  value : A\n  transform (x : A) : A\ndef box : Box Nat := { value := 4, transform := fun x => x + 1 }\ndef add (a b : Nat) : Nat := a + b\ntheorem method : box.transform box.value = 5 := by rfl\ntheorem precedence : add 2 (box).value = 6 := by rfl",
    );
}
#[test]
fn inherited_methods_follow_resolution_order_and_project_the_selected_receiver() {
    // East precedes the shared Root in the resolution order, even though
    // West is the first parent. Both.toEast is a computed parent view.
    let checked = check(
        &engine(),
        r#"structure Root (α : Type) where
  x : α
structure West extends Root Nat where
  y : Nat
structure East extends Root Nat where
  z : Nat
structure Both extends West, East
def Root.read {α : Type} (r : Root α) : α := r.x
def Root.deep {α : Type} (r : Root α) : α := r.x
def Root.choose (r : Root Nat) : Nat := r.x
def East.choose (r : East) : Nat := r.z
def West.first (r : West) : Nat := r.y
def East.first (r : East) : Nat := r.z
def Both.read (r : Both) : Nat := r.z
theorem viaParent (v : West) : v.read = v.x := by rfl
theorem viaSibling (v : Both) : v.choose = v.z := by rfl
theorem earlier (v : Both) : v.first = v.y := by rfl
theorem localWins (v : Both) : v.read = v.z := by rfl
theorem viaGrandparent (v : Both) : v.deep = v.x := by rfl
def Both.choose (n : Nat) : Nat := n"#,
    );
    // Finding a child declaration ends lookup, even when its receiver is
    // unusable. Retrying East.choose here would turn this into a valid term.
    let e = checked.engine;
    let root = e.logical_root(&KVMap::new());
    assert!(
        e.check_source_files(
            &[b"def bad (v : Both) : Nat := v.choose"],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .is_err()
    );
    assert_eq!(e.logical_root(&KVMap::new()), root);
}

#[test]
fn explicit_class_receiver_is_not_replaced_by_an_ambient_instance() {
    check(
        &engine(),
        "class Choice (A : Type) where\n  value : A\ninstance selected : Choice Nat := { value := 11 }\ndef different : Choice Nat := { value := 7 }\ntheorem receiver : different.value = 7 := by rfl\ntheorem parenthesized : (different).value = 7 := by rfl\ntheorem global : Choice.value = 11 := by rfl",
    );
}
#[test]
fn exact_qualified_names_and_escaped_components_keep_their_identity() {
    check(
        &engine(),
        "structure Point where\n  x : Nat\ndef point : Point := { x := 4 }\ndef point.x : Nat := 99\ndef «point.x» : Nat := 77\ntheorem exact_global : point.x = 99 := by rfl\ntheorem explicit_projection : (point).x = 4 := by rfl\ntheorem escaped : «point.x» = 77 := by rfl\ndef local_name (point.x : Nat) : Nat := point.x\ntheorem exact_local : local_name 3 = 3 := by rfl",
    );
}
#[test]
fn methods_require_a_receiver_parameter_and_unknown_fields_are_refused() {
    let e = check(&engine(), "structure Point where\n  x : Nat\ndef Point.notAField (p : Point) : Nat := 7\ndef Point.wrongReceiver (n : Nat) : Nat := n\ndef point : Point := { x := 2 }\ntheorem method : point.notAField = 7 := by rfl").engine;
    let root = e.environment().logical_root(&KVMap::new());
    for text in [
        "def bad : Nat := point.missing",
        "def bad : Nat := point.wrongReceiver",
        "def bad : Nat := (1).x",
        "def bad : Nat := (point) .x",
        "def bad : Nat := (point). x",
    ] {
        assert!(
            e.check_source_files(
                &[text.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits())
            )
            .is_err(),
            "{text}"
        );
        assert_eq!(e.environment().logical_root(&KVMap::new()), root);
    }
}

#[test]
fn expression_ascriptions_cannot_disappear_before_checking() {
    let e = engine();
    let root = e.logical_root(&KVMap::new());
    let run = |source: &str| {
        e.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
    };
    // The pin refuses each while elaborating (no `OfNat String 1`); each twin
    // differs only in the ascribed term and must check.
    for (text, twin) in [
        (
            "def bad : Nat := (1 : String)",
            "def bad : Nat := (1 : Nat)",
        ),
        (
            "def bad : Nat := let x := (1 : String); 0",
            "def bad : Nat := let x := \"one\"; 0",
        ),
        (
            "def ignored (x : String) : Nat := 0\ndef bad : Nat := ignored (1 : String)",
            "def ignored (x : String) : Nat := 0\ndef bad : Nat := ignored \"one\"",
        ),
        (
            "def bad : Nat := ((fun x => x) : String -> String) 1",
            "def bad : Nat := ((fun x => x) : Nat -> Nat) 1",
        ),
    ] {
        let refusal = run(text).expect_err("a false source ascription must be refused");
        assert_eq!(
            refusal.disposition(),
            ("elaboration", false, 1),
            "{text}: {refusal:?}"
        );
        assert_eq!(e.logical_root(&KVMap::new()), root);
        assert!(matches!(run(twin), Ok(Outcome::Complete(_))), "{twin}");
    }
}

#[test]
fn field_receiver_explicit_projection_is_a_working_control() {
    check(
        &engine(),
        "structure Point where\n  x : Nat\n\
         def point [Inhabited Nat] : Point := { x := default }\n\
         theorem read : Point.x point = 0 := by rfl",
    );
}

#[test]
fn field_receivers_insert_instances_and_preserve_ambient_selection() {
    let base = check(
        &engine(),
        "structure Point where\n  x : Nat\n\
         def point [Inhabited Nat] : Point := { x := default }",
    )
    .engine;
    for receiver in ["point.x", "(point).x"] {
        check(
            &base,
            &format!(
                "theorem global : {receiver} = 0 := by rfl\n\
                 theorem loc (i : Inhabited Nat) : {receiver} = default := by rfl"
            ),
        );
    }
}

#[test]
fn field_receiver_implicit_parameters_follow_the_expected_field_type() {
    let base = check(
        &engine(),
        "structure Box (A : Type) where\n  value : A\n\
         def box {A : Type} [Inhabited A] : Box A := { value := default }",
    )
    .engine;
    for receiver in ["box.value", "(box).value"] {
        check(
            &base,
            &format!("def chosen : Nat := {receiver}\ntheorem result : chosen = 0 := by rfl"),
        );
    }
}

#[test]
fn field_receiver_dictionaries_can_determine_the_record_type() {
    let base = check(
        &engine(),
        "structure Point where\n  x : Nat\n\
         class Factory where\n  carrier : Type\n  produce : carrier\n\
         instance pointFactory : Factory := { carrier := Point, produce := { x := 7 } }\n\
         def make [f : Factory] : f.carrier := f.produce",
    )
    .engine;
    for receiver in ["make.x", "(make).x", "Point.x make"] {
        check(&base, &format!("theorem result : {receiver} = 7 := by rfl"));
    }
}

#[test]
fn field_receiver_insertion_preserves_the_explicit_class_value() {
    check(
        &engine(),
        "class Choice (A : Type) where\n  value : A\n\
         instance selected : Choice Nat := { value := 11 }\n\
         def factory [Inhabited Nat] : Choice Nat := { value := default }\n\
         theorem dotted : factory.value = 0 := by rfl\n\
         theorem postfixLemma : (factory).value = 0 := by rfl\n\
         theorem global : Choice.value = 11 := by rfl",
    );
}

#[test]
fn field_receivers_refuse_missing_instances_and_unapplied_parameters_atomically() {
    let base = check(
        &engine(),
        "structure Point where\n  x : Nat\n\
         def point [Inhabited Nat] : Point := { x := default }\n\
         structure Box (A : Type) where\n  value : A\n\
         def box {A : Type} [Inhabited A] : Box A := { value := default }\n\
         def strict ⦃A : Type⦄ [Inhabited A] : Box A := { value := default }\n\
         def takes (x : Nat) : Point := { x }",
    )
    .engine;
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def bad (A : Type) : A := box.value",
        "def bad : Nat := strict.value",
        "def bad : Nat := (strict).value",
        "def bad : Nat := takes.x",
        "def bad : Nat := point.missing",
        "theorem bad (i : Inhabited Nat) : point.x = 0 := by rfl",
    ] {
        let error = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .unwrap_err();
        assert_eq!(error.disposition().2, 1, "{source}: {error:?}");
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(!base.environment().contains(&Name::from_components(["bad"])));
    }
    check(&base, "theorem recovery : point.x = 0 := by rfl");
}

fn type_factory() -> Engine {
    check(
        &engine(),
        "class Factory where\n  carrier : Type\n  produce : carrier\n\
         instance natFactory : Factory := { carrier := Nat, produce := 7 }",
    )
    .engine
}

#[test]
fn type_positions_insert_class_receivers_in_result_arrow_let_and_ascription() {
    let base = type_factory();
    for (declaration, result) in [
        (
            "def answer : Factory.carrier := Factory.produce",
            "answer = (7 : Nat)",
        ),
        (
            "def answer : Factory.carrier -> Nat := fun x => x",
            "answer (7 : Nat) = 7",
        ),
        (
            "def answer : Nat -> Factory.carrier := fun x => x",
            "answer 7 = (7 : Nat)",
        ),
        (
            "def answer : Nat := let x : Factory.carrier := Factory.produce; x",
            "answer = 7",
        ),
        (
            "def answer : Nat := (Factory.produce : Factory.carrier)",
            "answer = 7",
        ),
        (
            "structure Wrapped where\n  value : Factory.carrier\ndef answer : Wrapped := { value := (7 : Nat) }",
            "answer.value = (7 : Nat)",
        ),
    ] {
        check(
            &base,
            &format!("{declaration}\ntheorem result : {result} := by rfl"),
        );
    }
}

#[test]
fn type_positions_keep_anonymous_named_and_ordinary_local_dictionaries() {
    check(
        &type_factory(),
        "def make [Factory] : Factory.carrier := Factory.produce\n\
         def keep [Factory] (x : Factory.carrier) : Factory.carrier := x\n\
         def localValue (f : Factory) : f.carrier := (Factory.produce : Factory.carrier)\n\
         theorem global : make = (7 : Nat) := by rfl\n\
         theorem kept : keep (9 : Nat) = (9 : Nat) := by rfl\n\
         theorem selected : localValue ({ carrier := Nat, produce := 9 }) = (9 : Nat) := by rfl",
    );
}

#[test]
fn type_positions_resolve_explicit_record_annotations_before_field_elaboration() {
    check(
        &engine(),
        "structure Point where\n  x : Nat\n\
         class Factory where\n  carrier : Type\n  produce : carrier\n\
         instance pointFactory : Factory := { carrier := Point, produce := { x := 7 } }\n\
         def one := { x := 3 : Factory.carrier }\n\
         def two := ({ x := 4 } : Factory.carrier)\n\
         def make [Factory] : Factory.carrier := Factory.produce\n\
         theorem one_ok : one.x = 3 := by rfl\n\
         theorem two_ok : two.x = 4 := by rfl\n\
         theorem made : make.x = 7 := by rfl",
    );
}

#[test]
fn type_positions_allow_later_header_constraints_before_resolving_instances() {
    check(
        &engine(),
        "def inferred {A : Type} [Inhabited A] : Type := A\n\
         def keep (x : inferred) (h : x = (0 : Nat)) : Nat := x\n\
         theorem result : keep (0 : Nat) (by rfl) = 0 := by rfl",
    );
}

#[test]
fn class_projections_reduce_inline_and_registered_dictionaries_in_instance_comparison() {
    // The pin's unfoldProjInst? opens the class projection at default
    // transparency only when the dictionary projects at instances transparency.
    // Local candidates reach comparison without the discrimination tree's
    // separate reducible-transparency filter. Keep that distinction explicit.
    check(
        &engine(),
        "class Index where\n  value : Nat\n\
         class Select (n : Nat) where\n  value : Nat\n\
         def inline [Select (@Index.value { value := 7 })] : Nat := Select.value 7\n\
         def inlineAnswer : Nat := @inline { value := 19 }\n\
         theorem inline_computes : inlineAnswer = 19 := by rfl\n\
         def localLet [Select (let d : Index := { value := 7 }; Index.value)] : Nat := Select.value 7\n\
         def letAnswer : Nat := @localLet { value := 23 }\n\
         theorem let_computes : letAnswer = 23 := by rfl\n\
         instance natural : Index := { value := 7 }\n\
         def selected [Select Index.value] : Nat := Select.value 7\n\
         def selectedAnswer : Nat := @selected { value := 29 }\n\
         theorem selected_computes : selectedAnswer = 29 := by rfl\n\
         class Family (A : Type) where\n  index : A -> Nat\n\
         def applied [Select (@Family.index Nat { index := fun n => n } 7)] : Nat := Select.value 7\n\
         def appliedAnswer : Nat := @applied { value := 31 }\n\
         theorem applied_computes : appliedAnswer = 31 := by rfl",
    );
}

#[test]
fn class_projection_instance_reduction_preserves_neutral_and_opaque_dictionaries() {
    let base = check(
        &engine(),
        "class Factory where\n  carrier : Type\n  produce : carrier\n\
         def named : Factory := { carrier := Nat, produce := 7 }\n\
         def keep (x : @Factory.carrier named) : Nat := x",
    )
    .engine;
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def bad : @Factory.carrier named := 8",
        "theorem bad : keep 8 = 8 := by rfl",
        "def bad [Factory] : Factory.carrier := 8",
        "def bad : Nat := have d : Factory := { carrier := Nat, produce := 7 }; (8 : Factory.carrier)",
        "def bad : Nat := let d : Factory := { carrier := Nat, produce := 7 }; (true : Factory.carrier)",
        "def bad : Factory.carrier := 8",
    ] {
        let Err(error) = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        ) else {
            panic!("accepted {source}");
        };
        assert_eq!(
            error.disposition(),
            ("elaboration", false, 1),
            "{source}: {error:?}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(!base.environment().contains(&Name::from_components(["bad"])));
    }
    check(&base, "theorem typed : keep (8 : Nat) = 8 := by rfl");
}

#[test]
fn type_positions_preserve_parenthesized_local_scope_without_leaking_dictionaries() {
    let base = check(
        &engine(),
        "class Factory where\n  carrier : Type\n  produce : carrier",
    )
    .engine;
    let root = base.logical_root(&KVMap::new());
    // Parenthesized locals are now real source terms. Their dictionaries may
    // determine the annotation, but must leave scope before later annotations
    // or the body. Do not retain the old parser-refusal expectation as a gate.
    // A bare `8` at `let d : Factory := …; Factory.carrier` has no `OfNat` instance at
    // the pin ("failed to synthesize", 5:26), the typed numeral checks (2026-10-11). The pin
    // also refuses `def recursiveType (x : (let rec ty …; ty 2)) : Nat := x` ("Type
    // mismatch": a `let rec` stays opaque until its definition is complete).
    // `source_local_recursion` exercises that distinct delayed-closure boundary.
    let nested = check(
        &base,
        "def nested (x : (let d : Factory := { carrier := Nat, produce := 7 }; Factory.carrier)) : Nat := x\n\
         theorem computes : nested (8 : Nat) = 8 := by rfl",
    );
    let signature = &nested
        .engine
        .environment()
        .find(&Name::from_components(["nested"]))
        .unwrap()
        .constant_val()
        .type_;
    let fln::ExprNode::ForallE { binder_type, .. } = signature.node() else {
        panic!("nested must retain its parameter");
    };
    assert!(
        matches!(
            binder_type.node(),
            fln::ExprNode::LetE { non_dep: true, .. }
        ),
        "published Factory type must preserve the pin's opaque have: {binder_type:?}"
    );
    // Concrete type aliases still compute, and an unused have is discarded.
    // An opaque used Factory dictionary must not make all let-headed inputs
    // fail, or make a later explicit numeral change an earlier inference.
    check(
        &base,
        "def alias : (let A : Type := Nat; A) := 8\n\
         theorem alias_ok : alias = 8 := by rfl\n\
         def unused : (have A : Type := Nat; Nat) := 8\n\
         theorem unused_ok : unused = 8 := by rfl",
    );
    // A real instance for that folded projection must remain eligible. The
    // bare numeral fails only while its actual carrier has no such provider.
    check(
        &nested.engine,
        "instance dictionaryNumeral : OfNat (let d : Factory := { carrier := Nat, produce := 7 }; Factory.carrier) 8 where\n\
           ofNat := (8 : Nat)\n\
         theorem selectedCarrier : nested 8 = (8 : Nat) := by rfl",
    );
    assert!(
        base.check_source_files(
            &["def nested (x : (let d : Factory := { carrier := Nat, produce := 7 }; Factory.carrier)) : Nat := x\ntheorem computes : nested 8 = 8 := by rfl".as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits())
        )
        .is_err()
    );
    for source in [
        "def bad (x : (let d : Factory := { carrier := Nat, produce := 7 }; Factory.carrier)) : Factory.carrier := x",
        "def bad (x : (let d : Factory := { carrier := Nat, produce := 7 }; Factory.carrier)) : Nat := d.produce",
        "def bad (x : (let d : Factory := { carrier := Nat, produce := true }; Factory.carrier)) : Nat := x",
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
    assert_eq!(base.logical_root(&KVMap::new()), root);
    assert!(!base.environment().contains(&Name::from_components(["bad"])));
    check(
        &base,
        "def carrier : Type := let d : Factory := { carrier := Nat, produce := 7 }; Factory.carrier\n\
         def keep (x : carrier) : Nat := x\n\
         theorem result : keep (8 : Nat) = 8 := by rfl",
    );
}

#[test]
fn type_positions_preserve_pending_outer_and_nested_annotation_inference() {
    check(
        &engine(),
        "def choose {A : Type} [Inhabited A] (x : A) : A := default\n\
         def inferred {A : Type} [Inhabited A] : Type := A\n\
         def family {A : Type} : Type := A\n\
         instance functionDefault {A : Type} [Inhabited A] : Inhabited (Nat -> A) := Inhabited.mk (fun x => default)\n\
         def ascribed : Nat := choose (0 : Nat)\n\
         def nested : Nat := ((0 : Nat) : inferred)\n\
         def identity : Nat -> Nat := ((fun n => n) : inferred)\n\
         def localValue (n : Nat) : Nat := let x : inferred := n; x\n\
         def ordinary (x : family) := (x : Nat)\n\
         theorem ascribed_ok : ascribed = 0 := by rfl\n\
         theorem nested_ok : nested = 0 := by rfl\n\
         theorem identity_ok : identity 7 = 7 := by rfl\n\
         theorem local_ok : localValue 9 = 9 := by rfl\n\
         theorem ordinary_ok : ordinary (8 : Nat) = (8 : Nat) := by rfl",
    );
}

#[test]
fn type_positions_refuse_unresolved_headers_and_unapplied_types_atomically() {
    let base = check(
        &engine(),
        "class Missing where\n  carrier : Type\n\
         class Witness (A : Type) where\n  value : A\n\
         def carrier {A : Type} [Witness A] : Type := A\n\
         def inferred {A : Type} [Inhabited A] : Type := A\n\
         def family {A : Type} : Type := A\n\
         def strict ⦃A : Type⦄ : Type := A\n\
         def explicit (A : Type) : Type := A\n\
         def hidden {A : Type} : Type := Nat\n\
         instance functionDefault {A : Type} [Inhabited A] : Inhabited (Nat -> A) := Inhabited.mk (fun x => default)",
    )
    .engine;
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def bad (n : Nat) : inferred := n",
        "def bad (n : Nat) : family := n",
        "def bad : hidden := 0",
        "def bad (x : inferred) := (x : Nat)",
        "def bad (x : carrier) [Witness Nat] (h : x = (0 : Nat)) : Nat := x",
        "def bad : Missing.carrier := 0",
        "def bad : strict := 0",
        "def bad : explicit := 0",
        "def bad : 7 := 0",
        "def bad : Nat := (7 : Missing)",
        "def bad : Nat := ((fun n => n) : inferred)",
        "def bad : Nat := ((fun n => n) : Nat)",
        "def identity : Nat -> Nat := ((fun n => n) : inferred)\ntheorem bad : identity 7 = 8 := by rfl",
    ] {
        let error = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits()),
            )
            .unwrap_err();
        assert_eq!(error.disposition().2, 1, "{source}: {error:?}");
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(!base.environment().contains(&Name::from_components(["bad"])));
    }
    check(&base, "theorem recovered : 0 = 0 := by rfl");
}

#[test]
fn type_positions_preserve_named_class_inputs_through_ascriptions() {
    let base = check(
        &engine(),
        "class Choice (A : Type) where\n  value : A\n\
         def Alias : Type := Nat\n\
         instance natChoice : Choice Nat := { value := 0 }\n\
         instance aliasChoice : Choice Alias := { value := (9 : Nat) }\n\
         def choose {A : Type} [Choice A] (x : A) : A := Choice.value",
    )
    .engine;
    for (domain, expected) in [("Alias", 9), ("Nat", 0)] {
        check(
            &base,
            &format!(
                "def selected (n : {domain}) := choose (n : Alias)\n\
                 theorem result : selected (1 : Nat) = ({expected} : Nat) := by rfl"
            ),
        );
    }
}

#[test]
fn braces_require_a_registered_structure_for_targets_and_every_update_source() {
    let base = check(
        &engine(),
        r#"
inductive Plain where
  | mk (value : Nat)
def Plain.value (n : Nat) (_ : Plain) : Nat := n
theorem method (p : Plain) : p.value 99 = 99 := by rfl
inductive EmptyPlain where
  | mk
structure Record where
  value : Nat
structure Wrapped where
  inner : Plain
def RecordAlias := Record
def PlainAlias := Plain
def good : RecordAlias := { value := 42 }
def copied (r : Record) : Record := { r with value := 7 }
def nested : Wrapped := { inner := Plain.mk 42 }
theorem good_result : good.value = 42 := by rfl
"#,
    )
    .engine;
    for source in [
        "def bad : Plain := { value := 42 }",
        "def bad : PlainAlias := { value := 42 }",
        "def bad : EmptyPlain := {}",
        "def bad : Wrapped := { inner.value := 42 }",
        "def bad (p : Plain) : Plain := { p with value := 42 }",
        "def bad (p : Plain) (r : Record) : Record := { r, p with value := 42 }",
    ] {
        let result = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        assert!(result.is_err(), "accepted {source}: {result:?}");
    }
}

#[test]
fn seeded_records_have_checked_structure_metadata() {
    check(
        &engine(),
        r#"
def seedPair : PProd Nat Nat := { fst := 4, snd := 7 }
theorem first : seedPair.fst = 4 := by rfl
theorem second : seedPair.2 = 7 := by rfl
def seedDefault : Inhabited Nat := { default := 42 }
def seedAdd : Add Nat := { add := Nat.add }
theorem conj (p q : Prop) (hp : p) (hq : q) : And p q := { left := hp, right := hq }
"#,
    );
}
