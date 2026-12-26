//! Local recursive helpers are checked source declarations, not name aliases.
#![forbid(unsafe_code)]
use fln::{
    Budget, Engine, EngineAdmissionLimits, EngineExecutionLimits, KVMap, Name, SourceCheckLimits,
};
use fln_env::constants::{ConstantInfo, DefinitionSafety};

fn budget() -> Budget {
    Budget::for_stack_bytes(2 * 1024 * 1024)
}
fn engine() -> Engine {
    Engine::with_source_seed(EngineAdmissionLimits::new(budget()))
        .unwrap()
        .into_complete()
        .unwrap()
}
fn check(base: &Engine, source: &str) -> Engine {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(EngineAdmissionLimits::new(budget())),
    )
    .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
    .into_complete()
    .unwrap()
    .engine
}
fn run(base: &Engine, source: &str, expected: &str) {
    let result = base
        .execute_source_definitions(
            &[source.as_bytes()],
            &KVMap::new(),
            EngineExecutionLimits::new(budget()),
        )
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
        .into_complete()
        .unwrap();
    let fln::VmExit::Returned(value) = &result.executions.last().unwrap().exit else {
        panic!("no returned value")
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
        Some(expected)
    );
}
fn helper<'a>(base: &'a Engine, components: &[&str]) -> &'a fln_env::constants::DefinitionVal {
    let name = Name::from_components(components.iter().copied());
    let Some(ConstantInfo::Defn(value)) = base.environment().find(&name) else {
        panic!("no checked helper {name:?}");
    };
    for e in [&value.base.type_, &value.value] {
        assert!(!e.has_fvar() && !e.has_loose_bvars() && !e.has_expr_mvar() && !e.has_level_mvar());
    }
    value
}

#[test]
fn local_and_where_helpers_have_public_checked_names() {
    let base = check(
        &engine(),
        "def foo : Nat := let rec bar : Nat := 5; bar\ndef other : Nat := value where\n  value : Nat := 6",
    );
    helper(&base, &["foo", "bar"]);
    helper(&base, &["other", "value"]);
    check(
        &base,
        "theorem a : foo.bar = 5 := rfl\ntheorem b : other.value = 6 := rfl",
    );
    run(&base, "#eval foo.bar + other.value", "11");
}

#[test]
fn where_helpers_scope_over_equations_and_structure_fields() {
    let base = check(
        &engine(),
        "structure Box where\n  val : Nat\n\
         def choose (offset : Nat) : Bool → Nat\n  | true => add 1\n  | false => add 2\n\
         where\n  add (n : Nat) : Nat := offset + n\n\
         def boxed (n : Nat) : Box where\n  val := value\n\
         where\n  value : Nat := n\n\
         class Choice (A : Type) where\n  val : A\n\
         instance natChoice : Choice Nat where\n  val := value\n\
         where\n  value : Nat := 3\n\
         instance boolChoice : Choice Bool := { val := value } where\n  value : Bool := true",
    );
    for (owner, local) in [
        ("choose", "add"),
        ("boxed", "value"),
        ("natChoice", "value"),
        ("boolChoice", "value"),
    ] {
        helper(&base, &[owner, local]);
    }
    check(
        &base,
        "theorem first : choose 4 true = 5 := rfl\n\
         theorem second : choose 4 false = 6 := rfl\n\
         theorem captured : choose.add 5 2 = 7 := rfl\n\
         theorem field : (boxed 8).val = 8 := rfl\n\
         theorem fromFields : natChoice.val = 3 := rfl\n\
         theorem fromTerm : boolChoice.val = true := rfl",
    );
}

#[test]
fn pattern_variables_do_not_escape_to_a_where_helper() {
    let base = engine();
    let before = base.logical_root(&KVMap::new());
    let source = b"def bad : Nat -> Nat\n  | n => helper\nwhere\n  helper : Nat := n";
    assert!(
        base.check_source_files(
            &[source],
            &KVMap::new(),
            SourceCheckLimits::new(EngineAdmissionLimits::new(budget())),
        )
        .is_err()
    );
    assert_eq!(before, base.logical_root(&KVMap::new()));
}

#[test]
fn recursive_helpers_close_only_used_parameters_in_the_original_order() {
    let base = check(
        &engine(),
        "def count (unused offset n : Nat) : Nat :=\n  let rec go (m : Nat) : Nat := match m with\n    | 0 => offset\n    | k+1 => go k + 1\n  go n",
    );
    helper(&base, &["count", "go"]);
    run(&base, "#eval count.go 7 3", "10");
    check(&base, "theorem a : count 99 7 3 = count.go 7 3 := rfl");
}

#[test]
fn nested_helpers_use_their_lexical_parent_names_and_dead_helpers_are_retained() {
    let base = check(
        &engine(),
        "def outer : Nat :=\n  let rec inner : Nat :=\n    let rec nested : Nat := 12\n    nested\n  let rec unused : Nat := 8\n  inner",
    );
    for parts in [
        &["outer", "inner"][..],
        &["outer", "inner", "nested"],
        &["outer", "unused"],
    ] {
        helper(&base, parts);
    }
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["inner"]))
    );
    run(&base, "#eval outer.inner.nested + outer.unused", "20");
}

#[test]
fn fresh_helper_names_cannot_overwrite_existing_or_duplicate_declarations() {
    let base = engine();
    for source in [
        "def foo.bar : Nat := 1\ndef foo : Nat := let rec bar : Nat := 5; bar",
        "def foo : Nat := let rec bar : Nat := 1; let rec bar : Nat := 2; bar",
        "def foo : Nat := let rec bar : Nat := true; 1",
    ] {
        let root = base.logical_root(&KVMap::new());
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(EngineAdmissionLimits::new(budget()))
            )
            .is_err(),
            "{source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(!base.environment().contains(&Name::from_components(["foo"])));
    }
    check(
        &base,
        "def recovered : Nat := let rec good : Nat := 3; good\ntheorem a : recovered.good = 3 := rfl",
    );
}

#[test]
fn lifted_helpers_preserve_unsafe_classification_and_cannot_supply_safe_evidence() {
    let base = check(
        &engine(),
        "unsafe def outer : Nat := let rec helper : Nat := 42; helper",
    );
    assert_eq!(
        helper(&base, &["outer", "helper"]).safety,
        DefinitionSafety::Unsafe
    );
    run(&base, "#eval outer.helper", "42");
    for source in [
        "def leak : Nat := outer.helper",
        "theorem leak : outer.helper = 42 := rfl",
    ] {
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(EngineAdmissionLimits::new(budget()))
            )
            .is_err(),
            "{source}"
        );
    }
}

#[test]
fn polymorphic_and_late_instance_captures_keep_closed_typed_interfaces() {
    let base = check(
        &engine(),
        "def poly.{u} {A : Sort u} (x : A) : A := let rec get (flag : Bool) : A := x; get false\ndef unrelated.{u} {A : Sort u} (x : A) : A := let rec get : Nat := 4; x",
    );
    helper(&base, &["poly", "get"]);
    assert!(
        helper(&base, &["unrelated", "get"])
            .base
            .level_params
            .is_empty()
    );
    run(&base, "#eval poly.get 17 false", "17");
    let base = check(
        &base,
        "class Choice (A : Type) where chosen : A\ndef choose {A : Type} [Choice A] : A := Choice.chosen\ndef captureLate [Choice Nat] : Nat := let rec get (flag : Bool) : _ := choose; get false",
    );
    helper(&base, &["captureLate", "get"]);
    run(&base, "#eval @captureLate.get ⟨7⟩ false", "7");
}

#[test]
fn theorems_type_positions_and_namespaces_keep_helper_identity() {
    let base = check(
        &engine(),
        "namespace N\ndef owned : Nat := let rec «a.b» : Nat := 8; «a.b»\ntheorem proof (P : Prop) (hp : P) : P := let rec evidence : P := hp; evidence\ndef typed : (let rec A : Type := Nat; Nat) := 5\nend N",
    );
    helper(&base, &["N", "owned", "a.b"]);
    assert!(
        !base
            .environment()
            .contains(&Name::from_components(["N", "owned", "a", "b"]))
    );
    assert!(matches!(
        base.environment()
            .find(&Name::from_components(["N", "proof", "evidence"])),
        Some(ConstantInfo::Thm(_))
    ));
    check(
        &base,
        "theorem fromLifted (P : Prop) (h : P) : P := N.proof.evidence P h\ntheorem sameType : N.typed.A = Nat := rfl",
    );
    run(&base, "#eval N.owned.«a.b»", "8");
}

#[test]
fn unused_deferred_type_values_do_not_block_known_instance_inputs() {
    let base = check(
        &engine(),
        "def typed : (let rec A : Type := Nat; Nat) := 5\n\
         def parameter (n : Nat) : (let rec A : Type := Nat; Nat) := n + 1\n\
         theorem typedValue : typed = 5 := by rfl\n\
         theorem parameterValue : parameter 3 = 4 := by rfl",
    );
    helper(&base, &["typed", "A"]);
    helper(&base, &["parameter", "A"]);
    run(&base, "#eval typed", "5");
    run(&base, "#eval parameter 3", "4");
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def unknown : (let A : Type := _; A) := 5",
        "def bad (x : (let rec ty (n : Nat) : Type := match n with | 0 => Nat | Nat.succ k => ty k; ty 2)) : Nat := x",
        "def bad : (let rec A : Type := Nat; Bool) := 5",
    ] {
        let error = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(EngineAdmissionLimits::new(budget())),
            )
            .expect_err("a real type dependency or wrong instance must remain refused");
        assert_eq!(error.disposition(), ("elaboration", false, 1), "{error:?}");
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }
}

#[test]
fn single_source_admission_retains_every_real_checker_transition() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let admitted = base.admit_source_declaration(b"def owner : Nat := let rec first : Nat := 3; let rec second : Nat := 4; first + second", &KVMap::new(), EngineAdmissionLimits::new(budget())).unwrap().into_complete().unwrap();
    assert_eq!(admitted.admissions.len(), 3);
    assert_eq!(admitted.base_logical_root, root);
    let mut previous = fln::DeferredRoot::from(root);
    for receipt in &admitted.admissions {
        assert_eq!(receipt.base_logical_root, previous);
        assert_eq!(
            receipt.result_logical_root,
            receipt.engine.logical_root(&KVMap::new())
        );
        previous = receipt.result_logical_root.clone();
    }
    assert_eq!(previous, admitted.result_logical_root);
    assert_eq!(
        admitted.result_logical_root,
        admitted.engine.logical_root(&KVMap::new())
    );
    helper(&admitted.engine, &["owner", "second"]);
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn lifted_helpers_roundtrip_through_independent_olean_import() {
    use fln::source_check::modules::{SourceModuleCheckLimits, imported::SourceOleanImportLimits};
    use fln::{OleanCheckLimits, OleanModuleInput, OleanWriteBudget, SourceModuleInput};
    let base = Engine::builder().build_empty();
    let library = Name::from_components(["Library"]);
    let main = Name::from_components(["Main"]);
    let input = [
        SourceModuleInput { name: &library, source: b"prelude\ninductive Bit where | off | on\ndef owner : Bit := let rec chosen : Bit := Bit.on; chosen" },
        SourceModuleInput { name: &main, source: b"prelude\nimport Library\ndef selected : Bit := owner.chosen" },
    ];
    let built = base
        .compile_source_modules(
            &input,
            &main,
            &KVMap::new(),
            SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
                budget(),
            ))),
            OleanWriteBudget::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let artifacts: Vec<_> = built
        .artifacts
        .iter()
        .map(|artifact| OleanModuleInput {
            name: &artifact.name,
            artifact: &artifact.bytes,
            server_artifact: None,
            private_artifact: None,
        })
        .collect();
    let imported = base
        .import_olean_modules_for_source(
            &artifacts,
            &[main],
            &KVMap::new(),
            SourceOleanImportLimits::new(OleanCheckLimits::new(4 * 1024 * 1024, budget())),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    for parts in [&["owner", "chosen"][..], &["selected"]] {
        let name = Name::from_components(parts.iter().copied());
        assert_eq!(
            imported.environment().find(&name),
            built.checked.checked.engine.environment().find(&name)
        );
        assert!(imported.environment().contains(&name));
    }
    let result = imported
        .execute_source_definitions(
            &[b"#eval owner.chosen"],
            &KVMap::new(),
            EngineExecutionLimits::new(budget()),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let fln::VmExit::Returned(value) = &result.executions.last().unwrap().exit else {
        panic!("no returned helper")
    };
    assert_eq!(
        fln::vm_value_kind(&value.value),
        fln_vm::interpreter::ValueKind::Ctor(1)
    );
}

#[test]
fn lifted_let_rec_and_where_attributes_validate_and_register_reducibility() {
    use fln::source_check::modules::SourceModuleCheckLimits;
    use fln::{OleanWriteBudget, SourceModuleInput};
    use fln_elab::reducibility::{Reducibility, table};

    let base = check(
        &engine(),
        r#"
def sumImpl (n : Nat) : Nat :=
  let rec @[implicit_reducible] loop : Nat → Nat → Nat
    | 0, acc => acc
    | Nat.succ k, acc => loop k (acc + 1)
  loop n 0

def redHelper (n : Nat) : Nat :=
  let rec @[reducible] step : Nat → Nat
    | Nat.zero => Nat.zero
    | Nat.succ k => step k
  step n

def irredHelper (n : Nat) : Nat :=
  let rec @[irreducible] hold : Nat → Nat
    | 0 => 0
    | Nat.succ k => hold k
  hold n

def specHelper (n : Nat) : Nat :=
  let rec @[specialize, inline] go : Nat → Nat
    | 0 => 0
    | Nat.succ k => go k
  go n

def macroNonRec (n : Nat) : Nat :=
  let rec @[macro_inline] wrap (x : Nat) : Nat := x
  wrap n

def whereImpl (n : Nat) : Nat := go n
where
  @[implicit_reducible] go : Nat → Nat
    | 0 => 0
    | Nat.succ k => go k

def implThenIrred (n : Nat) : Nat :=
  let rec @[implicit_reducible, irreducible] freeze : Nat → Nat
    | 0 => 0
    | Nat.succ k => freeze k
  freeze n

example : redHelper.step Nat.zero = Nat.zero := by with_reducible rfl
"#,
    );
    let statuses = table(base.environment()).unwrap();
    assert_eq!(
        statuses.status(&Name::from_components(["sumImpl", "loop"])),
        Reducibility::ImplicitReducible
    );
    assert_eq!(
        statuses.status(&Name::from_components(["redHelper", "step"])),
        Reducibility::Reducible
    );
    assert_eq!(
        statuses.status(&Name::from_components(["irredHelper", "hold"])),
        Reducibility::Irreducible
    );
    assert_eq!(
        statuses.status(&Name::from_components(["specHelper", "go"])),
        Reducibility::Semireducible
    );
    assert_eq!(
        statuses.status(&Name::from_components(["whereImpl", "go"])),
        Reducibility::ImplicitReducible
    );
    assert_eq!(
        statuses.status(&Name::from_components(["implThenIrred", "freeze"])),
        Reducibility::Irreducible
    );

    let root = base.logical_root(&KVMap::new());
    for bad in [
        "example : irredHelper.hold 0 = 0 := rfl",
        "def bad (n : Nat) : Nat := let rec @[semireducible] g : Nat → Nat | 0 => 0 | Nat.succ k => g k; g n",
        "def bad (n : Nat) : Nat := let rec @[reducible, reducible] g : Nat → Nat | 0 => 0 | Nat.succ k => g k; g n",
        "def bad (n : Nat) : Nat := let rec @[reducible, irreducible] g : Nat → Nat | 0 => 0 | Nat.succ k => g k; g n",
        "def bad (n : Nat) : Nat := let rec @[local reducible] g : Nat → Nat | 0 => 0 | Nat.succ k => g k; g n",
        "def bad (n : Nat) : Nat := let rec @[macro_inline] g : Nat → Nat | 0 => 0 | Nat.succ k => g k; g n",
        "theorem bad (n : Nat) : n = n := let rec @[reducible] g (k : Nat) : k = k := rfl; g n",
        "theorem bad (n : Nat) : n = n := let rec @[inline] g (k : Nat) : k = k := rfl; g n",
        "partial def bad (n : Nat) : Nat := let rec @[reducible] g (k : Nat) : Nat := match k with | 0 => 0 | Nat.succ m => g m; g n",
        "def bad (n : Nat) : Nat := let rec @[no_such_attr_xyz] g : Nat → Nat | 0 => 0 | Nat.succ k => g k; g n",
    ] {
        assert!(
            base.check_source_files(
                &[bad.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(EngineAdmissionLimits::new(budget())),
            )
            .is_err(),
            "must refuse invalid local attribute case: {bad}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
    }

    // Exposed module `let rec @[implicit_reducible]` exports its helper's reducibility
    // into both the public `.olean` interface and downstream importers.
    let empty = Engine::builder().build_empty();
    let lib = Name::from_components(["Lib"]);
    let client = Name::from_components(["Client"]);
    let input = [
        SourceModuleInput {
            name: &lib,
            source: br#"module
prelude
@[expose] public section
inductive Nat where | zero | succ (n : Nat)
@[implicit_reducible]
def walk (n : Nat) : Nat :=
  let rec @[implicit_reducible] loop
    | Nat.zero, r => r
    | Nat.succ k, r => loop k (Nat.succ r)
  loop n Nat.zero
end
"#,
        },
        SourceModuleInput {
            name: &client,
            source: b"module\nprelude\npublic import Lib\npublic section\ndef useLoop : Nat := walk.loop Nat.zero Nat.zero\nend\n",
        },
    ];
    let built = empty
        .compile_source_modules(
            &input,
            &client,
            &KVMap::new(),
            SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
                budget(),
            ))),
            OleanWriteBudget::default(),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    let client_statuses = table(built.checked.checked.engine.environment()).unwrap();
    assert_eq!(
        client_statuses.status(&Name::from_components(["walk", "loop"])),
        Reducibility::ImplicitReducible
    );
}

#[test]
fn lifted_let_rec_matchers_declare_share_and_respect_hidden_bodies() {
    use fln::SourceModuleInput;
    use fln::source_check::modules::SourceModuleCheckLimits;

    let with_unit = check(
        &engine(),
        "abbrev Unit : Type := PUnit\nabbrev Unit.unit : Unit := PUnit.unit",
    );
    let after = check(
        &with_unit,
        r#"
def iterate (step : Nat -> Nat) (seed count : Nat) : Nat :=
  let rec go (acc remaining : Nat) : Nat :=
    match acc, remaining with
    | _, .zero => acc
    | _, .succ k => go (step acc) k
  go seed count

def pairHelpers (n : Nat) : Nat :=
  let rec first (a b : Nat) : Nat :=
    match a, b with
    | _, .zero => a
    | _, .succ k => first (a + 1) k
  let rec second (a b : Nat) : Nat :=
    match a, b with
    | _, .zero => a
    | _, .succ k => second (a + 2) k
  first n 2 + second n 2

def nonRecMatch (n : Nat) : Nat :=
  let rec pick (x : Nat) : Nat :=
    match x with
    | .zero => 7
    | .succ k => k
  pick n

theorem iterate_ok : iterate (fun x => x + 2) 2 5 = 12 := rfl
theorem pair_ok : pairHelpers 3 = 12 := rfl
theorem non_rec_ok : nonRecMatch 4 = 3 := rfl
"#,
    );
    let env = after.environment();
    let go_match = Name::from_components(["iterate", "go", "match_1"]);
    assert!(
        matches!(env.find(&go_match), Some(ConstantInfo::Defn(_))),
        "lifted structural let rec must declare iterate.go.match_1"
    );
    let go_sunfold = helper(&after, &["iterate", "go", "_sunfold"]);
    assert!(
        format!("{:?}", go_sunfold.value).contains("match_1"),
        "iterate.go._sunfold must apply iterate.go.match_1"
    );
    // `pairHelpers.first` and `pairHelpers.second` have the exact same match shape
    // as `iterate.go`, so both must share `iterate.go.match_1` rather than emitting
    // duplicate matchers.
    assert!(!env.contains(&Name::from_components(["pairHelpers", "first", "match_1"])));
    assert!(!env.contains(&Name::from_components(["pairHelpers", "second", "match_1"])));
    // Non-recursive lifted `let rec` with a `match` declares its own matcher and applies it.
    let pick_match = Name::from_components(["nonRecMatch", "pick", "match_1"]);
    assert!(matches!(env.find(&pick_match), Some(ConstantInfo::Defn(_))));
    let pick_def = helper(&after, &["nonRecMatch", "pick"]);
    assert!(
        format!("{:?}", pick_def.value).contains("match_1"),
        "non-recursive lifted let rec should apply its matcher"
    );

    // Negative control: false theorem against iterate.go must be rejected cleanly.
    let root = after.logical_root(&KVMap::new());
    assert!(
        after
            .check_source_files(
                &[b"theorem bad : iterate (fun x => x + 2) 2 5 = 99 := rfl"],
                &KVMap::new(),
                SourceCheckLimits::new(EngineAdmissionLimits::new(budget())),
            )
            .is_err()
    );
    assert_eq!(after.logical_root(&KVMap::new()), root);

    // Module hidden `public def` with a structural `let rec` must check cleanly
    // without exporting or referencing a stripped private matcher.
    let mod_name = Name::from_components(["HiddenLetRec"]);
    let mod_source = br#"module
prelude
private def secret : Nat := 1
public def hiddenIter (n : Nat) : Nat :=
  let rec go (acc remaining : Nat) : Nat :=
    match acc, remaining with
    | _, .zero => acc
    | _, .succ k => go (acc + secret) k
  go 0 n

public def hiddenMatch (n : Nat) : Nat :=
  match n with
  | .zero => secret
  | .succ k => k
"#;
    let mod_checked = with_unit
        .check_source_modules(
            &[SourceModuleInput {
                name: &mod_name,
                source: mod_source,
            }],
            &mod_name,
            &KVMap::new(),
            SourceModuleCheckLimits::new(SourceCheckLimits::new(EngineAdmissionLimits::new(
                budget(),
            ))),
        )
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(
        !mod_checked
            .checked
            .engine
            .environment()
            .contains(&Name::from_components(["hiddenIter", "go", "match_1"]))
    );
}
