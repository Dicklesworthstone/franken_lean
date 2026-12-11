//! Nested field assignments use the ordinary typed record construction paths.
#![forbid(unsafe_code)]

use fln::{Budget, Engine, EngineAdmissionLimits, Expr, ExprNode, KVMap, Name, SourceCheckLimits};
use fln_env::constants::ConstantInfo;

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
    engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap()
}

const RECORDS: &str = r#"
structure Point where
  x : Nat
  y : Nat
structure Box where
  point : Point
  tag : Nat
structure Envelope where
  left : Box
  right : Box
"#;

#[test]
fn nested_construction_merges_siblings_and_elaborates_each_expected_type() {
    let base = check(&engine(), RECORDS).engine;
    check(
        &base,
        r#"
def packet : Envelope := {
  right.point.y := 4
  left.point.x := 1
  left.tag := 5
  right.tag := 6
  left.point.y := 2
  right.point.x := 3
}
theorem packet_left : packet.left.point.x = 1 := by rfl
theorem packet_right : packet.right.point.y = 4 := by rfl
theorem packet_tag : packet.left.tag = 5 := by rfl
def pun (point : Point) (tag : Nat) : Box := { point.x, point.y, tag }
theorem pun_result : (pun { x := 8, y := 9 } 10).point.y = 9 := by rfl
structure Method where
  apply : Nat → Nat
structure Functions where
  method : Method
def functions : Functions := { method.apply n := n + 1 }
theorem method_result : functions.method.apply 41 = 42 := by rfl
structure DefaultPoint where
  x : Nat := 8
  y : Nat
structure Defaults where
  point : DefaultPoint
  tag : Nat := 7
def defaults : Defaults := { point.y := 34 }
def changedDefaults : Defaults := { defaults with point.y := 42 }
theorem native_default : defaults.point.x = 8 := by rfl
theorem nested_default_update : changedDefaults.point.y = 42 := by rfl
theorem copied_default : changedDefaults.tag = 7 := by rfl
"#,
    );
}

#[test]
fn record_ellipsis_leaves_omissions_for_inference_and_preserves_defaults() {
    let base = check(
        &engine(),
        r#"
structure Package where
  carrier : Type
  value : carrier
structure Wrapped where
  package : Package
structure WithDefaultType where
  carrier : Type := String
  value : carrier
structure Preset where
  first : Nat := 7
  second : Nat := first + 1
"#,
    )
    .engine;
    check(
        &base,
        r#"
def pack (n : Nat) : Package := { value := n, .. }
theorem packed (n : Nat) : (pack n).value = n := by rfl
def wrap (n : Nat) : Wrapped := { package.value := n, .. }
theorem wrapped (n : Nat) : (wrap n).package.value = n := by rfl
def inferBeforeDefault (n : Nat) : WithDefaultType := { value := n, .. }
theorem inferred (n : Nat) : (inferBeforeDefault n).value = n := by rfl
def refined : Package := by
  refine' { carrier := Nat, .. }
  exact 11
theorem refined_value : refined.value = (11 : Nat) := by rfl
def preset := { .. : Preset }
theorem default_value : preset.second = 8 := by rfl
def changed : Preset := { preset with first := 9, .. }
theorem copied_value : changed.second = 8 := by rfl
"#,
    );
    for source in [
        "def bad (n : Nat) : Package := { value := n }",
        "def bad : Package := { carrier := Nat, .. }",
        "def bad : Wrapped := { package.carrier := Nat, .. }",
        "def bad : Package := { absent := 1, .. }",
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
fn nested_updates_preserve_unspecified_fields_and_scope() {
    let base = check(&engine(), RECORDS).engine;
    check(
        &base,
        r#"
def before : Envelope := {
  left.point.x := 1, left.point.y := 2, left.tag := 3,
  right.point.x := 4, right.point.y := 5, right.tag := 6
}
def revise (p : Envelope) (n : Nat) : Envelope :=
  { p with right.point.y := n, left.point.x := n + 1, left.tag := n + 2 }
def after := revise before 40
theorem changed_left : after.left.point.x = 41 := by rfl
theorem kept_left : after.left.point.y = 2 := by rfl
theorem changed_right : after.right.point.y = 40 := by rfl
theorem kept_right : after.right.point.x = 4 := by rfl
theorem kept_tag : after.right.tag = 6 := by rfl
theorem unchanged : before.left.point.x = 1 := by rfl
def afterScope (n : Nat) : Box := { point.x := n, point.y := n, tag := n }
"#,
    );
}

#[test]
fn every_matching_source_contributes_nested_fields_in_written_order() {
    check(
        &engine(),
        r#"
structure X where
  x : Nat
structure XY where
  x : Nat
  y : Nat
structure Small where
  point : X
structure Large where
  point : XY
  tag : Nat
def small : Small := { point.x := 1 }
def large : Large := { point.x := 2, point.y := 3, tag := 4 }
def combined : Large := { small, large with point.y := 40 }
def reversed : Large := { large, small with point.y := 40 }
theorem first_source : combined.point.x = 1 := by rfl
theorem reversed_source : reversed.point.x = 2 := by rfl
theorem replacement : combined.point.y = 40 := by rfl
theorem outer_fallback : combined.tag = 4 := by rfl
def completed : Large := { small, large with point.x := 41 }
theorem later_nested_source : completed.point.y = 3 := by rfl
"#,
    );
}

#[test]
fn parent_paths_normalize_before_merging_and_escaped_dots_stay_atomic() {
    let base = check(&engine(), RECORDS).engine;
    check(
        &base,
        r#"
structure Parent where
  point : Point
structure Child extends parent : Parent where
  extra : Nat
def child : Child := { parent.point.x := 10, point.y := 20, extra := 30 }
def changed : Child := { child with parent.point.y := 40 }
theorem changed_parent : changed.point.y = 40 := by rfl
theorem kept_parent : changed.point.x = 10 := by rfl
structure Escaped where
  «a.b» : Point
  a : Point
def escaped : Escaped := { «a.b».x := 1, «a.b».y := 2, a.x := 3, a.y := 4 }
theorem escaped_field : escaped.«a.b».x = 1 := by rfl
theorem separate_field : escaped.a.x = 3 := by rfl
structure Root where
  point : Point
structure Left extends Root where
  left : Nat
structure Right extends Root where
  right : Nat
structure Diamond extends Left, Right where
  tag : Nat
def diamond : Diamond := {
  toRight.point.x := 11, toLeft.point.y := 12, left := 13, right := 14, tag := 15
}
def changedDiamond : Diamond := { diamond with toRight.point.y := 42 }
theorem copied_parent : changedDiamond.toRight.point.y = 42 := by rfl
theorem shared_ancestor : changedDiamond.toLeft.point.x = 11 := by rfl
"#,
    );
}

#[test]
fn conflicting_paths_unknown_fields_and_stale_dependent_values_are_atomic() {
    let base = check(
        &engine(),
        &format!(
            "{RECORDS}\n\
             def point : Point := {{ x := 1, y := 2 }}\n\
             def box : Box := {{ point := point, tag := 3 }}\n\
             structure Parent where\n  point : Point\n\
             structure Child extends parent : Parent where\n  extra : Nat\n\
             structure Left extends Parent where\n  left : Nat\n\
             structure Right extends Parent where\n  right : Nat\n\
             structure Diamond extends Left, Right where\n  tag : Nat\n\
             structure Package where\n  carrier : Type\n  value : carrier\n\
             structure Wrapped where\n  package : Package\n\
             def wrapped : Wrapped := {{ package := {{ carrier := Nat, value := 7 }} }}"
        ),
    )
    .engine;
    let root = base.logical_root(&KVMap::new());
    for source in [
        "def bad : Box := { point := point, point.x := 4, tag := 3 }",
        "def bad : Box := { point.x := 4, point := point, tag := 3 }",
        "def bad : Box := { point.x := 4, point.y := 5, point.x := 6, tag := 3 }",
        "def bad : Box := { point.missing := 4, tag := 3 }",
        "def bad : Box := { point.x.extra := 4, point.y := 5, tag := 3 }",
        "def bad : Box := { box with point.x := Type }",
        "def bad : Box := { (box : String) with point.x := 4 }",
        "def bad : Child := { parent.point.x := 1, point.x := 2, point.y := 3, extra := 4 }",
        "def bad : Child := { parent.extra := 1, point.x := 2, point.y := 3, extra := 4 }",
        "def bad : Child := { parent := { point := point }, point.x := 4, extra := 5 }",
        "def bad : Diamond := { toRight.point.x := 1, toLeft.point.x := 2, point.y := 3, left := 4, right := 5, tag := 6 }",
        "def bad : Diamond := { toRight.left := 1, point.x := 2, point.y := 3, left := 4, right := 5, tag := 6 }",
        "def bad : Wrapped := { wrapped with package.carrier := String }",
    ] {
        let result = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
        assert!(result.is_err(), "accepted {source}: {result:?}");
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(!base.environment().contains(&Name::from_components(["bad"])));
    }
    check(
        &base,
        "def recovered : Box := { box with point.x := 42 }\n\
         theorem recovered_ok : recovered.point.x = 42 := by rfl\n\
         def changedPackage : Wrapped := { wrapped with package.value := \"ok\", package.carrier := String }\n\
         theorem changedPackage_ok : changedPackage.package.value = \"ok\" := by rfl",
    );
}

fn constant_occurrences(term: &Expr, name: &Name) -> usize {
    let mut pending = vec![term];
    let mut count = 0;
    while let Some(term) = pending.pop() {
        match term.node() {
            ExprNode::Const { name: actual, .. } => count += usize::from(actual == name),
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            _ => {}
        }
    }
    count
}

#[test]
fn sibling_nested_updates_retain_one_checked_source_initializer() {
    let base = check(&engine(), RECORDS).engine;
    let checked = check(
        &base,
        r#"
def produce (n : Nat) : Envelope := {
  left.point.x := n, left.point.y := n + 1, left.tag := n + 2,
  right.point.x := n + 3, right.point.y := n + 4, right.tag := n + 5
}
def revise (n : Nat) : Envelope :=
  { produce n with left.point.x := 40, right.point.y := 41, left.tag := 42 }
theorem original_field : (revise 1).right.tag = 6 := by rfl
"#,
    );
    let Some(ConstantInfo::Defn(definition)) = checked
        .engine
        .environment()
        .find(&Name::from_components(["revise"]))
    else {
        panic!("checked record update declaration");
    };
    assert_eq!(
        constant_occurrences(&definition.value, &Name::from_components(["produce"])),
        1,
        "nested fields must project the shared source rather than copy its initializer"
    );
}
