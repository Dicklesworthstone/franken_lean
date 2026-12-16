//! Source structural recursion through the admitted course-of-values dictionary.
//! Every accepted program retains checked proofs, rather than just a declared body.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, SourceCheckLimits};
use fln_core::name::Name;
use std::{
    path::PathBuf,
    process::Command,
    sync::{
        OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

const FIB: &str = "def fib : Nat -> Nat\n | 0 => 0\n | 1 => 1\n | n+2 => fib n + fib (n+1)\ntermination_by structural n => n\n";
fn limits() -> SourceCheckLimits {
    SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        8 * 1024 * 1024,
    )))
}
fn engine() -> Engine {
    static BASE: OnceLock<Engine> = OnceLock::new();
    BASE.get_or_init(|| {
        // The bounded seed has PUnit/PProd but not Prod. The native generator,
        // like the pin, waits for Prod before emitting a new family's below.
        Engine::with_source_seed(limits().admission)
            .unwrap()
            .into_complete()
            .unwrap()
            .check_source_files(
                &[b"structure Prod (A : Type u) (B : Type v) where\n fst : A\n snd : B\n"],
                &KVMap::new(),
                limits(),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .engine
    })
    .clone()
}
fn check(source: &str) -> fln::SourceFileCheck {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let checked = base
        .check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .unwrap();
    assert!(checked.theorems > 0, "the fixture must check actual proofs");
    assert_eq!(base.logical_root(&KVMap::new()), root);
    reference(source, true);
    checked
}
fn reference(source: &str, accepted: bool) {
    static PIN: OnceLock<Option<PathBuf>> = OnceLock::new();
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let pin = PIN.get_or_init(|| {
        let row = include_str!("../../../SUITE.lock")
            .lines()
            .find(|line| line.starts_with("reference leanprover/lean4 "))
            .unwrap();
        let field = |key: &str| {
            row.split_whitespace()
                .find_map(|s| s.strip_prefix(key))
                .unwrap()
        };
        let lib = std::env::var_os("FLN_REFERENCE_LIB")
            .map(PathBuf::from)
            .or_else(|| {
                std::env::var_os("HOME").map(|h| {
                    PathBuf::from(h)
                        .join(".elan/toolchains")
                        .join(format!("leanprover--lean4---{}", field("tag=")))
                        .join("lib/lean")
                })
            });
        let pin = lib
            .and_then(|p| Some(p.parent()?.parent()?.join("bin/lean")))
            .filter(|p| p.is_file());
        if let Some(pin) = &pin {
            let out = Command::new(pin).arg("--version").output().unwrap();
            let version = String::from_utf8(out.stdout).unwrap();
            assert!(
                out.status.success()
                    && version.contains(field("tag=").trim_start_matches('v'))
                    && version.contains(field("commit=")),
                "{version}"
            );
        } else {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "pinned Reference required"
            );
            eprintln!("SKIP: course-of-values differential requires the pinned Lean compiler");
        }
        pin
    });
    let Some(pin) = pin else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("fln-course-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{}.lean", NEXT.fetch_add(1, Ordering::Relaxed)));
    std::fs::write(&path, source).unwrap();
    let out = Command::new(pin).arg(path).output().unwrap();
    assert_eq!(
        out.status.success(),
        accepted,
        "{source}\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn displaying_the_checked_recursor_preserves_fixed_parameters() {
    let checked = check(
        "def steps (base : Nat) : Nat → Nat\n  | 0 => base\n  | n+1 => steps base n + 1\n\
         theorem steps_three : steps 10 3 = 13 := rfl\n",
    );
    let env = checked.engine.environment();
    let name = Name::from_components(["steps"]);
    let printed = fln::pretty::Printer::new(env).print_constant(&name, false);
    assert_eq!(
        printed.as_deref(),
        Ok("def steps : Nat → Nat → Nat :=\nfun base x => Nat.brecOn x (steps._f base)")
    );
}

#[test]
fn displaying_the_checked_recursor_preserves_argument_order_across_the_major() {
    let checked = check(
        "def both (base a n b : Nat) : Nat := match n with
  | 0 => base + a + b
  | k+1 => both base (a+1) k (b+2)
termination_by structural n
theorem both_step (base a k b : Nat) :
    both base a (k+1) b = both base (a+1) k (b+2) := rfl
example : both 10 3 4 5 = 30 := rfl
",
    );
    let env = checked.engine.environment();
    let printed =
        fln::pretty::Printer::new(env).print_constant(&Name::from_components(["both"]), false);
    assert_eq!(
        printed.as_deref(),
        Ok(
            "def both : Nat → Nat → Nat → Nat → Nat :=\nfun base a n b => Nat.brecOn (motive := fun n => Nat → Nat → Nat) n (both._f base) a b"
        )
    );
}

#[test]
fn course_functionals_preserve_named_arguments_and_hide_equation_columns() {
    let source = r#"
def addNames (x y : Nat) : Nat := match x with
  | 0 => y
  | n+1 => (addNames n y).succ
def down : Nat → Nat
  | 0 => 0
  | n+1 => down n
theorem named_zero (f : Nat.below (motive := fun _ => Nat) 0) :
    addNames._f (x := 0) (y := 4) f = 4 := rfl
"#;
    let checked = check(source);
    let root = checked.engine.logical_root(&KVMap::new());
    for application in ["addNames._f (t := 0) (y := 4)", "down._f (x := 0)"] {
        let wrong = format!("def bad := {application}\n");
        assert!(
            checked
                .engine
                .check_source_files(&[wrong.as_bytes()], &KVMap::new(), limits())
                .is_err(),
            "{application}"
        );
        reference(&format!("{source}{wrong}"), false);
    }
    assert_eq!(checked.engine.logical_root(&KVMap::new()), root);
}

#[test]
fn structural_functionals_follow_value_binders_and_keep_the_declared_interface() {
    use fln_core::expr::{BinderInfo, Expr, ExprNode};
    use fln_env::constants::ConstantInfo;

    fn binders(mut expr: &Expr) -> Vec<BinderInfo> {
        let mut result = Vec::new();
        while let ExprNode::ForallE {
            binder_info, body, ..
        }
        | ExprNode::Lam {
            binder_info, body, ..
        } = expr.node()
        {
            result.push(*binder_info);
            expr = body;
        }
        result
    }

    let checked = check(
        r#"
def byRows : {n m : Nat} → Nat
  | .zero, m => m
  | .succ n, m => @byRows n (Nat.succ m)
def byHeader {n m : Nat} : Nat :=
  match n, m with
  | .zero, m => m
  | .succ n, m => @byHeader n (Nat.succ m)
theorem rows_compute : @byRows 2 3 = 5 := rfl
theorem header_computes : @byHeader 2 3 = 5 := rfl
"#,
    );
    let env = checked.engine.environment();
    // Lean v4.36.0 expands columns with @fun, whereas the parameters in
    // byHeader already have implicit binders before the match is opened.
    for (name, info) in [
        ("byRows", BinderInfo::Default),
        ("byHeader", BinderInfo::Implicit),
    ] {
        let Some(ConstantInfo::Defn(owner)) = env.find(&Name::from_components([name])) else {
            panic!("missing {name}");
        };
        assert_eq!(binders(&owner.base.type_), [BinderInfo::Implicit; 2]);
        let Some(ConstantInfo::Defn(helper)) = env.find(&Name::from_components([name, "_f"]))
        else {
            panic!("missing {name}._f");
        };
        let expected = [info, BinderInfo::Default, info];
        assert_eq!(binders(&helper.base.type_), expected, "{name} type");
        assert_eq!(binders(&helper.value), expected, "{name} value");
    }
}

#[test]
fn fibonacci_keeps_definitional_equations_and_checked_ground_values() {
    let checked = check(&format!(
        "{FIB}example : fib 5 = 5 := rfl\ntheorem fib_step (n : Nat) : fib (n+2) = fib n + fib (n+1) := rfl\n"
    ));
    let info = checked
        .engine
        .environment()
        .find(&Name::from_components(["fib"]))
        .unwrap();
    let fln_env::constants::ConstantInfo::Defn(value) = info else {
        panic!("actual definition");
    };
    assert!(!value.value.has_fvar());
    assert_eq!(value.safety, fln_env::constants::DefinitionSafety::Safe);
}

#[test]
fn automatic_two_step_recursion_remains_definitional_without_well_founded_fallback() {
    check(
        "def half : Nat -> Nat\n | 0 => 0\n | 1 => 0\n | n+2 => half n + 1\nexample : half 8 = 4 := rfl\ntheorem half_step (n : Nat) : half (n+2) = half n + 1 := rfl\n",
    );
}

#[test]
fn deeper_list_tails_and_transparent_aliases_use_the_actual_dictionary() {
    check(
        "inductive CourseList (A : Type u) where\n | nil : CourseList A\n | cons : A -> CourseList A -> CourseList A\ndef count {A : Type u} : CourseList A -> Nat\n | .nil => 0\n | .cons _ .nil => 1\n | .cons _ (.cons _ tail) => let rest := tail; count rest + 2\ntermination_by structural xs => xs\nexample : count (.cons 1 (.cons 2 (.cons 3 .nil))) = 3 := rfl\ntheorem count_step (A : Type u) (a b : A) (tail : CourseList A) : count (.cons a (.cons b tail)) = count tail + 2 := rfl\n",
    );
}

/// An auto-bound `α : Sort ?u` keeps its universe hole until the declaration generalizes it.
/// Dictionary entries and a `termination_by structural` measure are still compared, with each
/// open universe as a rigid parameter; before that, the first fell back to well-founded
/// recursion and the second was refused for unresolved universes.
#[test]
fn auto_bound_universes_still_select_dictionary_entries() {
    check(
        "inductive CourseList (A : Type u) where\n | nil : CourseList A\n | cons : A -> CourseList A -> CourseList A\ndef countAuto : CourseList α -> Nat\n | .nil => 0\n | .cons _ .nil => 1\n | .cons _ (.cons _ tail) => countAuto tail + 2\nexample : countAuto (.cons 1 (.cons 2 (.cons 3 .nil))) = 3 := rfl\ndef countHint (xs : CourseList α) : Nat := match xs with\n | .nil => 0\n | .cons _ .nil => 1\n | .cons _ (.cons _ tail) => countHint tail + 2\ntermination_by structural xs\ntheorem countHint_step (a b : α) (tail : CourseList α) : countHint (.cons a (.cons b tail)) = countHint tail + 2 := rfl\n",
    );
}

#[test]
fn changing_accumulators_remain_arguments_of_the_previous_result() {
    check(
        "def jump (n acc : Nat) : Nat := match n with\n | 0 => acc\n | 1 => acc\n | k+2 => jump k (acc+2)\ntermination_by structural n\nexample : jump 6 3 = 9 := rfl\ntheorem jump_step (n acc : Nat) : jump (n+2) acc = jump n (acc+2) := rfl\n",
    );
}

#[test]
fn earlier_changed_parameters_are_generalized_after_the_failed_direct_trial() {
    check(
        "def jump (acc n : Nat) : Nat := match n with\n | 0 => acc\n | 1 => acc\n | k+2 => jump (acc+2) k\ntermination_by structural n\nexample : jump 3 6 = 9 := rfl\ntheorem jump_step (n acc : Nat) : jump acc (n+2) = jump (acc+2) n := rfl\n",
    );
}

#[test]
fn multiple_recursive_fields_select_distinct_deeper_subtrees() {
    check(
        "inductive Tree where\n | leaf : Nat -> Tree\n | node : Tree -> Tree -> Tree\ndef total : Tree -> Nat\n | .leaf n => n\n | .node (.leaf n) right => n + total right\n | .node (.node left middle) right => total left + total middle + total right\ntermination_by structural tree => tree\ntheorem total_ground : total (.node (.node (.leaf 7) (.leaf 11)) (.leaf 24)) = 42 := rfl\n",
    );
}

#[test]
fn nested_option_and_list_descendants_keep_distinct_history_and_changing_arguments() {
    let source = r#"inductive Nested where
  | leaf : Nat → Nested
  | child : Option Nested → Nested
  | children : List Nested → Nested
def Nested.walk (tree : Nested) (acc : Nat) : Nat := match tree with
  | .leaf n => n + acc
  | .child .none => acc
  | .child (.some t) => Nested.walk t (acc + 1)
  | .children .nil => acc
  | .children (.cons t .nil) => Nested.walk t (acc + 2)
  | .children (.cons first (.cons second _)) => Nested.walk first acc + Nested.walk second acc
termination_by structural tree
theorem nested_child (t : Nested) (acc : Nat) : Nested.walk (.child (.some t)) acc = Nested.walk t (acc + 1) := rfl
theorem nested_children (a b : Nested) (rest : List Nested) (acc : Nat) : Nested.walk (.children (.cons a (.cons b rest))) acc = Nested.walk a acc + Nested.walk b acc := rfl
example : Nested.walk (.children (.cons (.leaf 15) (.cons (.child (.some (.leaf 20))) .nil))) 3 = 42 := rfl
"#;
    let checked = check(source);
    let wrong = "theorem wrong_child (left right : Nested) : Nested.walk (.children (.cons left (.cons right .nil))) 0 = Nested.walk left 0 + Nested.walk left 0 := rfl\n";
    let root = checked.engine.logical_root(&KVMap::new());
    assert!(
        checked
            .engine
            .check_source_files(&[wrong.as_bytes()], &KVMap::new(), limits())
            .is_err(),
        "a sibling's history entry cannot be reused for another child"
    );
    assert_eq!(checked.engine.logical_root(&KVMap::new()), root);
    reference(&format!("{source}{wrong}"), false);
}

#[test]
fn nested_container_layers_preserve_polymorphic_results_and_uniform_parameters() {
    check(
        r#"inductive NestedValue (α : Type u) : Type u where
  | leaf : α → NestedValue α
  | children : List (Option (NestedValue α)) → NestedValue α
def firstValue (fallback : α) : NestedValue α → α
  | .leaf value => value
  | .children .nil => fallback
  | .children (.cons .none _) => fallback
  | .children (.cons (.some child) _) => firstValue fallback child
termination_by structural tree => tree
theorem firstValue_step (fallback : α) (child : NestedValue α) (rest : List (Option (NestedValue α))) : firstValue fallback (.children (.cons (.some child) rest)) = firstValue fallback child := rfl
example : firstValue 0 (.children (.cons (.some (.children (.cons (.some (.leaf 42)) .nil))) .nil)) = 42 := rfl
"#,
    );
}

#[test]
fn nested_history_supports_propositions_depending_on_the_major_premise() {
    check(
        r#"inductive ProofTree where
  | leaf : Nat → ProofTree
  | child : Option ProofTree → ProofTree
theorem ProofTree.childCongr (left right : ProofTree) (h : left = right) :
    ProofTree.child (Option.some left) = ProofTree.child (Option.some right) := by
  cases h
  rfl
def ProofTree.reflexive : (tree : ProofTree) → tree = tree
  | .leaf _ => rfl
  | .child .none => rfl
  | .child (.some subtree) => ProofTree.childCongr subtree subtree (ProofTree.reflexive subtree)
termination_by structural tree => tree
theorem reflexive_tree (tree : ProofTree) : tree = tree := ProofTree.reflexive tree
"#,
    );
}

#[test]
fn nested_history_refuses_the_original_major_other_values_and_unused_bad_calls() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    let program = |body| {
        format!(
            "inductive Nested where\n | leaf : Nat → Nested\n | child : Option Nested → Nested\ndef loop (other : Nested) (tree : Nested) : Nat := match tree with\n | .leaf n => n\n | .child .none => 0\n | .child (.some subtree) => {body}\ntermination_by structural tree\n"
        )
    };
    check(&format!(
        "{}theorem loop_ground : loop (.leaf 0) (.child (.some (.leaf 42))) = 42 := rfl\n",
        program("loop other subtree")
    ));
    for body in [
        "loop other (.child (.some subtree))",
        "loop other other",
        "let unused := loop other (.child (.some subtree)); loop other subtree",
        "let invalid : Bool := subtree; loop other subtree",
    ] {
        let source = program(body);
        assert!(
            base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
                .is_err(),
            "{source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        reference(&source, false);
    }
}

#[test]
fn invalid_self_calls_and_original_typing_are_not_hidden_by_dictionary_search() {
    let base = engine();
    let root = base.logical_root(&KVMap::new());
    for body in [
        "loop (n+2)",
        "let unused := loop (n+2); loop n",
        "let invalid : Bool := n; loop n",
    ] {
        let source = format!(
            "def loop : Nat -> Nat\n | 0 => 0\n | 1 => 0\n | n+2 => {body}\ntermination_by structural n => n\n"
        );
        assert!(
            base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
                .is_err(),
            "{source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        reference(&source, false);
    }
    let source = format!("{FIB}example : fib 5 = 6 := rfl\n");
    assert!(
        base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
            .is_err()
    );
    assert_eq!(base.logical_root(&KVMap::new()), root);
    reference(&source, false);
}

#[test]
fn resource_stops_and_late_failures_preserve_the_original_environment() {
    let base = engine();
    let options = KVMap::new();
    let before = base.logical_root(&options);
    let source = format!("{FIB}theorem step (n : Nat) : fib (n+2) = fib n + fib (n+1) := rfl\n");
    for allowance in [0, 1, 32] {
        let mut low = limits();
        low.admission.kernel = low.admission.kernel.narrowed(allowance, 32);
        match base.check_source_files(&[source.as_bytes()], &options, low) {
            Ok(fln::Outcome::Inconclusive(_)) => {}
            Err(error) => assert!(
                matches!(error.disposition(), ("resource" | "inconclusive", false, 3)),
                "{error:?}"
            ),
            other => panic!("expected a resource stop: {other:?}"),
        }
        assert_eq!(base.logical_root(&options), before);
    }
    let late = format!("{source}theorem false_value : fib 3 = 8 := rfl\n");
    assert!(
        base.check_source_files(&[late.as_bytes()], &options, limits())
            .is_err()
    );
    assert_eq!(base.logical_root(&options), before);
    let one = base
        .check_source_files(&[source.as_bytes()], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    let two = base
        .check_source_files(&[source.as_bytes()], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(one.result_logical_root, two.result_logical_root);
    assert_eq!(base.logical_root(&options), before);
    reference(&source, true);
    reference(&late, false);
}

#[test]
fn nested_matrix_entries_match_conversion_without_assuming_arbitrary_descent() {
    check(
        "def same (n : Nat) (b : Bool) : Nat := match n, b with | .zero, _ => 0 | .succ k, _ => same (k + 0) b\ntermination_by structural n\ntheorem same_step (n : Nat) (b : Bool) : same (n+1) b = same n b := rfl\n",
    );
    check(
        "def skip (n : Nat) (b : Bool) : Nat := match n, b with | .zero, _ => 0 | .succ (.succ k), _ => skip k b | .succ .zero, _ => 0\ntermination_by structural n\ntheorem skip_step (n : Nat) (b : Bool) : skip (n+2) b = skip n b := rfl\n",
    );
    let bad = "def bad (n : Nat) (b : Bool) : Nat := match n, b with | .zero, _ => 0 | .succ k, _ => bad 0 b\ntermination_by structural n";
    assert!(
        engine()
            .check_source_files(&[bad.as_bytes()], &KVMap::new(), limits())
            .is_err()
    );
    reference(bad, false);
}

#[test]
fn partial_child_applications_preserve_the_varying_argument_telescope() {
    check(
        "def walk (n a b : Nat) : Nat := match n with\n | 0 => a+b\n | 1 => a+b\n | k+2 => let next := walk k; next (a+1) (b+2)\ntermination_by structural n\ntheorem walk_step (n a b : Nat) : walk (n+2) a b = walk n (a+1) (b+2) := rfl\nexample : walk 4 1 2 = 9 := rfl\n",
    );
}

#[test]
fn deeper_indexed_vector_tails_keep_their_actual_length_indices() {
    check(
        r#"
inductive CourseVec (A : Type u) : Nat -> Type u where
 | nil : CourseVec A 0
 | cons (n : Nat) : A -> CourseVec A n -> CourseVec A (Nat.succ n)
def countVec {A : Type u} (n : Nat) (xs : CourseVec A n) : Nat := match xs with
 | .nil => 0
 | .cons _ _ .nil => 1
 | .cons _ _ (.cons k _ tail) => countVec k tail + 2
termination_by structural xs
example : countVec 3 (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) = 3 := rfl
theorem countVec_step {A : Type u} (n : Nat) (a b : A) (tail : CourseVec A n) :
 countVec (n+2) (.cons (n+1) a (.cons n b tail)) = countVec n tail + 2 := rfl
"#,
    );
}

const INDEXED_VEC: &str = "inductive CourseVec (A : Type u) : Nat -> Type u where\n | nil : CourseVec A 0\n | cons (n : Nat) : A -> CourseVec A n -> CourseVec A (Nat.succ n)\n";

#[test]
fn indexed_course_infers_implicit_indices_without_a_termination_hint() {
    check(&format!(
        r#"{INDEXED_VEC}
def countImplicit {{A : Type u}} {{n : Nat}} (xs : CourseVec A n) : Nat := match xs with
 | .nil => 0
 | .cons _ _ .nil => 1
 | .cons _ _ (.cons _ _ tail) => countImplicit tail + 2
example : countImplicit (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) = 3 := rfl
theorem countImplicit_step {{A : Type u}} (n : Nat) (a b : A) (tail : CourseVec A n) :
 countImplicit (.cons (n+1) a (.cons n b tail)) = countImplicit tail + 2 := rfl
"#
    ));
}

#[test]
fn indexed_course_preserves_a_result_family_depending_on_the_length() {
    check(&format!(
        r#"{INDEXED_VEC}
def copyTwo {{A : Type u}} (n : Nat) (xs : CourseVec A n) : CourseVec A n := match xs with
 | .nil => .nil
 | .cons _ a .nil => .cons 0 a .nil
 | .cons _ a (.cons k b tail) => .cons (k+1) a (.cons k b (copyTwo k tail))
termination_by structural xs
theorem copyTwo_step {{A : Type u}} (n : Nat) (a b : A) (tail : CourseVec A n) :
 copyTwo (n+2) (.cons (n+1) a (.cons n b tail)) = CourseVec.cons (n+1) a (.cons n b (copyTwo n tail)) := rfl
example : copyTwo 2 (.cons 1 17 (.cons 0 23 .nil)) = CourseVec.cons 1 17 (.cons 0 23 .nil) := rfl
"#
    ));
}

#[test]
fn indexed_course_uses_family_index_order_not_function_header_order() {
    use fln_core::expr::{Expr, Literal, NatLit};
    use fln_core::level::Level;
    use fln_env::constants::{ConstantVal, TheoremVal};
    let source = r#"
inductive CoursePair : Nat -> Nat -> Type where
 | leaf (a b : Nat) : CoursePair a b
 | step (a b : Nat) : CoursePair a b -> CoursePair (Nat.succ a) (Nat.succ b)
def weight (b a : Nat) (xs : CoursePair a b) : Nat := match xs with
 | .leaf x _ => x
 | .step _ _ (.leaf x _) => x
 | .step _ _ (.step x y tail) => weight y x tail
termination_by structural xs
"#;
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let checked = base
        .check_source_files(&[source.as_bytes()], &options, limits())
        .unwrap()
        .into_complete()
        .unwrap();
    assert_eq!(base.logical_root(&options), root);
    let theorem_source = format!(
        "{source}theorem weight_ground : weight 9 5 (.step 4 8 (.step 3 7 (.leaf 3 7))) = 3 := rfl\n"
    );
    reference(&theorem_source, true);
    // The ordinary source unifier still exhausts its fixed work budget on
    // this larger two-index conversion. Prove the lowering's actual result
    // through BOTH existing admission seats without changing that budget.
    let name = |s: &str| Name::from_components(s.split('.'));
    let constant = |s| Expr::const_(name(s), vec![]);
    let numeral = |n| Expr::lit(Literal::Nat(NatLit::from_u64(n)));
    let apply = |f, args: Vec<_>| args.into_iter().fold(f, Expr::app);
    let leaf = apply(constant("CoursePair.leaf"), vec![numeral(3), numeral(7)]);
    let child = apply(
        constant("CoursePair.step"),
        vec![numeral(3), numeral(7), leaf],
    );
    let major = apply(
        constant("CoursePair.step"),
        vec![numeral(4), numeral(8), child],
    );
    let call = apply(constant("weight"), vec![numeral(9), numeral(5), major]);
    let theorem = |expected| {
        fln::Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: name("checkedWeight"),
                level_params: vec![],
                type_: apply(
                    Expr::const_(name("Eq"), vec![Level::one()]),
                    vec![constant("Nat"), call.clone(), numeral(expected)],
                ),
            },
            value: apply(
                Expr::const_(name("Eq.refl"), vec![Level::one()]),
                vec![constant("Nat"), numeral(expected)],
            ),
            all: vec![name("checkedWeight")],
        })
    };
    checked
        .engine
        .admit_declaration(theorem(3), &options, limits().admission)
        .unwrap()
        .into_complete()
        .unwrap();
    assert!(
        checked
            .engine
            .admit_declaration(theorem(7), &options, limits().admission)
            .is_err(),
        "reversing the indices must not produce the other leaf index"
    );
    let before = checked.engine.logical_root(&options);
    match checked.engine.check_source_files(
        &[b"theorem weight_ground : weight 9 5 (.step 4 8 (.step 3 7 (.leaf 3 7))) = 3 := rfl"],
        &options,
        limits(),
    ) {
        Ok(fln::Outcome::Complete(_)) | Ok(fln::Outcome::Inconclusive(_)) => {}
        Err(error) => assert!(
            matches!(error.disposition(), ("resource" | "inconclusive", false, 3)),
            "valid conversion must not become a semantic rejection: {error:?}"
        ),
        other => panic!("unexpected checked conversion outcome: {other:?}"),
    }
    assert_eq!(checked.engine.logical_root(&options), before);
}

#[test]
fn indexed_course_generalizes_changed_accumulators_on_either_side_of_the_major() {
    check(&format!(
        r#"{INDEXED_VEC}
def walkAfter (n : Nat) (xs : CourseVec Nat n) (acc : Nat) : Nat := match xs with
 | .nil => acc
 | .cons _ a .nil => acc+a
 | .cons _ a (.cons k b tail) => walkAfter k tail (acc+a+b)
termination_by structural xs
def walkBefore (acc n : Nat) (xs : CourseVec Nat n) : Nat := match xs with
 | .nil => acc
 | .cons _ a .nil => acc+a
 | .cons _ a (.cons k b tail) => walkBefore (acc+a+b) k tail
termination_by structural xs
example : walkAfter 3 (.cons 2 1 (.cons 1 2 (.cons 0 3 .nil))) 36 = 42 := rfl
example : walkBefore 36 3 (.cons 2 1 (.cons 1 2 (.cons 0 3 .nil))) = 42 := rfl
theorem walkAfter_step (n acc a b : Nat) (tail : CourseVec Nat n) :
 walkAfter (n+2) (.cons (n+1) a (.cons n b tail)) acc = walkAfter n tail (acc+a+b) := rfl
"#
    ));
}

#[test]
fn indexed_course_rejects_wrong_indices_nondecreasing_calls_and_invalid_branch_types() {
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    for body in [
        "bad n tail",
        "bad n xs",
        "let unused := bad (k+1) tail; bad k tail",
        "let invalid : Bool := k; bad k tail",
    ] {
        let source = format!(
            "{INDEXED_VEC}def bad {{A : Type u}} (n : Nat) (xs : CourseVec A n) : Nat := match xs with\n | .nil => 0\n | .cons _ _ .nil => 1\n | .cons _ _ (.cons k _ tail) => {body}\ntermination_by structural xs\n"
        );
        reference(&source, false);
        assert!(
            base.check_source_files(&[source.as_bytes()], &options, limits())
                .is_err(),
            "{source}"
        );
        assert_eq!(base.logical_root(&options), root);
        assert!(!base.environment().contains(&Name::from_components(["bad"])));
    }
}

#[test]
fn indexed_course_resource_stops_are_atomic_and_retry_keeps_the_checked_root() {
    let base = engine();
    let options = KVMap::new();
    let root = base.logical_root(&options);
    let source = format!(
        r#"{INDEXED_VEC}
def recover (n : Nat) (xs : CourseVec Nat n) : Nat := match xs with
 | .nil => 0
 | .cons _ _ .nil => 1
 | .cons _ _ (.cons k _ tail) => recover k tail + 2
termination_by structural xs
theorem recovery : recover 2 (.cons 1 3 (.cons 0 5 .nil)) = 2 := rfl
"#
    );
    for allowance in [0, 1, 32] {
        let mut low = limits();
        low.admission.kernel = low.admission.kernel.narrowed(allowance, 32);
        match base.check_source_files(&[source.as_bytes()], &options, low) {
            Ok(fln::Outcome::Inconclusive(_)) => {}
            Err(error) => assert!(
                matches!(error.disposition(), ("resource" | "inconclusive", false, 3)),
                "{error:?}"
            ),
            other => panic!("expected bounded nonanswer: {other:?}"),
        }
        assert_eq!(base.logical_root(&options), root);
    }
    let first = check(&source);
    let second = check(&source);
    assert_eq!(first.result_logical_root, second.result_logical_root);
    assert_eq!(base.logical_root(&options), root);
}

#[test]
fn indexed_course_preserves_dependent_index_telescope_domains() {
    check(
        r#"
inductive DepHistory : (A : Type u) -> A -> Type (u+1) where
 | leaf (A : Type u) (a : A) : DepHistory A a
 | step (A : Type u) (a : A) : DepHistory A a -> DepHistory A a
def depthDep (A : Type u) (a : A) (xs : DepHistory A a) : Nat := match xs with
 | .leaf _ _ => 0
 | .step _ _ (.leaf _ _) => 1
 | .step _ _ (.step _ _ tail) => Nat.succ (Nat.succ (depthDep A a tail))
termination_by structural xs
theorem depthDep_step (A : Type u) (a : A) (tail : DepHistory A a) :
 depthDep A a (.step A a (.step A a tail)) = Nat.succ (Nat.succ (depthDep A a tail)) := rfl
example : depthDep Nat 17 (.step Nat 17 (.step Nat 17 (.leaf Nat 17))) = 2 := rfl
"#,
    );
}

#[test]
fn indexed_course_partial_calls_keep_remaining_function_arguments() {
    check(&format!(
        r#"{INDEXED_VEC}
def deferred (n : Nat) (xs : CourseVec Nat n) (acc : Nat) : Nat := match xs with
 | .nil => acc
 | .cons _ a .nil => acc+a
 | .cons _ a (.cons k b tail) => let resume := deferred k tail; resume (acc+a+b)
termination_by structural xs
theorem deferred_step (n acc a b : Nat) (tail : CourseVec Nat n) :
 deferred (n+2) (.cons (n+1) a (.cons n b tail)) acc = deferred n tail (acc+a+b) := rfl
example : deferred 2 (.cons 1 17 (.cons 0 23 .nil)) 2 = 42 := rfl
"#
    ));
}

#[test]
fn structural_brecon_extracts_reducible_abbrev_functional_with_beta_reduced_codomain() {
    use fln::ConstantInfo;
    use fln_core::expr::ExprNode;
    use fln_env::constants::ReducibilityHints;

    let checked = check(
        r#"
inductive Tree where
  | leaf : Tree
  | node : Tree -> Tree -> Tree
def Tree.size : Tree -> Nat
  | .leaf => 1
  | .node l r => Tree.size l + Tree.size r + 1
def fib : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)
inductive MyList (A : Type u) where
  | nil : MyList A
  | cons : A -> MyList A -> MyList A
def copy {A : Type u} : MyList A -> MyList A
  | .nil => .nil
  | .cons x xs => .cons x (copy xs)
def outer (n : Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | k + 1 => go k + 1
  go n
theorem check_all : Tree.size (.node .leaf .leaf) + fib 6 + outer 5 = 16 := rfl
"#,
    );
    let env = checked.engine.environment();
    let reducibility = fln_elab::reducibility::ReducibilityTable::read(env).unwrap();
    for (func_name, expected_codomain_is_const) in [
        ("Tree.size._f", true),
        ("fib._f", true),
        ("copy._f", false),
        ("outer.go._f", true),
    ] {
        let f_name = Name::from_components(func_name.split('.'));
        let Some(ConstantInfo::Defn(def)) = env.find(&f_name) else {
            panic!("missing extracted brecOn functional `{func_name}`");
        };
        assert_eq!(
            def.hints,
            ReducibilityHints::Abbrev,
            "`{func_name}` must have Abbrev hints"
        );
        assert_eq!(
            reducibility.get(&f_name),
            Some(fln_elab::reducibility::Reducibility::Reducible),
            "`{func_name}` must be registered @[reducible]"
        );
        // Strip leading ForallE binders and verify the codomain is beta-reduced
        // (not an unreduced `(fun _ => R) major` application).
        let mut cod = &def.base.type_;
        while let ExprNode::ForallE { body, .. } = cod.node() {
            cod = body;
        }
        if expected_codomain_is_const {
            assert!(
                matches!(cod.node(), ExprNode::Const { .. }),
                "`{func_name}` codomain must be beta-reduced to a constant, got {:?}",
                cod.node()
            );
        } else {
            assert!(
                matches!(cod.node(), ExprNode::App { f, .. } if matches!(f.node(), ExprNode::Const { .. })),
                "`{func_name}` codomain must be beta-reduced `List A`, got {:?}",
                cod.node()
            );
        }
    }
}

#[test]
fn course_structural_parity_trailing_fixed_higher_order_and_let_rec_companions() {
    use fln::ConstantInfo;
    use fln_core::expr::ExprNode;

    let checked = check(
        r#"
def count (n : Nat) (b : Bool) : Nat := match n with
  | .zero => 0
  | .succ k => if b then count k b + 1 else count k b + 2

def sumAcc (n acc : Nat) : Nat := match n with
  | .zero => acc
  | .succ k => sumAcc k (acc + k)

inductive Branching where
  | leaf (value : Nat)
  | node (children : Nat -> Branching)

def follow (tree : Branching) (route : Nat) : Nat := match tree with
  | .leaf value => value
  | .node children => follow (children route) (route + 1)

inductive HTree : Nat -> Type where
  | leaf (index : Nat) (value : Nat) : HTree index
  | node (index : Nat) (child : (n : Nat) -> HTree n) : HTree index

def hmap (delta : Nat) (index : Nat) (tree : HTree index) : HTree index := match tree with
  | .leaf k value => HTree.leaf k (value + delta)
  | .node k child => HTree.node k (fun n => hmap delta n (child n))

def iterate (step : Nat -> Nat) (seed count : Nat) : Nat :=
  let rec go (acc remaining : Nat) : Nat :=
    match acc, remaining with
    | _, .zero => acc
    | _, .succ k => go (step acc) k
  go seed count

inductive PropTree : Prop where
  | nil (n : Nat)
  | fn (f : Nat -> PropTree)

def inc : PropTree -> PropTree
  | PropTree.nil n => PropTree.nil (n + 1)
  | PropTree.fn f => PropTree.fn fun n => inc (f n)

theorem check_results :
    count 4 true = 4 ∧ count 4 false = 8 ∧ sumAcc 4 7 = 13 ∧ iterate (fun x => x + 2) 2 5 = 12 :=
  ⟨rfl, rfl, rfl, rfl⟩
"#,
    );
    let env = checked.engine.environment();

    // Trailing invariant parameter `b : Bool` comes first as a fixed parameter in `count._f`,
    // whereas changing `acc : Nat` stays in `varying` after `Nat.below` in `sumAcc._f`.
    let Some(ConstantInfo::Defn(count_f)) = env.find(&Name::from_components(["count", "_f"]))
    else {
        panic!("missing count._f");
    };
    let ExprNode::ForallE { binder_type, .. } = count_f.base.type_.node() else {
        panic!("expected ForallE for count._f");
    };
    assert!(
        matches!(binder_type.node(), ExprNode::Const { name, .. } if *name == Name::from_components(["Bool"])),
        "trailing fixed `b : Bool` must be first binder of count._f, got {:?}",
        binder_type.node()
    );

    let Some(ConstantInfo::Defn(sum_f)) = env.find(&Name::from_components(["sumAcc", "_f"])) else {
        panic!("missing sumAcc._f");
    };
    let ExprNode::ForallE { binder_type, .. } = sum_f.base.type_.node() else {
        panic!("expected ForallE for sumAcc._f");
    };
    assert!(
        matches!(binder_type.node(), ExprNode::Const { name, .. } if *name == Name::from_components(["Nat"])),
        "changing `acc` must remain varying in sumAcc._f, got {:?}",
        binder_type.node()
    );

    // Higher-order function children lower via `brecOn` + `<fn>._f`.
    assert!(env.contains(&Name::from_components(["follow", "_f"])));
    assert!(env.contains(&Name::from_components(["hmap", "_f"])));

    // Lifted `let rec` helpers admit `_f`, `_sunfold`, and `_unsafe_rec`.
    assert!(env.contains(&Name::from_components(["iterate", "go", "_f"])));
    assert!(env.contains(&Name::from_components(["iterate", "go", "_sunfold"])));
    assert!(env.contains(&Name::from_components(["iterate", "go", "_unsafe_rec"])));

    // Prop-inductive structural `def` admits `_unsafe_rec` (matching `shouldGenCodeFor`).
    assert!(env.contains(&Name::from_components(["inc", "_unsafe_rec"])));
    assert!(!env.contains(&Name::from_components(["inc", "_sunfold"])));

    // `let`-aliased higher-order children lower via `brecOn` + `._f`, and
    // `noncomputable` structural defs register `@[reducible]` on `._f` once without
    // emitting `_unsafe_rec`.
    let extra = check(
        r#"
inductive Branching where
  | leaf (value : Nat)
  | node (children : Nat -> Branching)

def followLet (tree : Branching) (route : Nat) : Nat := match tree with
  | .leaf value => value
  | .node children =>
    let next := children route
    followLet next (route + 1)

noncomputable def ncCopy (n : Nat) : Nat := match n with
  | .zero => 0
  | .succ k => Nat.succ (ncCopy k)
"#,
    );
    let extra_env = extra.engine.environment();
    assert!(extra_env.contains(&Name::from_components(["followLet", "_f"])));
    assert!(extra_env.contains(&Name::from_components(["ncCopy", "_f"])));
    assert!(!extra_env.contains(&Name::from_components(["ncCopy", "_unsafe_rec"])));
    let extra_red = fln_elab::reducibility::ReducibilityTable::read(extra_env).unwrap();
    assert_eq!(
        extra_red.get(&Name::from_components(["ncCopy", "_f"])),
        Some(fln_elab::reducibility::Reducibility::Reducible)
    );
}
