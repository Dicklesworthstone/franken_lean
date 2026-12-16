//! Ordinary mutual blocks must publish a complete, dependency-ordered safe batch.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, SourceCheckLimits};

fn engine() -> (Engine, EngineAdmissionLimits) {
    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024));
    (
        Engine::with_source_seed(limits)
            .unwrap()
            .into_complete()
            .unwrap(),
        limits,
    )
}
fn check(source: &str) -> Engine {
    oracle(source, true);
    let (engine, limits) = engine();
    engine
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .expect("both checkers complete")
        .engine
}

fn below_engine() -> (Engine, EngineAdmissionLimits) {
    // User inductives generate below/brecOn when the seed has the product type
    // needed by their dictionaries. Reference already provides this declaration.
    let (base, limits) = engine();
    let base = base
        .check_source_files(
            &[b"structure Prod (A : Type u) (B : Type v) where\n fst : A\n snd : B\n"],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    (base, limits)
}

fn check_below(source: &str) -> Engine {
    oracle(source, true);
    let (base, limits) = below_engine();
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits),
    )
    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
    .into_complete()
    .expect("both checkers complete")
    .engine
}

const MUTUAL_VEC: &str = r#"
inductive MutualVec (A : Type u) : Nat -> Type u where
 | nil : MutualVec A 0
 | cons (n : Nat) : A -> MutualVec A n -> MutualVec A (Nat.succ n)
"#;

const MUTUAL_FOREST: &str = r#"
mutual
 inductive FamilyTree where
  | leaf : Nat -> FamilyTree
  | node : FamilyForest -> FamilyTree
 inductive FamilyForest where
  | nil : FamilyForest
  | cons : FamilyTree -> FamilyForest -> FamilyForest
end
"#;

const NESTED_ROSE: &str = r#"
inductive Children (A : Type) where
 | nil
 | cons : A -> Children A -> Children A
inductive Rose where
 | node : Children Rose -> Rose
"#;

#[test]
fn mutual_structural_routes_nested_children_to_their_own_motive() {
    for hint in ["", "\n termination_by structural value"] {
        let rose = format!(
            r#" def roseSize (value : Rose) : Nat := match value with
  | .node children => childrenSize children + 1
{hint}"#
        );
        let children = format!(
            r#" def childrenSize (value : Children Rose) : Nat := match value with
  | .nil => 0
  | .cons child rest => roseSize child + childrenSize rest
{hint}"#
        );
        for (first, second) in [(&rose, &children), (&children, &rose)] {
            let source = format!(
                r#"{NESTED_ROSE}
mutual
{first}
{second}
end
example (xs : Children Rose) : roseSize (.node xs) = childrenSize xs + 1 := rfl
example (x : Rose) (xs : Children Rose) :
 childrenSize (.cons x xs) = roseSize x + childrenSize xs := rfl
example : childrenSize .nil = 0 := rfl
example : roseSize (.node (.cons (.node .nil) .nil)) = 2 := rfl
"#
            );
            let base = check_below(&source);
            run(
                &base,
                "#eval roseSize (.node (.cons (.node .nil) .nil))",
                "2",
            );
        }
    }
}

#[test]
fn mutual_structural_equations_are_lazy_and_prove_the_source_branches() {
    let source = format!(
        r#"{NESTED_ROSE}
mutual
 def roseSize (value : Rose) : Nat := match value with
  | .node children => childrenSize children + 1
 def childrenSize : Children Rose → Nat
  | .nil => 0
  | .cons child rest => roseSize child + childrenSize rest
end
"#
    );
    let base = check_below(&source);
    let before = base.logical_root(&KVMap::new());
    let (_, limits) = engine();
    let check_next = |text: &str| {
        base.check_source_files(
            &[text.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
    };
    for (proof, expected, absent) in [
        (
            "theorem step (x : Rose) (xs : Children Rose) :
 childrenSize (.cons x xs) = roseSize x + childrenSize xs := childrenSize.eq_2 x xs",
            "childrenSize.eq_2",
            "roseSize.eq_1",
        ),
        (
            "theorem step (xs : Children Rose) :
 roseSize (.node xs) = childrenSize xs + 1 := by rw [roseSize]",
            "roseSize.eq_1",
            "childrenSize.eq_1",
        ),
    ] {
        oracle(&format!("{source}{proof}"), true);
        let after = check_next(proof).unwrap().into_complete().unwrap().engine;
        for label in [expected, "step"] {
            assert!(matches!(
                after.environment().find(&name(label)),
                Some(fln_env::constants::ConstantInfo::Thm(_))
            ));
        }
        assert!(!after.environment().contains(&name(absent)));
        assert!(!base.environment().contains(&name(expected)));
    }
    let bad = "theorem bad (x : Rose) (xs : Children Rose) :
 childrenSize (.cons x xs) = roseSize x := childrenSize.eq_2 x xs";
    oracle(&format!("{source}{bad}"), false);
    let error = check_next(bad).expect_err("a different right-hand side");
    assert_eq!(error.disposition(), ("elaboration", false, 1), "{error:?}");
    assert_eq!(base.logical_root(&KVMap::new()), before);
}

#[test]
fn mutual_structural_nested_and_function_valued_children_share_the_dictionary() {
    check_below(
        r#"
inductive Branches (A : Type u) : Type u where
 | nil
 | cons : A -> Branches A -> Branches A
inductive RTree (A : Type u) : Type u where
 | node : A -> (Bool -> RTree A) -> Branches (RTree A) -> RTree A
mutual
 def treeSize.{u} {A : Type u} (value : RTree A) : Nat := match value with
  | .node _ f xs => 1 + treeSize (f true) + treeSize (f false) + branchSize xs
 termination_by structural value
 def branchSize.{u} {A : Type u} (value : Branches (RTree A)) : Nat := match value with
  | .nil => 0
  | .cons child rest => treeSize child + branchSize rest
 termination_by structural value
end
example (A : Type u) (a : A) (f : Bool -> RTree A) (xs : Branches (RTree A)) :
 treeSize (.node a f xs) = 1 + treeSize (f true) + treeSize (f false) + branchSize xs := rfl
example (A : Type u) (x : RTree A) (xs : Branches (RTree A)) :
 branchSize (.cons x xs) = treeSize x + branchSize xs := rfl

mutual
def RTree.map (f : α → β) : RTree α → RTree β
  | .node x t ts => .node (f x) (fun b => (t b).map f) (map_aux f ts)
def RTree.map_aux (f : α → β) : Branches (RTree α) → Branches (RTree β)
  | _root_.Branches.nil => .nil
  | .cons t ts => .cons (t.map f) (map_aux f ts)
end
example (f : α → β) (x : RTree α) (xs : Branches (RTree α)) :
 RTree.map_aux f (.cons x xs) = .cons (x.map f) (RTree.map_aux f xs) := rfl
"#,
    );
}

#[test]
fn nested_dictionary_cannot_authorize_a_reconstructed_parent() {
    let rose = r#" def badRose (value : Rose) : Nat := match value with
  | .node children => badChildren children
 termination_by structural value"#;
    let children = r#" def badChildren (value : Children Rose) : Nat := badRose (.node value)
 termination_by structural value"#;
    let (base, limits) = below_engine();
    let before = base.logical_root(&KVMap::new());
    for (first, second) in [(rose, children), (children, rose)] {
        let source = format!("{NESTED_ROSE}\nmutual\n{first}\n{second}\nend\n");
        oracle(&source, false);
        let result = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        );
        let error = result.expect_err("a reconstructed parent must be refused");
        assert_eq!(error.disposition(), ("elaboration", false, 1), "{error:?}");
        assert_eq!(base.logical_root(&KVMap::new()), before);
        for label in [
            "badRose",
            "badChildren",
            "badRose._mutual",
            "badChildren._mutual",
        ] {
            assert!(!base.environment().contains(&name(label)));
        }
    }
}

const INDEXED_FOREST: &str = r#"
mutual
 inductive BTree : Nat → Type where
  | leaf : BTree 0
  | node {n : Nat} : BForest n → BTree (n+1)
 inductive BForest : Nat → Type where
  | nil : BForest 0
  | cons {n : Nat} : BTree n → BForest n → BForest (n+1)
end
"#;

#[test]
fn indexed_mutual_siblings_reduce_on_their_own_indices() {
    let source = format!(
        "{INDEXED_FOREST}{}",
        r#"
mutual
 def treeWeight {n : Nat} (x : BTree n) : Nat := match x with
  | .leaf => 1
  | .node xs => forestWeight xs + 1
 termination_by structural x
 def forestWeight {n : Nat} (x : BForest n) : Nat := match x with
  | .nil => 0
  | .cons t ts => treeWeight t + forestWeight ts
 termination_by structural x
end
example : treeWeight (.node (.cons .leaf .nil)) = 2 := rfl
example {n : Nat} (xs : BForest n) : treeWeight (.node xs) = forestWeight xs + 1 := rfl
"#,
    );
    let base = check_below(&source);
    run(&base, "#eval treeWeight (.node (.cons .leaf .nil))", "2");
}

#[test]
fn indexed_sibling_without_source_members_still_binds_its_indices() {
    let source = format!(
        "{INDEXED_FOREST}{}",
        r#"
mutual
 def firstDepth {n : Nat} (x : BTree n) : Nat := match x with
  | .leaf => 1
  | .node xs => match xs with
   | .nil => 0
   | .cons t _ => secondDepth t + 1
 termination_by structural x
 def secondDepth {n : Nat} (x : BTree n) : Nat := match x with
  | .leaf => 2
  | .node xs => match xs with
   | .nil => 0
   | .cons t _ => firstDepth t + 1
 termination_by structural x
end
example : firstDepth (.node (.cons .leaf .nil)) = 3 := rfl
"#,
    );
    check_below(&source);
}

#[test]
fn indexed_dictionary_rejects_a_reconstructed_parent() {
    let source = format!(
        "{INDEXED_FOREST}{}",
        r#"
mutual
 def badTree {n : Nat} (x : BTree n) : Nat := match x with
  | .leaf => 0
  | .node xs => badForest xs
 termination_by structural x
 def badForest {n : Nat} (xs : BForest n) : Nat := badTree (.node xs)
 termination_by structural xs
end
"#,
    );
    oracle(&source, false);
    let (base, limits) = below_engine();
    let root = base.logical_root(&KVMap::new());
    let error = base
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .expect_err("the parent is not an entry in its child's dictionary");
    assert_eq!(error.disposition(), ("elaboration", false, 1), "{error:?}");
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn indexed_nested_motives_follow_the_recursor_telescope() {
    check_below(
        r#"
inductive Items (A : Type u) : Nat → Bool → Type u where
 | nil : Items A 0 false
 | cons {n : Nat} {b : Bool} : A → Items A n b → Items A (n+1) true
inductive Tree (A : Type u) : Bool → Nat → Type u where
 | node (b : Bool) (n : Nat) : A → (Bool → Nat → Items (Tree A true 5) n b) → Tree A true (n+1)

mutual
 def Tree.size : Tree α b n → Nat
  | .node _ _ _ f => 1 + sizeAux (f false 0)
 termination_by structural x => x
 def Tree.sizeAux : Items (Tree α true 5) n b → Nat
  | .nil => 0
  | .cons t ts => t.size + sizeAux ts
 termination_by structural x => x
end
example (a : Nat) : Tree.size (.node false 0 a (fun _ _ => .nil)) = 1 := rfl
example (b : Bool) (n : Nat) (a : Nat) (f : Bool → Nat → Items (Tree Nat true 5) n b) :
 (Tree.node b n a f).size = 1 + Tree.sizeAux (f false 0) := Tree.size.eq_1 b n a f
example (n : Nat) (b : Bool) (xs : Items (Tree Nat true 5) n b) (t : Tree Nat true 5) :
 Tree.sizeAux (.cons t xs) = t.size + Tree.sizeAux xs := rfl
"#,
    );
}

#[test]
fn mutual_structural_crosses_mutually_inductive_families() {
    for hint in ["", "\n termination_by structural value"] {
        let source = format!(
            r#"{MUTUAL_FOREST}
mutual
 def treeSize (value : FamilyTree) : Nat := match value with
  | .leaf _ => 1
  | .node children => forestSize children + 1
{hint}
 def forestSize (value : FamilyForest) : Nat := match value with
  | .nil => 0
  | .cons child rest => treeSize child + forestSize rest
{hint}
end
example : treeSize (.node (.cons (.leaf 7) (.cons (.node .nil) .nil))) = 3 := rfl
example : forestSize (.cons (.leaf 7) (.cons (.node .nil) .nil)) = 2 := rfl
example (children : FamilyForest) : treeSize (.node children) = forestSize children + 1 := rfl
example (child : FamilyTree) (rest : FamilyForest) :
 forestSize (.cons child rest) = treeSize child + forestSize rest := rfl
"#
        );
        let base = check_below(&source);
        run(
            &base,
            "#eval treeSize (.node (.cons (.leaf 7) (.cons (.node .nil) .nil)))",
            "3",
        );
        run(
            &base,
            "#eval forestSize (.cons (.leaf 7) (.cons (.node .nil) .nil))",
            "2",
        );
        for label in ["treeSize", "forestSize"] {
            let Some(fln_env::constants::ConstantInfo::Defn(definition)) =
                base.environment().find(&name(label))
            else {
                panic!("checked structurally recursive definition");
            };
            assert_eq!(
                definition.safety,
                fln_env::constants::DefinitionSafety::Safe
            );
            assert_ne!(
                definition.hints,
                fln_env::constants::ReducibilityHints::Opaque
            );
        }
    }
}

#[test]
fn mutual_structural_packs_members_within_their_own_polymorphic_family() {
    let base = check_below(
        r#"
mutual
 inductive PolyTree (A : Type u) where
  | leaf : A -> PolyTree A
  | node : PolyForest A -> PolyTree A
 inductive PolyForest (A : Type u) where
  | nil : PolyForest A
  | cons : PolyTree A -> PolyForest A -> PolyForest A
end
mutual
 def treeLeft.{u} {A : Type u} (value : PolyTree A) : Nat := match value with
  | .leaf _ => 1
  | .node children => forestWeight children + 1
 termination_by structural value
 def forestWeight.{u} {A : Type u} (value : PolyForest A) : Nat := match value with
  | .nil => 0
  | .cons child rest => treeLeft child + treeRight child + forestWeight rest
 termination_by structural value
 def treeRight.{u} {A : Type u} (value : PolyTree A) : Nat := match value with
  | .leaf _ => 2
  | .node children => forestWeight children + 2
 termination_by structural value
end
example : treeLeft (.node (.cons (.leaf 7) .nil)) = 4 := rfl
example : treeRight (.node (.cons (.leaf 7) .nil)) = 5 := rfl
example : forestWeight (.cons (.leaf 7) .nil) = 3 := rfl
example (A : Type u) (child : PolyTree A) (rest : PolyForest A) :
 forestWeight (.cons child rest) = treeLeft child + treeRight child + forestWeight rest := rfl
"#,
    );
    run(&base, "#eval treeLeft (.node (.cons (.leaf 7) .nil))", "4");
    run(&base, "#eval treeRight (.node (.cons (.leaf 7) .nil))", "5");
    run(&base, "#eval forestWeight (.cons (.leaf 7) .nil)", "3");
}

#[test]
fn mutual_structural_keeps_descendants_through_an_unused_sibling_motive() {
    let source = format!(
        r#"{MUTUAL_FOREST}
mutual
 def leftDepth (value : FamilyTree) : Nat := match value with
  | .leaf _ => 1
  | .node children => match children with
    | .nil => 0
    | .cons child _ => rightDepth child + 1
 termination_by structural value
 def rightDepth (value : FamilyTree) : Nat := match value with
  | .leaf _ => 2
  | .node children => match children with
    | .nil => 0
    | .cons child _ => leftDepth child + 1
 termination_by structural value
end
example : leftDepth (.node (.cons (.leaf 7) .nil)) = 3 := rfl
example : rightDepth (.node (.cons (.leaf 7) .nil)) = 2 := rfl
"#
    );
    let base = check_below(&source);
    run(&base, "#eval leftDepth (.node (.cons (.leaf 7) .nil))", "3");
    run(
        &base,
        "#eval rightDepth (.node (.cons (.leaf 7) .nil))",
        "2",
    );
}

#[test]
fn mutual_structural_sibling_dictionaries_do_not_hide_nondecreasing_calls() {
    let (base, limits) = below_engine();
    let root = base.logical_root(&KVMap::new());
    for definition in [
        r#"
mutual
 def badTree (value : FamilyTree) : Nat := match value with
  | .leaf _ => 0
  | .node children => badForest children
 termination_by structural value
 def badForest (value : FamilyForest) : Nat := badTree (.node value)
 termination_by structural value
end
"#,
        r#"
mutual
 def badTree (fallback : FamilyTree) (value : FamilyTree) : Nat := match value with
  | .leaf _ => 0
  | .node children => badForest fallback children
 termination_by structural value
 def badForest (fallback : FamilyTree) (value : FamilyForest) : Nat :=
  badTree fallback fallback
 termination_by structural value
end
"#,
        r#"
mutual
 def badTree (value : FamilyTree) : Nat := match value with
  | .leaf _ => 0
  | .node children => let invalid : Bool := badForest children; 0
 termination_by structural value
 def badForest (value : FamilyForest) : Nat := match value with
  | .nil => 0
  | .cons child rest => badTree child + badForest rest
 termination_by structural value
end
"#,
    ] {
        let source = format!("{MUTUAL_FOREST}\n{definition}");
        oracle(&source, false);
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .is_err(),
            "invalid mutual-family recursion must not be admitted: {source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        for label in [
            "FamilyTree",
            "FamilyForest",
            "badTree",
            "badForest",
            "badTree._mutual",
        ] {
            assert!(!base.environment().contains(&name(label)));
        }
    }
}

#[test]
fn mutual_structural_generalizes_implicit_indices_and_dependent_results() {
    let source = format!(
        "{MUTUAL_VEC}\n{}",
        r#"
mutual
 def vecLeft.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons _ _ tail => vecRight tail + 1
 def vecRight.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons _ _ tail => vecLeft tail + 2
end
mutual
 def vecCopyLeft.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : MutualVec A n := match xs with
  | .nil => .nil
  | .cons k a tail => .cons k a (vecCopyRight tail)
 def vecCopyRight.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : MutualVec A n := match xs with
  | .nil => .nil
  | .cons k a tail => .cons k a (vecCopyLeft tail)
end
example : vecLeft (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) = 4 := rfl
example : vecRight (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) = 5 := rfl
example : vecCopyLeft (.cons 1 11 (.cons 0 22 .nil)) = MutualVec.cons 1 11 (MutualVec.cons 0 22 MutualVec.nil) := rfl
example : vecCopyRight (.cons 1 11 (.cons 0 22 .nil)) = MutualVec.cons 1 11 (MutualVec.cons 0 22 MutualVec.nil) := rfl
example (A : Type u) (n : Nat) (a : A) (tail : MutualVec A n) :
 vecLeft (.cons n a tail) = vecRight tail + 1 := rfl
example (A : Type u) (n : Nat) (a : A) (tail : MutualVec A n) :
 vecCopyLeft (.cons n a tail) = MutualVec.cons n a (vecCopyRight tail) := rfl
"#
    );
    let base = check_below(&source);
    run(
        &base,
        "#eval vecLeft (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil)))",
        "4",
    );
    run(
        &base,
        "#eval vecRight (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil)))",
        "5",
    );
    run(
        &base,
        "#eval vecLeft (vecCopyLeft (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))))",
        "4",
    );
    run(
        &base,
        "#eval vecRight (vecCopyRight (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))))",
        "5",
    );
}

#[test]
fn mutual_structural_generalizes_varying_accumulator_before_major() {
    for hint in ["", "\n termination_by structural n"] {
        let source = format!(
            r#"
mutual
 def beforeLeft (acc n : Nat) : Nat := match n with
  | 0 => acc
  | k+1 => beforeRight (acc+1) k{hint}
 def beforeRight (acc n : Nat) : Nat := match n with
  | 0 => acc
  | k+1 => beforeLeft (acc+2) k{hint}
end
example : beforeLeft 10 3 = 14 := rfl
example : beforeRight 10 3 = 15 := rfl
example (acc n : Nat) : beforeLeft acc (n+1) = beforeRight (acc+1) n := rfl
example (acc n : Nat) : beforeRight acc (n+1) = beforeLeft (acc+2) n := rfl
"#
        );
        let base = check(&source);
        run(&base, "#eval beforeLeft 10 3", "14");
        run(&base, "#eval beforeRight 10 3", "15");
    }
}

#[test]
fn mutual_structural_generalizes_higher_order_arguments_with_mixed_binder_styles() {
    let base = check(
        r#"
mutual
 def functionLeft {f : Nat -> Nat} (n : Nat) : Nat := match n with
  | 0 => f 0
  | k+1 => functionRight (fun x => f (x+1)) k
 def functionRight (f : Nat -> Nat) (n : Nat) : Nat := match n with
  | 0 => f 0
  | k+1 => functionLeft (f := fun x => f (x+2)) k
end
example : functionLeft (f := fun x => x+10) 3 = 14 := rfl
example : functionRight (fun x => x+10) 3 = 15 := rfl
example (f : Nat -> Nat) (n : Nat) :
 functionLeft (f := f) (n+1) = functionRight (fun x => f (x+1)) n := rfl
"#,
    );
    run(&base, "#eval functionLeft (f := fun x => x+10) 3", "14");
    run(&base, "#eval functionRight (fun x => x+10) 3", "15");
}

#[test]
fn mutual_structural_generalizes_heterogeneous_argument_types() {
    for hint in ["", "\n termination_by structural n"] {
        let source = format!(
            r#"
mutual
 def heterogeneousLeft {{f : Nat -> Nat}} (n : Nat) : Nat := match n with
  | 0 => f 0
  | k+1 => heterogeneousRight (f 1) k{hint}
 def heterogeneousRight (acc n : Nat) : Nat := match n with
  | 0 => acc
  | k+1 => heterogeneousLeft (f := fun x => acc+x+2) k{hint}
end
example : heterogeneousLeft (f := fun x => x+10) 3 = 14 := rfl
example : heterogeneousRight 10 3 = 15 := rfl
example (f : Nat -> Nat) (n : Nat) :
 heterogeneousLeft (f := f) (n+1) = heterogeneousRight (f 1) n := rfl
example (acc n : Nat) :
 heterogeneousRight acc (n+1) = heterogeneousLeft (f := fun x => acc+x+2) n := rfl
"#
        );
        let base = check(&source);
        run(
            &base,
            "#eval heterogeneousLeft (f := fun x => x+10) 3",
            "14",
        );
        run(&base, "#eval heterogeneousRight 10 3", "15");
    }
}

#[test]
fn mutual_structural_generalizes_each_members_dependent_telescope() {
    let source = format!(
        "{MUTUAL_VEC}\n{}",
        r#"
mutual
 def dependentBeforeLeft.{u} {A : Type u} {n : Nat} (seed : Nat) (_h : seed = seed) (xs : MutualVec A n) : Nat := match xs with
  | .nil => seed
  | .cons _ _ tail => dependentBeforeRight (fun x => seed+x+1) rfl tail
 termination_by structural xs
 def dependentBeforeRight.{u} {A : Type u} {n : Nat} (f : Nat -> Nat) (_h : f = f) (xs : MutualVec A n) : Nat := match xs with
  | .nil => f 0
  | .cons _ _ tail => dependentBeforeLeft (f 2) rfl tail
 termination_by structural xs
end
example : dependentBeforeLeft 10 rfl (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) = 14 := rfl
example : dependentBeforeRight (fun x => x+10) rfl (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) = 15 := rfl
example (A : Type u) (n seed : Nat) (a : A) (tail : MutualVec A n) :
 dependentBeforeLeft seed rfl (.cons n a tail) = dependentBeforeRight (fun x => seed+x+1) rfl tail := rfl
example (A : Type u) (n : Nat) (f : Nat -> Nat) (a : A) (tail : MutualVec A n) :
 dependentBeforeRight f rfl (.cons n a tail) = dependentBeforeLeft (f 2) rfl tail := rfl
"#
    );
    let base = check_below(&source);
    run(
        &base,
        "#eval dependentBeforeLeft 10 rfl (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil)))",
        "14",
    );
    run(
        &base,
        "#eval dependentBeforeRight (fun x => x+10) rfl (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil)))",
        "15",
    );
}

#[test]
fn mutual_structural_heterogeneous_arguments_preserve_termination_and_typing() {
    let (base, limits) = engine();
    let root = base.logical_root(&KVMap::new());
    for body in [
        "badHeterogeneousRight (f 1) (k+1)",
        "let unused := badHeterogeneousRight (f 1) (k+1); badHeterogeneousRight (f 1) k",
        "let invalid : Bool := f 0; badHeterogeneousRight (f 1) k",
        "badHeterogeneousRight f k",
    ] {
        let source = format!(
            r#"
mutual
 def badHeterogeneousLeft (f : Nat -> Nat) (n : Nat) : Nat := match n with
  | 0 => f 0
  | k+1 => {body}
 termination_by structural n
 def badHeterogeneousRight (acc n : Nat) : Nat := match n with
  | 0 => acc
  | k+1 => badHeterogeneousLeft (fun x => acc+x+2) k
 termination_by structural n
end
"#
        );
        oracle(&source, false);
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .is_err(),
            "invalid heterogeneous component must not be admitted: {source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        for label in [
            "badHeterogeneousLeft",
            "badHeterogeneousRight",
            "badHeterogeneousLeft._mutual",
        ] {
            assert!(!base.environment().contains(&name(label)));
        }
    }
}

#[test]
fn mutual_structural_generalizes_dependent_arguments_between_reordered_indices() {
    let base = check_below(
        r#"
inductive GeneralizedGrid : Nat -> Nat -> Type where
 | empty : GeneralizedGrid 0 0
 | row (rows cols : Nat) : GeneralizedGrid rows cols -> GeneralizedGrid (rows+1) cols
 | col (rows cols : Nat) : GeneralizedGrid rows cols -> GeneralizedGrid rows (cols+1)
mutual
 def gridBeforeLeft (cols seed : Nat) (_h : seed = seed) (rows : Nat) (grid : GeneralizedGrid rows cols) : Nat := match grid with
  | .empty => seed
  | .row r c tail => gridBeforeRight c (seed+1) rfl r tail
  | .col r c tail => gridBeforeRight c (seed+1) rfl r tail
 termination_by structural grid
 def gridBeforeRight (cols seed : Nat) (_h : seed = seed) (rows : Nat) (grid : GeneralizedGrid rows cols) : Nat := match grid with
  | .empty => seed
  | .row r c tail => gridBeforeLeft c (seed+2) rfl r tail
  | .col r c tail => gridBeforeLeft c (seed+2) rfl r tail
 termination_by structural grid
end
example : gridBeforeLeft 1 10 rfl 2 (.row 1 1 (.col 1 0 (.row 0 0 .empty))) = 14 := rfl
example : gridBeforeRight 1 10 rfl 2 (.row 1 1 (.col 1 0 (.row 0 0 .empty))) = 15 := rfl
example (r c seed : Nat) (tail : GeneralizedGrid r c) :
 gridBeforeLeft c seed rfl (r+1) (.row r c tail) = gridBeforeRight c (seed+1) rfl r tail := rfl
"#,
    );
    run(
        &base,
        "#eval gridBeforeLeft 1 10 rfl 2 (.row 1 1 (.col 1 0 (.row 0 0 .empty)))",
        "14",
    );
    run(
        &base,
        "#eval gridBeforeRight 1 10 rfl 2 (.row 1 1 (.col 1 0 (.row 0 0 .empty)))",
        "15",
    );
}

#[test]
fn mutual_structural_generalizes_index_dependent_proofs_and_preserves_results() {
    let source = format!(
        "{MUTUAL_VEC}\n{}",
        r#"
mutual
 def copyBeforeLeft.{u} {A : Type u} (n : Nat) (h : n = n) (xs : MutualVec A n) : MutualVec A n := match xs with
  | .nil => .nil
  | .cons k a tail => .cons k a (copyBeforeRight k rfl tail)
 termination_by structural xs
 def copyBeforeRight.{u} {A : Type u} (n : Nat) (h : n = n) (xs : MutualVec A n) : MutualVec A n := match xs with
  | .nil => .nil
  | .cons k a tail => .cons k a (copyBeforeLeft k rfl tail)
 termination_by structural xs
end
example : copyBeforeLeft 2 rfl (.cons 1 11 (.cons 0 22 .nil)) = MutualVec.cons 1 11 (MutualVec.cons 0 22 MutualVec.nil) := rfl
example : copyBeforeRight 2 rfl (.cons 1 11 (.cons 0 22 .nil)) = MutualVec.cons 1 11 (MutualVec.cons 0 22 MutualVec.nil) := rfl
example (A : Type u) (n : Nat) (a : A) (tail : MutualVec A n) :
 copyBeforeLeft (n+1) rfl (.cons n a tail) = MutualVec.cons n a (copyBeforeRight n rfl tail) := rfl
"#
    );
    check_below(&source);
}

#[test]
fn mutual_structural_generalized_arguments_preserve_termination_and_typing() {
    let (base, limits) = engine();
    let root = base.logical_root(&KVMap::new());
    for body in [
        "badRight (acc+1) (k+1)",
        "let unused := badRight (acc+1) (k+1); badRight (acc+1) k",
        "let invalid : Bool := acc; badRight (acc+1) k",
        "badRight true k",
    ] {
        let source = format!(
            r#"
mutual
 def badLeft (acc n : Nat) : Nat := match n with
  | 0 => acc
  | k+1 => {body}
 termination_by structural n
 def badRight (acc n : Nat) : Nat := match n with
  | 0 => acc
  | k+1 => badLeft (acc+2) k
 termination_by structural n
end
"#
        );
        oracle(&source, false);
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .is_err(),
            "invalid generalized component must not be admitted: {source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        for label in ["badLeft", "badRight", "badLeft._mutual"] {
            assert!(!base.environment().contains(&name(label)));
        }
    }
}

#[test]
fn mutual_structural_hint_selects_indexed_major_and_generalizes_accumulator() {
    let source = format!(
        "{MUTUAL_VEC}\n{}",
        r#"
mutual
 def accLeft.{u} {A : Type u} (n : Nat) (xs : MutualVec A n) (seed : Nat) : Nat := match xs with
  | .nil => seed
  | .cons k _ tail => accRight k tail (seed + 1)
 termination_by structural xs
 def accRight.{u} {A : Type u} (n : Nat) (xs : MutualVec A n) (seed : Nat) : Nat := match xs with
  | .nil => seed
  | .cons k _ tail => accLeft k tail (seed + 2)
 termination_by structural xs
end
example : accLeft 3 (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) 10 = 14 := rfl
example : accRight 3 (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) 10 = 15 := rfl
example (A : Type u) (n : Nat) (a : A) (tail : MutualVec A n) (seed : Nat) :
 accLeft (n+1) (.cons n a tail) seed = accRight n tail (seed+1) := rfl
"#
    );
    let base = check_below(&source);
    run(
        &base,
        "#eval accLeft 3 (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) 10",
        "14",
    );
    run(
        &base,
        "#eval accRight 3 (.cons 2 11 (.cons 1 22 (.cons 0 33 .nil))) 10",
        "15",
    );
}

#[test]
fn mutual_structural_uses_family_order_for_independently_varying_indices() {
    let base = check_below(
        r#"
inductive MutualGrid : Nat -> Nat -> Type where
 | empty : MutualGrid 0 0
 | row (rows cols : Nat) : MutualGrid rows cols -> MutualGrid (rows+1) cols
 | col (rows cols : Nat) : MutualGrid rows cols -> MutualGrid rows (cols+1)
mutual
 def gridLeft (cols rows : Nat) (grid : MutualGrid rows cols) : Nat := match grid with
  | .empty => 0
  | .row r c tail => gridRight c r tail + 1
  | .col r c tail => gridRight c r tail + 1
 termination_by structural grid
 def gridRight (cols rows : Nat) (grid : MutualGrid rows cols) : Nat := match grid with
  | .empty => 0
  | .row r c tail => gridLeft c r tail + 2
  | .col r c tail => gridLeft c r tail + 2
 termination_by structural grid
end
example : gridLeft 1 2 (.row 1 1 (.col 1 0 (.row 0 0 .empty))) = 4 := rfl
example : gridRight 1 2 (.row 1 1 (.col 1 0 (.row 0 0 .empty))) = 5 := rfl
example (r c : Nat) (tail : MutualGrid r c) :
 gridLeft c (r+1) (.row r c tail) = gridRight c r tail + 1 := rfl
example (r c : Nat) (tail : MutualGrid r c) :
 gridRight (c+1) r (.col r c tail) = gridLeft c r tail + 2 := rfl
"#,
    );
    run(
        &base,
        "#eval gridLeft 1 2 (.row 1 1 (.col 1 0 (.row 0 0 .empty)))",
        "4",
    );
    run(
        &base,
        "#eval gridRight 1 2 (.row 1 1 (.col 1 0 (.row 0 0 .empty)))",
        "5",
    );
}

#[test]
fn mutual_structural_indexed_calls_preserve_termination_and_typing_obligations() {
    let (base, limits) = below_engine();
    let root = base.logical_root(&KVMap::new());
    for body in [
        r#"
mutual
 def badLeft.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := badRight xs
 termination_by structural xs
 def badRight.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := badLeft xs
 termination_by structural xs
end
"#,
        r#"
mutual
 def badLeft.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons k a tail => let unused := badRight (.cons k a tail); badRight tail
 termination_by structural xs
 def badRight.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons _ _ tail => badLeft tail
 termination_by structural xs
end
"#,
        r#"
mutual
 def badLeft.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons k _ tail => let invalid : Bool := k; badRight tail
 termination_by structural xs
 def badRight.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons _ _ tail => badLeft tail
 termination_by structural xs
end
"#,
        r#"
mutual
 def badLeft.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons _ _ tail => let invalid : Bool := badRight tail; 0
 termination_by structural xs
 def badRight.{u} {A : Type u} {n : Nat} (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons _ _ tail => badLeft tail
 termination_by structural xs
end
"#,
        r#"
mutual
 def badLeft.{u} {A : Type u} (n : Nat) (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons k a tail => badRight k (.cons k a tail)
 termination_by structural xs
 def badRight.{u} {A : Type u} (n : Nat) (xs : MutualVec A n) : Nat := match xs with
  | .nil => 0
  | .cons k _ tail => badLeft k tail
 termination_by structural xs
end
"#,
    ] {
        let source = format!("{MUTUAL_VEC}\n{body}");
        oracle(&source, false);
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .is_err(),
            "invalid indexed component must not be admitted: {source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        for label in ["MutualVec", "badLeft", "badRight", "badLeft._mutual"] {
            assert!(!base.environment().contains(&name(label)));
        }
    }
}

#[test]
fn forward_definitions_reduce_after_dependency_ordered_admission() {
    check(
        "mutual\n def first : Nat := second + 1\n def second : Nat := 41\nend\nexample : first = 42 := rfl\n",
    );
}

#[test]
fn mutual_structural_members_reduce_and_execute_their_own_components() {
    use fln_env::constants::{ConstantInfo, DefinitionSafety};
    let base = check(
        "mutual\n\
         def countLeft : Nat -> Nat\n | 0 => 7\n | n+1 => countRight n + 1\n\
         def countRight : Nat -> Nat\n | 0 => 13\n | n+1 => countLeft n + 2\n\
         end\n\
         example : countLeft 4 = 13 := rfl\n\
         example : countRight 4 = 19 := rfl\n\
         example (n : Nat) : countLeft (n+1) = countRight n + 1 := rfl\n",
    );
    for label in ["countLeft", "countRight"] {
        let Some(ConstantInfo::Defn(definition)) = base.environment().find(&name(label)) else {
            panic!("checked structural definition");
        };
        assert_eq!(definition.safety, DefinitionSafety::Safe);
        assert!(!definition.value.has_fvar());
        assert!(!definition.value.has_loose_bvars());
        let Some(ConstantInfo::Defn(companion)) = base
            .environment()
            .find(&name(&format!("{label}._unsafe_rec")))
        else {
            panic!("executable companion");
        };
        assert_eq!(companion.safety, DefinitionSafety::Partial);
    }
    run(&base, "#eval countLeft 4", "13");
    run(&base, "#eval countRight 4", "19");
}

#[test]
fn mutual_structural_preserves_implicit_and_mixed_major_binders() {
    use fln_core::expr::{BinderInfo, ExprNode};
    use fln_env::constants::ConstantInfo;

    // The Reference's getRecArgInfo considers every parameter, including implicit
    // ones. Binder styles belong to the public members, not the shared dictionary.
    for (left, right, left_style, right_style, hint) in [
        (
            "{n : Nat}",
            "{n : Nat}",
            BinderInfo::Implicit,
            BinderInfo::Implicit,
            "",
        ),
        (
            "(n : Nat)",
            "{n : Nat}",
            BinderInfo::Default,
            BinderInfo::Implicit,
            "termination_by structural n",
        ),
        (
            "{n : Nat}",
            "(n : Nat)",
            BinderInfo::Implicit,
            BinderInfo::Default,
            "termination_by structural n",
        ),
        (
            "⦃n : Nat⦄",
            "{n : Nat}",
            BinderInfo::StrictImplicit,
            BinderInfo::Implicit,
            "termination_by structural n",
        ),
    ] {
        let source = format!(
            r#"
mutual
 def left {left} (seed : Nat) : Nat := match n with
  | 0 => seed
  | k+1 => right (n := k) seed + 1
 {hint}
 def right {right} (seed : Nat) : Nat := match n with
  | 0 => seed + 6
  | k+1 => left (n := k) seed + 2
 {hint}
end
example : left (n := 4) 7 = 13 := rfl
example : right (n := 4) 7 = 19 := rfl
example (n seed : Nat) : left (n := n+1) seed = right (n := n) seed + 1 := rfl
"#
        );
        let base = check(&source);
        for (label, expected) in [("left", left_style), ("right", right_style)] {
            let Some(ConstantInfo::Defn(definition)) = base.environment().find(&name(label)) else {
                panic!("checked structural definition");
            };
            let ExprNode::ForallE { binder_info, .. } = definition.base.type_.node() else {
                panic!("member keeps its major binder");
            };
            assert_eq!(*binder_info, expected, "{label}: {source}");
            let ExprNode::Lam { binder_info, .. } = definition.value.node() else {
                panic!("member wrapper keeps its major binder");
            };
            assert_eq!(*binder_info, expected, "{label}: {source}");
        }
        run(&base, "#eval left (n := 4) 7", "13");
        run(&base, "#eval right (n := 4) 7", "19");
    }
}

#[test]
fn mutual_structural_implicit_majors_do_not_hide_nondecreasing_calls() {
    let (base, limits) = engine();
    let root = base.logical_root(&KVMap::new());
    for source in [
        r#"
mutual
 def badLeft {n : Nat} : Nat := badRight (n := n)
 termination_by structural n
 def badRight {n : Nat} : Nat := badLeft (n := n)
 termination_by structural n
end
"#,
        r#"
mutual
 def badLeft (n : Nat) : Nat := match n with
  | 0 => 0
  | k+1 => let unused := badRight (n := k+2); badRight (n := k)
 termination_by structural n
 def badRight {n : Nat} : Nat := match n with
  | 0 => 1
  | k+1 => badLeft k
 termination_by structural n
end
"#,
    ] {
        oracle(source, false);
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .is_err(),
            "implicit application must preserve termination checks: {source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        for label in ["badLeft", "badRight", "badLeft._mutual"] {
            assert!(!base.environment().contains(&name(label)));
        }
    }
}

#[test]
fn mutual_structural_product_preserves_distinct_member_result_types() {
    check(
        "mutual\n\
         def count : Nat -> Nat\n | 0 => 7\n | n+1 => match flag n with | true => 1 | false => 0\n\
         def flag : Nat -> Bool\n | 0 => false\n | n+1 => match count n with | 0 => true | _ => false\n\
         end\n\
         example : count 1 = 0 := rfl\n\
         example : flag 1 = false := rfl\n\
         example : flag 2 = true := rfl\n\
         example : count 3 = 1 := rfl\n",
    );
}

#[test]
fn mutual_structural_three_member_cycle_keeps_projection_order() {
    let base = check(
        "mutual\n\
         def firstCycle : Nat -> Nat\n | 0 => 1\n | n+1 => secondCycle n\n\
         def secondCycle : Nat -> Nat\n | 0 => 2\n | n+1 => thirdCycle n\n\
         def thirdCycle : Nat -> Nat\n | 0 => 3\n | n+1 => firstCycle n\n\
         end\n\
         example : firstCycle 1 = 2 := rfl\n\
         example : firstCycle 2 = 3 := rfl\n\
         example : firstCycle 3 = 1 := rfl\n",
    );
    run(&base, "#eval secondCycle 5", "1");
}

#[test]
fn mutual_structural_generalizes_trailing_parameters_and_preserves_abbrev() {
    use fln_env::constants::{ConstantInfo, ReducibilityHints};
    let base = check(
        "mutual\n\
         def left (n seed : Nat) : Nat := match n with\n | 0 => seed\n | k+1 => right k seed 3\n\
         abbrev right (n seed extra : Nat) : Nat := match n with\n | 0 => seed + extra\n | k+1 => left k seed + extra\n\
         end\n\
         example : left 2 7 = 10 := rfl\n\
         example : right 2 7 3 = 13 := rfl\n",
    );
    let Some(ConstantInfo::Defn(right)) = base.environment().find(&name("right")) else {
        panic!("checked structural abbreviation");
    };
    assert_eq!(right.hints, ReducibilityHints::Abbrev);
    run(&base, "#eval left 2 7", "10");
    run(&base, "#eval right 2 7 3", "13");
}

#[test]
fn mutual_structural_single_member_remains_reducible_and_executable() {
    let base = check(
        "mutual\n\
         def half : Nat -> Nat\n | 0 => 0\n | 1 => 0\n | n+2 => half n + 1\n\
         termination_by structural n => n\n\
         end\n\
         example : half 8 = 4 := rfl\n\
         example (n : Nat) : half (n+2) = half n + 1 := rfl\n\
         example (n : Nat) : half (n+2) = half n + 1 := half.eq_3 n\n",
    );
    run(&base, "#eval half 8", "4");
}

#[test]
fn mutual_structural_self_recursive_components_keep_acyclic_dependencies() {
    let base = check(
        "mutual\n\
         def answer : Nat := grow 4\n\
         def grow : Nat -> Nat\n | 0 => initial\n | n+1 => grow n + 2\n\
         def initial : Nat := 3\n\
         end\n\
         example : answer = 11 := rfl\n\
         example (n : Nat) : grow (n+1) = grow n + 2 := rfl\n",
    );
    run(&base, "#eval answer", "11");
}

#[test]
fn mutual_structural_preserves_polymorphic_fixed_list_parameters() {
    // As in the course-of-values regressions, Prod enables the native family's below
    // generator. The bounded seed's built-in List intentionally has no brecOn.
    let (base, limits) = engine();
    let base = base
        .check_source_files(
            &[b"structure Prod (A : Type u) (B : Type v) where\n fst : A\n snd : B\n"],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let source = "inductive MutualList (A : Type u) where\n | nil : MutualList A\n | cons : A -> MutualList A -> MutualList A\n\
         mutual\n\
         def listLeft.{u} {A : Type u} : MutualList A -> Nat\n | .nil => 0\n | .cons _ tail => listRight tail + 1\n\
         def listRight.{u} {A : Type u} : MutualList A -> Nat\n | .nil => 0\n | .cons _ tail => listLeft tail + 2\n\
         end\n\
         example : listLeft (.cons 1 (.cons 2 (.cons 3 .nil))) = 4 := rfl\n\
         example : listRight (.cons 1 (.cons 2 (.cons 3 .nil))) = 5 := rfl\n\
         example (A : Type u) (a : A) (tail : MutualList A) : listLeft (.cons a tail) = listRight tail + 1 := rfl\n";
    oracle(source, true);
    let base = base
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
        .into_complete()
        .expect("both checkers complete")
        .engine;
    run(
        &base,
        "#eval listLeft (.cons 1 (.cons 2 (.cons 3 .nil)))",
        "4",
    );
    run(
        &base,
        "#eval listRight (.cons 1 (.cons 2 (.cons 3 .nil)))",
        "5",
    );
}

#[test]
fn mutual_structural_checks_unused_initializers_and_escaping_peers() {
    let (base, limits) = engine();
    let root = base.logical_root(&KVMap::new());
    for source in [
        "mutual\ndef badLeft : Nat -> Nat\n | 0 => 0\n | n+1 => let unused := badRight (n+2); badRight n\ntermination_by structural n => n\ndef badRight : Nat -> Nat\n | 0 => 1\n | n+1 => badLeft n\ntermination_by structural n => n\nend",
        "mutual\ndef badLeft : Nat -> Nat\n | 0 => 0\n | n+1 => let invalid : Bool := n; badRight n\ndef badRight : Nat -> Nat\n | 0 => 1\n | n+1 => badLeft n\nend",
        "mutual\ndef badLeft : Nat -> Nat\n | 0 => 0\n | n+1 => (fun f : Nat -> Nat => f (n+1)) badRight\ntermination_by structural n => n\ndef badRight : Nat -> Nat\n | 0 => 1\n | n+1 => badLeft n\ntermination_by structural n => n\nend",
    ] {
        oracle(source, false);
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .is_err(),
            "invalid original body must not be erased: {source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(!base.environment().contains(&name("badLeft")));
    }
}

#[test]
fn mutual_structural_hint_never_admits_a_nondecreasing_cycle() {
    let (base, limits) = engine();
    let root = base.logical_root(&KVMap::new());
    for source in [
        "mutual\ndef badLeft (n : Nat) : Nat := badRight n\ntermination_by structural n\ndef badRight (n : Nat) : Nat := badLeft n\ntermination_by structural n\nend",
        "mutual\ndef badLeft : Nat -> Nat\n | 0 => 0\n | n+1 => badRight (n+2)\ntermination_by structural n => n\ndef badRight : Nat -> Nat\n | 0 => 1\n | n+1 => badLeft n\ntermination_by structural n => n\nend",
    ] {
        oracle(source, false);
        let result = base.check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        );
        assert!(
            result.is_err(),
            "nondecreasing component must not be admitted: {source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(!base.environment().contains(&name("badLeft")));
    }
    check("theorem recovered (n : Nat) : n = n := rfl");
}
#[test]
fn forward_theorems_remain_theorems_and_need_no_placeholder_axioms() {
    check(
        "mutual\n theorem first : True := second\n theorem second : True := True.intro\nend\nexample : True := first\n",
    );
}
#[test]
fn definitions_and_abbreviations_preserve_their_written_kind() {
    check(
        "mutual\n def first : Nat := second\n abbrev second : Nat := 41\nend\nexample : first = 41 := rfl\n",
    );
}

fn name(text: &str) -> fln_core::name::Name {
    fln_core::name::Name::from_components(text.split('.'))
}
fn run(base: &Engine, query: &str, expected: &str) {
    let answer = base
        .execute_source_definitions(
            &[query.as_bytes()],
            &KVMap::new(),
            fln::EngineExecutionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024)),
        )
        .unwrap_or_else(|error| panic!("{query}: {error:?}"))
        .into_complete()
        .expect("runtime completed");
    let [execution] = answer.executions.as_slice() else {
        panic!("one execution");
    };
    let fln::VmExit::Returned(value) = &execution.exit else {
        panic!("{execution:?}");
    };
    assert_eq!(
        fln_vm::interpreter::nat_decimal(&value.value).as_deref(),
        Some(expected)
    );
}
#[test]
fn checked_safe_members_execute_without_unsafe_companions() {
    use fln_env::constants::{ConstantInfo, DefinitionSafety, ReducibilityHints};
    let base = check(
        "mutual\n def first (n : Nat) : Nat := second n + 1\n abbrev second (n : Nat) : Nat := n + 40\nend\n",
    );
    run(&base, "#eval first 1", "42");
    for label in ["first", "second"] {
        let Some(ConstantInfo::Defn(definition)) = base.environment().find(&name(label)) else {
            panic!("safe def");
        };
        assert_eq!(definition.safety, DefinitionSafety::Safe);
        assert!(
            !base
                .environment()
                .contains(&name(&format!("{label}._unsafe_rec")))
        );
        if label == "second" {
            assert_eq!(definition.hints, ReducibilityHints::Abbrev);
        }
    }
    let proofs = check(
        "mutual\n theorem first : True := second\n theorem second : True := True.intro\nend\n",
    );
    for label in ["first", "second"] {
        assert!(matches!(
            proofs.environment().find(&name(label)),
            Some(ConstantInfo::Thm(_))
        ));
    }
}
#[test]
fn shared_section_captures_include_peer_only_dependencies() {
    let base = check(
        "section\nvariable (unused : String) (left right : Nat)\nmutual\n def first (n : Nat) : Nat := second n + left\n def second (n : Nat) : Nat := n + right\n def independent (n : Nat) : Nat := n\nend\nend\n",
    );
    run(&base, "#eval first 7 13 5", "25");
    run(&base, "#eval second 7 13 5", "18");
    run(&base, "#eval independent 7 13 5", "5");
}

#[test]
fn recursive_section_captures_include_acyclic_peer_dependencies() {
    let base = check(
        "section\n\
         variable (unused : String) (left right : Nat)\n\
         mutual\n\
          def capturedLeft : Nat -> Nat\n\
          | 0 => left\n\
          | n+1 => capturedRight n + capturedHelper n\n\
          def capturedRight : Nat -> Nat\n\
          | 0 => right\n\
          | n+1 => capturedLeft n\n\
          def capturedHelper (n : Nat) : Nat := n + right\n\
         end\nend\n\
         example : capturedLeft 7 13 2 = 21 := rfl\n\
         example : capturedRight 7 13 2 = 26 := rfl\n",
    );
    run(&base, "#eval capturedLeft 7 13 2", "21");
    run(&base, "#eval capturedRight 7 13 2", "26");
    run(&base, "#eval capturedHelper 7 13 5", "18");
}

#[test]
fn recursive_section_captures_preserve_universes_and_structural_hint_aliases() {
    let base = check(
        "universe u\nsection\n\
         variable (unused : String) (A : Type u) (left right : A)\n\
         mutual\n\
          def capturedPickLeft : Nat -> A\n\
          | 0 => left\n\
          | n+1 => capturedPickRight n\n\
          termination_by structural n => n\n\
          def capturedPickRight : Nat -> A\n\
          | 0 => right\n\
          | n+1 => capturedPickLeft n\n\
          termination_by structural n => n\n\
         end\nend\n\
         example : capturedPickLeft Nat 7 13 2 = 7 := rfl\n\
         example : capturedPickRight Nat 7 13 2 = 13 := rfl\n",
    );
    run(&base, "#eval capturedPickLeft Nat 7 13 3", "13");
    run(&base, "#eval capturedPickRight Nat 7 13 3", "7");
}

#[test]
fn recursive_section_captures_include_instance_dictionaries() {
    let base = check(
        "universe u\nsection\n\
         variable {A : Type u} [Inhabited A]\n\
         mutual\n\
          def capturedDefaultLeft : Nat -> A\n\
          | 0 => default\n\
          | n+1 => capturedDefaultRight n\n\
          def capturedDefaultRight : Nat -> A\n\
          | 0 => default\n\
          | n+1 => capturedDefaultLeft n\n\
         end\nend\n\
         example : (capturedDefaultLeft 2 : Nat) = 0 := rfl\n",
    );
    run(&base, "#eval (capturedDefaultRight 3 : Nat)", "0");
}

#[test]
fn recursive_section_captures_preserve_singletons_and_shadowed_parameters() {
    let singleton = check(
        "section\nvariable (offset : Nat)\n\
         mutual\n\
          def capturedSelf : Nat -> Nat\n\
          | 0 => offset\n\
          | n+1 => capturedSelf n + 1\n\
         end\nend\n\
         example : capturedSelf 7 3 = 10 := rfl\n",
    );
    run(&singleton, "#eval capturedSelf 7 3", "10");
    let shadowed = check(
        "section\nvariable (value : Nat)\n\
         mutual\n\
          def capturedShadow (value : Nat) : Nat := match value with\n\
          | 0 => 0\n\
          | n+1 => capturedPeer n\n\
          def capturedPeer : Nat -> Nat\n\
          | 0 => value\n\
          | n+1 => capturedShadow n\n\
         end\nend\n\
         example : capturedShadow 7 3 = 7 := rfl\n",
    );
    run(&shadowed, "#eval capturedShadow 7 3", "7");
}

#[test]
fn recursive_section_captures_include_body_only_universes() {
    let base = check(
        "universe u\nsection\n\
         variable (A : Type u) (project : A -> Nat) (value : A)\n\
         mutual\n\
          def capturedBodyLeft : Nat -> Nat\n\
          | 0 => capturedBodyHelper 0\n\
          | n+1 => capturedBodyRight n + 1\n\
          def capturedBodyRight : Nat -> Nat\n\
          | 0 => capturedBodyHelper 1\n\
          | n+1 => capturedBodyLeft n + 2\n\
          def capturedBodyHelper (n : Nat) : Nat := project value + n\n\
         end\nend\n\
         example : capturedBodyLeft Nat (fun n => n) 40 2 = 43 := rfl\n",
    );
    for label in [
        "capturedBodyLeft",
        "capturedBodyRight",
        "capturedBodyHelper",
    ] {
        let Some(fln_env::constants::ConstantInfo::Defn(definition)) =
            base.environment().find(&name(label))
        else {
            panic!("checked definition");
        };
        assert_eq!(definition.base.level_params.len(), 1);
        assert!(!definition.base.type_.has_fvar());
        assert!(!definition.value.has_fvar());
    }
    run(&base, "#eval capturedBodyLeft Nat (fun n => n) 40 2", "43");
}

#[test]
fn invalid_recursive_section_captures_leave_predecessor_unchanged() {
    let (base, limits) = engine();
    let before = base.logical_root(&KVMap::new());
    for source in [
        "section\nvariable (offset : Nat)\nmutual\n\
         def capturedBadLeft : Nat -> Nat\n | 0 => offset\n\
         | n+1 => let invalid : Bool := offset; capturedBadRight n\n\
         def capturedBadRight : Nat -> Nat\n | 0 => offset\n\
         | n+1 => capturedBadLeft n\nend\nend\n",
        "section\nvariable (offset : Nat)\nmutual\n\
         def capturedBadLeft (n : Nat) : Nat := if n == 0 then offset else capturedBadRight n\n\
         termination_by structural n\n\
         def capturedBadRight (n : Nat) : Nat := capturedBadLeft n\n\
         termination_by structural n\nend\nend\n",
        "section\nvariable (offset : Nat)\nend\nmutual\n\
         def capturedBadLeft : Nat -> Nat\n | 0 => offset\n\
         | n+1 => capturedBadRight n\n\
         def capturedBadRight : Nat -> Nat\n | 0 => 0\n\
         | n+1 => capturedBadLeft n\nend\n",
    ] {
        oracle(source, false);
        assert!(
            base.check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .is_err(),
            "invalid source must not acquire a section closure: {source}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), before);
        assert!(!base.environment().contains(&name("capturedBadLeft")));
    }
    let source = "def recoveredSection : Nat := 42\n";
    oracle(source, true);
    let recovered = base
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    run(&recovered, "#eval recoveredSection", "42");
}

#[test]
fn namespace_and_shadowed_parameters_do_not_create_false_cycles() {
    let base = check(
        "namespace N\nmutual\n def first (second : Nat) : Nat := second\n def second : Nat := first 42\nend\nend N\nexample : N.second = 42 := rfl\n",
    );
    run(&base, "#eval N.second", "42");
}
#[test]
fn polymorphic_forward_references_close_their_universe_parameters() {
    let base = check(
        "mutual\n def first.{u} (A : Type u) (a : A) : A := second A a\n def second.{u} (A : Type u) (a : A) : A := a\nend\nexample : first Nat 42 = 42 := rfl\n",
    );
    run(&base, "#eval first Nat 42", "42");
}
#[test]
fn every_cycle_is_refused_before_any_declaration_can_be_published() {
    for source in [
        "mutual\n def first : Nat := second\n def second : Nat := first\nend",
        "mutual\n theorem first : False := second\n theorem second : False := first\nend",
        "mutual\n def independent : Nat := 0\n def first (n : Nat) : Nat := second n\n def second (n : Nat) : Nat := first n\nend",
        "mutual\n def first (n : Nat) : Nat := first n\nend",
        "mutual\n def first (x y : Nat) : Nat := second x y\n def second (a b : Nat) : Nat := first a b\nend",
    ] {
        oracle(source, false);
        let (base, limits) = engine();
        assert!(!base.environment().contains(&name("WellFoundedRelation")));
        let before = base.logical_root(&KVMap::new());
        let members = fln_parse::command_scope::mutual::parse(source.as_bytes())
            .unwrap()
            .unwrap();
        let result = fln_elab::source::partial::elaborate_ordinary_group(
            &members,
            base.environment(),
            limits.kernel,
            &fln_elab::source::scope::SourceScope::default(),
        );
        let error = result.err().unwrap_or_else(|| {
            panic!("a nonterminating group must not produce declarations:\n{source}")
        });
        // Missing WellFoundedRelation in the seed and an unsupported
        // recursive shape must never satisfy this semantic rejection.
        assert!(
            matches!(
                &error,
                fln_elab::NatDefinitionElabError::Inference(
                    fln_elab::source::SourceInferenceError::Recursion(
                        fln_elab::source::RecursionError::UnchangedArgumentCycle
                    )
                )
            ),
            "{source}\nactual refusal: {error:?}"
        );
        let publication = base
            .check_source_files(
                &[source.as_bytes()],
                &KVMap::new(),
                SourceCheckLimits::new(limits),
            )
            .err()
            .unwrap_or_else(|| panic!("nontermination must also fail source admission:\n{source}"));
        assert_eq!(
            publication.disposition().2,
            1,
            "a semantic refusal, not a resource stop or fault: {publication:?}"
        );
        assert_eq!(base.logical_root(&KVMap::new()), before);
        for candidate in [
            "independent",
            "first",
            "second",
            "first._mutual",
            "second._mutual",
            "first._unsafe_rec",
            "second._unsafe_rec",
        ] {
            assert!(!base.environment().contains(&name(candidate)));
        }
    }
}
#[test]
fn header_dependencies_are_not_made_valid_by_sequentializing_the_group() {
    let (base, limits) = engine();
    let source = "mutual\n def carrier : Type := Nat\n def value : carrier := 41\nend";
    oracle(source, false);
    let members = fln_parse::command_scope::mutual::parse(source.as_bytes())
        .unwrap()
        .unwrap();
    let result = fln_elab::source::partial::elaborate_ordinary_group(
        &members,
        base.environment(),
        limits.kernel,
        &fln_elab::source::scope::SourceScope::default(),
    );
    // The header failure can carry a source position. Require the pin's
    // exact missing identifier even when byte offsets are available.
    assert!(
        matches!(
            &result,
            Err(fln_elab::NatDefinitionElabError::Inference(error))
                if error.to_string() == "Unknown identifier `carrier`"
        ),
        "{:?}",
        result.as_ref().err()
    );
    assert!(!base.environment().contains(&name("carrier")));
}

#[test]
fn a_safe_mutual_body_cannot_acquire_unsafe_dependencies() {
    let (base, limits) = engine();
    let source = "unsafe def dangerous : Nat := 42\nmutual\n def first : Nat := second\n def second : Nat := dangerous\nend\n";
    oracle(source, false);
    let result = base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(limits),
    );
    assert!(
        result.is_err(),
        "unsafe dependency reached a safe declaration"
    );
    eprintln!("unsafe dependency: {:?}", result.err());
    assert!(!base.environment().contains(&name("first")));
}
#[test]
fn unhandled_modifiers_are_not_silently_dropped() {
    let (base, limits) = engine();
    for source in [
        "mutual\n @[simp] theorem first : True := True.intro\nend",
        "mutual\n private def first : Nat := 42\nend",
        "mutual\n noncomputable def first : Nat := 42\nend",
    ] {
        let members = fln_parse::command_scope::mutual::parse(source.as_bytes())
            .unwrap()
            .unwrap();
        assert!(matches!(
            fln_elab::source::partial::elaborate_ordinary_group(
                &members,
                base.environment(),
                limits.kernel,
                &fln_elab::source::scope::SourceScope::default()
            ),
            Err(fln_elab::NatDefinitionElabError::UnexpectedSyntax { .. })
        ));
    }
}

#[test]
fn module_mutual_definitions_match_pin_visibility_and_kinds() {
    use fln::source_check::modules::SourceModuleCheckLimits;
    use fln::{
        ConstantInfo, OleanDecodeLimits, OleanWriteBudget, SourceModuleInput,
        decode_olean_artifact, decode_olean_module_artifacts,
    };
    use std::collections::BTreeMap;

    let kind_of = |info: &ConstantInfo| match info {
        ConstantInfo::Axiom(_) => "axiom",
        ConstantInfo::Defn(_) => "defn",
        ConstantInfo::Thm(_) => "thm",
        ConstantInfo::Opaque(_) => "opaque",
        ConstantInfo::Quot(_) => "quot",
        ConstantInfo::Induct(_) => "induct",
        ConstantInfo::Ctor(_) => "ctor",
        ConstantInfo::Rec(_) => "rec",
    };
    let collect_mutual_kinds = |constants: &[ConstantInfo]| -> BTreeMap<String, &'static str> {
        constants
            .iter()
            .filter_map(|info| {
                let text = info.name().to_display_string();
                let is_target = text == "p"
                    || text == "q"
                    || text == "t1"
                    || text == "t2"
                    || text.ends_with(".p")
                    || text.ends_with(".q")
                    || text.ends_with(".t1")
                    || text.ends_with(".t2");
                is_target.then(|| (text, kind_of(info)))
            })
            .collect()
    };

    struct ModuleMutualCase<'a> {
        label: &'a str,
        source: &'a str,
        expected_public: &'a [(&'a str, &'a str)],
        expected_private: &'a [(&'a str, &'a str)],
    }

    let limits = EngineAdmissionLimits::new(Budget::for_stack_bytes(8 * 1024 * 1024));
    let base = Engine::from_environment(fln::Environment::new());
    let build_limits = SourceModuleCheckLimits::new(SourceCheckLimits::new(limits));
    let cases = [
        ModuleMutualCase {
            label: "DefaultPrivate",
            source: "module\nprelude\ninductive N where | z : N | s : N → N\nmutual\n  def p : N := q\n  def q : N := N.z\nend\n",
            expected_public: &[],
            expected_private: &[
                ("_private.DefaultPrivate.0.p", "defn"),
                ("_private.DefaultPrivate.0.q", "defn"),
            ],
        },
        ModuleMutualCase {
            label: "BothPublic",
            source: "module\nprelude\npublic inductive N where | z : N | s : N → N\nmutual\n  public def p : N := q\n  public def q : N := N.z\nend\n",
            expected_public: &[("p", "axiom"), ("q", "axiom")],
            expected_private: &[("p", "defn"), ("q", "defn")],
        },
        ModuleMutualCase {
            label: "BothPrivate",
            source: "module\nprelude\npublic inductive N where | z : N | s : N → N\nmutual\n  private def p : N := q\n  private def q : N := N.z\nend\n",
            expected_public: &[],
            expected_private: &[
                ("_private.BothPrivate.0.p", "defn"),
                ("_private.BothPrivate.0.q", "defn"),
            ],
        },
        ModuleMutualCase {
            label: "BothExposePublic",
            source: "module\nprelude\npublic inductive N where | z : N | s : N → N\nmutual\n  @[expose] public def p : N := q\n  @[expose] public def q : N := N.z\nend\n",
            expected_public: &[("p", "defn"), ("q", "defn")],
            expected_private: &[("p", "defn"), ("q", "defn")],
        },
        ModuleMutualCase {
            label: "PublicSection",
            source: "module\nprelude\npublic section\ninductive N where | z : N | s : N → N\nmutual\n  def p : N := q\n  def q : N := N.z\nend\nend\n",
            expected_public: &[("p", "axiom"), ("q", "axiom")],
            expected_private: &[("p", "defn"), ("q", "defn")],
        },
        ModuleMutualCase {
            label: "PublicTheorems",
            source: "module\nprelude\npublic inductive P : Prop where | mk : P\nmutual\n  public theorem t1 : P := t2\n  public theorem t2 : P := P.mk\nend\n",
            expected_public: &[("t1", "axiom"), ("t2", "axiom")],
            expected_private: &[("t1", "thm"), ("t2", "thm")],
        },
        ModuleMutualCase {
            label: "MixedHidden",
            source: "module\nprelude\npublic inductive N where | z : N | s : N → N\nmutual\n  public def p : N := q\n  private def q : N := N.z\nend\n",
            expected_public: &[("p", "axiom")],
            expected_private: &[("p", "defn"), ("_private.MixedHidden.0.q", "defn")],
        },
    ];

    for case in cases {
        let module_label = case.label;
        let source = case.source;
        let expected_public = case.expected_public;
        let expected_private = case.expected_private;
        let module_name = name(module_label);
        let built = base
            .compile_source_modules(
                &[SourceModuleInput {
                    name: &module_name,
                    source: source.as_bytes(),
                }],
                &module_name,
                &KVMap::new(),
                build_limits,
                OleanWriteBudget::default(),
            )
            .unwrap_or_else(|error| panic!("{module_label} failed: {error:?}"))
            .into_complete()
            .unwrap_or_else(|outcome| panic!("{module_label} did not complete: {outcome:?}"));
        let artifact = built
            .artifacts
            .iter()
            .find(|artifact| artifact.name == module_name)
            .expect("emitted module artifact");
        let companions = artifact
            .companions
            .as_ref()
            .expect("module emits server/private companions");
        let decoded_public =
            decode_olean_artifact(&artifact.bytes, OleanDecodeLimits::new(1 << 20)).unwrap();
        let decoded_full = decode_olean_module_artifacts(
            &artifact.bytes,
            &companions.server,
            &companions.private,
            OleanDecodeLimits::new(1 << 20),
        )
        .unwrap();
        let expected_public_map: BTreeMap<String, &'static str> = expected_public
            .iter()
            .map(|&(k, v)| (k.to_owned(), v))
            .collect();
        let expected_private_map: BTreeMap<String, &'static str> = expected_private
            .iter()
            .map(|&(k, v)| (k.to_owned(), v))
            .collect();
        let actual_public = collect_mutual_kinds(&decoded_public.constants);
        let actual_private = collect_mutual_kinds(&decoded_full.constants);
        assert_eq!(
            actual_public, expected_public_map,
            "{module_label} public .olean mismatch"
        );
        assert_eq!(
            actual_private, expected_private_map,
            "{module_label} private .olean.private mismatch"
        );
        if let Some((pin_public, pin_private)) = oracle_module_artifacts(module_label, source) {
            assert_eq!(
                actual_public,
                collect_mutual_kinds(&pin_public),
                "{module_label} public .olean diverged from pinned lean"
            );
            assert_eq!(
                actual_private,
                collect_mutual_kinds(&pin_private),
                "{module_label} private .olean.private diverged from pinned lean"
            );
        }
    }

    // Negative controls: private types cannot leak into public headers, private
    // helpers cannot leak into exposed public bodies, mixed exposed+private is
    // refused, and public mutual members cannot shadow local private names.
    for (module_label, source) in [
        (
            "LeakHeader",
            "module\nprelude\ninductive Secret where | mk : Secret\nmutual\n  public def p : Secret := q\n  public def q : Secret := Secret.mk\nend\n",
        ),
        (
            "LeakExposedBody",
            "module\nprelude\npublic inductive N where | z : N | s : N → N\nprivate def secret : N := N.z\nmutual\n  @[expose] public def p : N := q\n  @[expose] public def q : N := secret\nend\n",
        ),
        (
            "MixedExposed",
            "module\nprelude\npublic inductive N where | z : N | s : N → N\nmutual\n  @[expose] public def p : N := q\n  private def q : N := N.z\nend\n",
        ),
        (
            "ShadowPrivate",
            "module\nprelude\npublic inductive N where | z : N | s : N → N\nprivate def p : N := N.z\nmutual\n  public def p : N := q\n  public def q : N := N.z\nend\n",
        ),
    ] {
        oracle(source, false);
        let module_name = name(module_label);
        let result = base.compile_source_modules(
            &[SourceModuleInput {
                name: &module_name,
                source: source.as_bytes(),
            }],
            &module_name,
            &KVMap::new(),
            build_limits,
            OleanWriteBudget::default(),
        );
        assert!(
            result.is_err(),
            "{module_label} should have been refused: {result:?}"
        );
    }
}

fn oracle_module_artifacts(
    module_label: &str,
    source: &str,
) -> Option<(Vec<fln::ConstantInfo>, Vec<fln::ConstantInfo>)> {
    use fln::{OleanDecodeLimits, decode_olean_artifact, decode_olean_module_artifacts};
    use std::{
        path::PathBuf,
        process::Command,
        sync::atomic::{AtomicUsize, Ordering},
    };
    static NEXT_MOD: AtomicUsize = AtomicUsize::new(0);
    let pin = include_str!("../../../SUITE.lock")
        .lines()
        .find(|line| line.starts_with("reference leanprover/lean4 "))
        .unwrap();
    let field = |key: &str| {
        pin.split_whitespace()
            .find_map(|word| word.strip_prefix(key))
            .unwrap()
    };
    let tag = field("tag=");
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home)
                    .join(".elan/toolchains")
                    .join(format!("leanprover--lean4---{tag}"))
                    .join("lib/lean")
            })
        });
    let executable = lib
        .and_then(|lib| lib.parent()?.parent().map(|p| p.join("bin/lean")))
        .filter(|path| path.is_file());
    let Some(executable) = executable else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "pinned Reference required"
        );
        return None;
    };
    let dir = std::env::temp_dir().join(format!(
        "fln-ordinary-mutual-mod-{}-{}",
        std::process::id(),
        NEXT_MOD.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let source_path = dir.join(format!("{module_label}.lean"));
    let olean_path = dir.join(format!("{module_label}.olean"));
    std::fs::write(&source_path, source).unwrap();
    let output = Command::new(executable)
        .arg("-R")
        .arg(&dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&source_path)
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(0),
        "pinned lean rejected {module_label}:\n{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let public_bytes = std::fs::read(&olean_path).unwrap();
    let server_bytes = std::fs::read(olean_path.with_extension("olean.server")).unwrap();
    let private_bytes = std::fs::read(olean_path.with_extension("olean.private")).unwrap();
    let public_decoded =
        decode_olean_artifact(&public_bytes, OleanDecodeLimits::new(1 << 20)).unwrap();
    let full_decoded = decode_olean_module_artifacts(
        &public_bytes,
        &server_bytes,
        &private_bytes,
        OleanDecodeLimits::new(1 << 20),
    )
    .unwrap();
    Some((public_decoded.constants, full_decoded.constants))
}
#[test]
fn duplicate_names_and_invalid_late_bodies_leave_the_predecessor_unchanged() {
    let (base, limits) = engine();
    let root = base.logical_root(&KVMap::new());
    for source in [
        "mutual\n def first : Nat := 0\n def first : Nat := 1\nend",
        "mutual\n theorem first : True := True.intro\n theorem second : False := True.intro\nend",
    ] {
        let members = fln_parse::command_scope::mutual::parse(source.as_bytes())
            .unwrap()
            .unwrap();
        let result = fln_elab::source::partial::elaborate_ordinary_group(
            &members,
            base.environment(),
            limits.kernel,
            &fln_elab::source::scope::SourceScope::default(),
        );
        assert!(result.is_err());
        assert_eq!(base.logical_root(&KVMap::new()), root);
        assert!(!base.environment().contains(&name("first")));
    }
}

fn oracle(source: &str, expected: bool) {
    use std::{
        path::PathBuf,
        process::Command,
        sync::{
            OnceLock,
            atomic::{AtomicUsize, Ordering},
        },
    };
    static REFERENCE: OnceLock<Option<PathBuf>> = OnceLock::new();
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let reference = REFERENCE.get_or_init(|| {
        let pin = include_str!("../../../SUITE.lock")
            .lines()
            .find(|line| line.starts_with("reference leanprover/lean4 "))
            .unwrap();
        let field = |key: &str| {
            pin.split_whitespace()
                .find_map(|word| word.strip_prefix(key))
                .unwrap()
        };
        let tag = field("tag=");
        let commit = field("commit=");
        let lib = std::env::var_os("FLN_REFERENCE_LIB")
            .map(PathBuf::from)
            .or_else(|| {
                std::env::var_os("HOME").map(|home| {
                    PathBuf::from(home)
                        .join(".elan/toolchains")
                        .join(format!("leanprover--lean4---{tag}"))
                        .join("lib/lean")
                })
            });
        let executable = lib
            .and_then(|lib| lib.parent()?.parent().map(|p| p.join("bin/lean")))
            .filter(|path| path.is_file());
        let Some(executable) = executable else {
            assert!(
                std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
                "pinned Reference required"
            );
            eprintln!("SKIP: mutual differential requires the pinned compiler");
            return None;
        };
        let version = Command::new(&executable).arg("--version").output().unwrap();
        let text = String::from_utf8(version.stdout).unwrap();
        assert!(
            version.status.success()
                && text.contains(tag.trim_start_matches('v'))
                && text.contains(commit),
            "{text}"
        );
        Some(executable)
    });
    let Some(reference) = reference else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("fln-ordinary-mutual-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{}.lean", NEXT.fetch_add(1, Ordering::Relaxed)));
    std::fs::write(&path, source).unwrap();
    let output = Command::new(reference).arg(path).output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(if expected { 0 } else { 1 }),
        "Reference mismatch: {source}\n{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn written_universe_lists_must_agree_before_body_elaboration() {
    let (base, limits) = engine();
    for source in [
        "mutual\n def first.{u} (A : Type u) (a : A) : A := second A a\n def second.{v} (A : Type v) (a : A) : A := a\nend",
        "mutual\n def first.{u,v} : Nat := 0\n def second.{v,u} : Nat := 1\nend",
        "mutual\n def first.{u} : Nat := 0\n def second : Nat := 1\nend",
    ] {
        oracle(source, false);
        let members = fln_parse::command_scope::mutual::parse(source.as_bytes())
            .unwrap()
            .unwrap();
        assert!(matches!(
            fln_elab::source::partial::elaborate_ordinary_group(
                &members,
                base.environment(),
                limits.kernel,
                &fln_elab::source::scope::SourceScope::default()
            ),
            Err(fln_elab::NatDefinitionElabError::UnexpectedSyntax {
                expected: "ordinary mutual universe parameters mismatch"
            })
        ));
    }
}
