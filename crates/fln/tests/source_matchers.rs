//! A definition by pattern matching declares its matcher `f.match_<n>` before it, through both
//! checkers, and its value (or `<f>._sunfold` when structurally recursive) applies it, as the
//! pin's `match` elaboration does (vendored `Lean/Meta/Match/Match.lean`, `mkMatcher` and
//! `mkMatcherAuxDefinition`).
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Name, SourceCheckLimits};
use fln_env::constants::ConstantInfo;

fn limits() -> SourceCheckLimits {
    SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )))
}
fn engine() -> Engine {
    Engine::with_source_seed(limits().admission)
        .unwrap()
        .into_complete()
        .unwrap()
}
fn check(base: &Engine, source: &str) -> Engine {
    base.check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
        .into_complete()
        .unwrap()
        .engine
}
fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}
fn mentions(expr: &fln_core::expr::Expr, constant: &Name) -> bool {
    use fln_core::expr::ExprNode;
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        match expr.node() {
            ExprNode::Const { name, .. } if name == constant => return true,
            ExprNode::App { f, a } => pending.extend([f, a]),
            ExprNode::Lam {
                binder_type, body, ..
            }
            | ExprNode::ForallE {
                binder_type, body, ..
            } => pending.extend([binder_type, body]),
            ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => pending.push(expr),
            ExprNode::LetE {
                type_, value, body, ..
            } => pending.extend([type_, value, body]),
            _ => {}
        }
    }
    false
}

/// The seed has no `Unit`; the Prelude's abbreviations stand for it, as alternatives without
/// fields are `Unit` thunks.
fn with_unit() -> Engine {
    check(
        &engine(),
        "abbrev Unit : Type := PUnit\nabbrev Unit.unit : Unit := PUnit.unit",
    )
}

const PRED: &str = "def pred1 : Nat → Nat\n  | 0 => 0\n  | n+1 => n";

#[test]
fn functional_cases_and_induction_bind_only_the_selected_branch_fields() {
    // The source seed omits the equality helpers from Init.Prelude and Init.Core.
    // Admit their proofs before deriving the principles, including Eq.mpr.{0}.
    let base = check(
        &with_unit(),
        r#"
theorem Eq.symm.{u} {α : Sort u} {a b : α} (h : a = b) : b = a := by
  cases h
  rfl
theorem congrArg.{u, v} {α : Sort u} {β : Sort v} {a b : α}
    (f : α → β) (h : a = b) : f a = f b :=
  Eq.rec (motive := fun x _ => f a = f x) rfl h
def Eq.mpr.{u} {α β : Sort u} (h : α = β) (b : β) : α := by
  cases h
  exact b

def mark (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | Nat.succ _ => 0
def eraseCount : Nat → Nat
  | 0 => 0
  | Nat.succ k => eraseCount k
def climb : Nat → Nat
  | 0 => 0
  | Nat.succ k => Nat.succ (climb k)
"#,
    );
    let options = KVMap::new();
    let before = base.logical_root(&options);
    for (source, reason) in [
        (
            "theorem bad (n : Nat) : mark n = 1 := by fun_cases mark n <;> rfl",
            "not_def_eq",
        ),
        (
            "theorem bad (n : Nat) : eraseCount n = 1 := by\n  fun_induction eraseCount n with\n  | case1 => rfl\n  | case2 k ih => exact ih",
            "not_def_eq",
        ),
        (
            "theorem bad (n : Nat) : eraseCount n = 0 := by\n  fun_induction eraseCount n with\n  | case1 => rfl\n  | case2 extra k ih => exact ih",
            "excessive binder names",
        ),
    ] {
        let Err(error) = base.check_source_files(&[source.as_bytes()], &options, limits()) else {
            panic!("expected a proof refusal for {source}");
        };
        assert_eq!(error.disposition().2, 1, "{error}");
        assert!(error.to_string().contains(reason), "{error}");
        assert_eq!(base.logical_root(&options), before);
        assert!(!base.environment().contains(&name("eraseCount.eq_def")));
    }

    let after = check(
        &base,
        r#"
theorem twice (m n : Nat) : mark m = mark n := by
  fun_cases mark m <;> fun_cases mark n <;> rfl
theorem erased (n : Nat) : eraseCount n = 0 := by
  fun_induction eraseCount with
  | case1 => rfl
  | case2 k ih => exact ih
theorem climb_id (n : Nat) : climb n = n := by
  fun_induction climb n with
  | case1 => rfl
  | case2 k ih => exact congrArg Nat.succ ih
"#,
    );
    for theorem in ["twice", "erased", "climb_id", "eraseCount.eq_def"] {
        assert!(
            matches!(
                after.environment().find(&name(theorem)),
                Some(ConstantInfo::Thm(_))
            ),
            "{theorem}"
        );
    }
}

#[test]
fn a_definition_by_matching_declares_its_matcher_before_it() {
    let after = check(&with_unit(), PRED);
    let environment = after.environment();
    let Some(ConstantInfo::Defn(matcher)) = environment.find(&name("pred1.match_1")) else {
        panic!("pred1.match_1 is not a declared definition");
    };
    assert_eq!(matcher.base.level_params, vec![name("u_1")]);
    assert_eq!(
        fln_elab::reducibility::table(environment)
            .unwrap()
            .status(&name("pred1.match_1")),
        fln_elab::reducibility::Reducibility::InstanceReducible
    );
    let row = fln_elab::source::matcher::journal::find(environment, &name("pred1.match_1"))
        .unwrap()
        .expect("the matcher's information is recorded");
    assert_eq!(
        (
            row.num_params,
            row.num_discrs,
            row.alt_fields,
            row.u_elim_pos
        ),
        (0, 1, vec![0, 1], Some(0))
    );
    let Some(ConstantInfo::Defn(definition)) = environment.find(&name("pred1")) else {
        panic!("pred1 is not a definition");
    };
    assert!(mentions(&definition.value, &name("pred1.match_1")));
    // Both checkers admit what is stated through the matcher, and nothing false.
    for source in [
        "theorem t (n : Nat) : pred1 (n + 1) = n := rfl",
        "theorem t (n : Nat) : pred1 n = pred1.match_1 (fun _ => Nat) n (fun _ => 0) (fun n => n) := rfl",
        "theorem t (n : Nat) : pred1 n = pred1.match_1 (fun _ => Nat) n (fun _ => 0) (fun n => n) :=\n  pred1.eq_def n",
        "theorem t (n : Nat) : pred1 (n + 1) = n := pred1.eq_2 n",
        "theorem t (n : Nat) : pred1 (n + 1) = n := by rw [pred1]",
    ] {
        check(&after, source);
    }
    let base = after.logical_root(&KVMap::new());
    let refused = after.check_source_files(
        &["theorem bad (n : Nat) : pred1 (n + 1) = n + 1 := rfl".as_bytes()],
        &KVMap::new(),
        limits(),
    );
    assert!(refused.is_err(), "a false statement through the matcher");
    assert_eq!(after.logical_root(&KVMap::new()), base);
}

#[test]
fn matcher_universes_visit_the_motive_before_captured_parameter_domains() {
    let after = check(
        &with_unit(),
        r#"
universe u v
inductive Bag (B : Type v) where
  | empty
  | single (b : B)
def pick {A : Type u} {B : Type v} : A → Bag B → A
  | a, .empty => a
  | a, .single _ => a
def capture {A : Type u} {B : Type v} : A → B → Nat → A
  | a, _, 0 => a
  | a, _, _+1 => a
"#,
    );
    // Bag mentions v directly. The second matcher sees both universes
    // only through the types of its captured parameters, last to first.
    for (matcher, position) in [("pick.match_1", 1), ("capture.match_1", 0)] {
        let row = fln_elab::source::matcher::journal::find(after.environment(), &name(matcher))
            .unwrap()
            .expect("matcher metadata");
        assert_eq!(row.u_elim_pos, Some(position), "{matcher}");
    }
    check(
        &after,
        r#"
theorem pickLevels :
    @pick.match_1.{0, 1, 2} (Type 1) Nat (fun _ _ => Nat) Type (@Bag.empty Nat)
      (fun _ => 5) (fun _ _ => 7) = 5 := rfl
theorem captureLevels :
    @capture.match_1.{1, 0, 2} (Type 1) Nat (fun _ _ _ => Nat) Type 1 0
      (fun _ _ => 5) (fun _ _ _ => 7) = 5 := rfl
"#,
    );
}

#[test]
fn equal_matches_share_one_matcher() {
    let after = check(
        &with_unit(),
        "def pred1 : Nat → Nat\n  | 0 => 0\n  | n+1 => n
def pred2 (n : Nat) : Nat := match n with\n  | 0 => 0\n  | k+1 => k",
    );
    let environment = after.environment();
    assert!(!environment.contains(&name("pred2.match_1")));
    let Some(ConstantInfo::Defn(definition)) = environment.find(&name("pred2")) else {
        panic!("pred2 is not a definition");
    };
    assert!(mentions(&definition.value, &name("pred1.match_1")));
    assert_eq!(
        fln_elab::source::matcher::journal::read(environment)
            .unwrap()
            .len(),
        1
    );
}

#[test]
fn structural_recursion_declares_its_matcher_and_applies_it_in_sunfold() {
    let after = check(
        &with_unit(),
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\n\
         def plain (n : Nat) : Nat := match n with\n  | 0 => 1\n  | k + 1 => k\n\
         theorem tower_sunfold_0 : Tower._sunfold 0 = Nat := rfl\n\
         theorem tower_sunfold_1 : Tower._sunfold 1 = (Tower 0 → Tower 0) := rfl\n",
    );
    let environment = after.environment();
    assert!(environment.contains(&name("Tower.match_1")));
    // `plain` has the same `Nat` match shape and shares `Tower.match_1`.
    assert!(!environment.contains(&name("plain.match_1")));
    let Some(ConstantInfo::Defn(sunfold)) = environment.find(&name("Tower._sunfold")) else {
        panic!("Tower._sunfold is not a definition");
    };
    assert!(mentions(&sunfold.value, &name("Tower.match_1")));
    let Some(ConstantInfo::Defn(plain)) = environment.find(&name("plain")) else {
        panic!("plain is not a definition");
    };
    assert!(mentions(&plain.value, &name("Tower.match_1")));
    // Redeclaring `Tower.match_1` fails with the pin's conflict diagnostic; `plain.match_1` is free.
    let conflict = after
        .check_source_files(
            &[b"def Tower.match_1 : Nat := 1\n"],
            &KVMap::new(),
            limits(),
        )
        .expect_err("Tower.match_1 must conflict");
    assert!(
        conflict
            .to_string()
            .contains("`Tower.match_1` has already been declared"),
        "{conflict}"
    );
    for (reserved, expected) in [
        (
            "def Tower.match_1.splitter : Nat := 1\n",
            "`Tower.match_1.splitter` is a reserved name",
        ),
        (
            "def Tower.match_1.eq_1 : Nat := 1\n",
            "`Tower.match_1.eq_1` is a reserved name",
        ),
        (
            "def Tower.match_1.congr_eq_1 : Nat := 1\n",
            "`Tower.match_1.congr_eq_1` is a reserved name",
        ),
    ] {
        let error = after
            .check_source_files(&[reserved.as_bytes()], &KVMap::new(), limits())
            .expect_err(reserved);
        assert!(error.to_string().contains(expected), "{reserved}\n{error}");
    }
    // Controls: `plain.match_1` was shared (never declared), and non-matcher defs do not reserve
    // `splitter` or `congr_eq_1`.
    for free in [
        "def plain.match_1 : Nat := 1\n",
        "def plain.splitter : Nat := 1\n",
        "def plain.congr_eq_1 : Nat := 1\n",
    ] {
        check(&after, free);
    }
}

#[test]
fn a_literal_test_match_keeps_its_recursor_value() {
    let after = check(
        &with_unit(),
        "def isOne : Nat → Nat\n  | 1 => 1\n  | _ => 0",
    );
    assert!(!after.environment().contains(&name("isOne.match_1")));
    assert!(
        fln_elab::source::matcher::journal::read(after.environment())
            .unwrap()
            .is_empty()
    );
}

#[test]
fn computed_discriminant_definition_declares_its_matcher_without_parameter_equations() {
    let after = check(
        &with_unit(),
        "def bump (x : Nat) : Nat := x + 1\n\
         def compPred (x : Nat) : Nat :=\n  match bump x with\n  | 0 => 1\n  | y + 1 => bump x\n\
         theorem compPred_unfold_split (x : Nat) : compPred x = 1 ∨ compPred x = bump x := by\n  \
           unfold compPred\n  \
           split\n  \
           next => exact Or.inl rfl\n  \
           next _ _ => exact Or.inr rfl\n",
    );
    let environment = after.environment();
    assert!(environment.contains(&name("compPred.match_1")));
    let Some(ConstantInfo::Defn(definition)) = environment.find(&name("compPred")) else {
        panic!("compPred is not a definition");
    };
    assert!(mentions(&definition.value, &name("compPred.match_1")));
    assert!(
        fln_elab::source::equation_theorems::journal::read(environment)
            .unwrap()
            .iter()
            .all(|row| row.declaration != name("compPred")),
        "computed-discriminant matches must not record bogus parameter-indexed equations"
    );
}

#[test]
fn nested_patterns_on_dependent_structures_generalize_sibling_fields_in_matchers() {
    let after = check(
        &with_unit(),
        r#"
structure Wrap where
  x : Nat
inductive Valid (w : Wrap) : Prop where
  | intro : Valid w
structure Outer where
  w : Wrap
  h : Valid w
def outerRefl (o : Outer) : o = o :=
  match o with
  | ⟨⟨_⟩, _⟩ => rfl
def outerKeep (o : Outer) : Valid o.w :=
  match o with
  | ⟨⟨_⟩, h⟩ => h

inductive Switch where
  | on
  | off
structure Flag where
  b : Switch
def Payload : Flag → Type
  | ⟨Switch.on⟩ => Nat
  | ⟨Switch.off⟩ => Switch
structure DepData where
  f : Flag
  p : Payload f
def depExtract : DepData → Nat
  | ⟨⟨Switch.on⟩, n⟩ => n
  | ⟨⟨Switch.off⟩, _⟩ => 0

theorem depExtract_true : depExtract ⟨⟨Switch.on⟩, (7 : Nat)⟩ = 7 := rfl
theorem depExtract_false : depExtract ⟨⟨Switch.off⟩, Switch.on⟩ = 0 := rfl

inductive P1 (w : Wrap) : Prop where
  | mk : P1 w
inductive P2 (w : Wrap) (h : P1 w) : Prop where
  | mk : P2 w h
structure Chain where
  w : Wrap
  h1 : P1 w
  h2 : P2 w h1
def chainRefl (c : Chain) : c = c :=
  match c with
  | ⟨⟨_⟩, _, _⟩ => rfl
"#,
    );
    let environment = after.environment();
    for owner in ["outerRefl", "depExtract", "chainRefl"] {
        let matcher_name = name(&format!("{owner}.match_1"));
        assert!(
            matches!(environment.find(&matcher_name), Some(ConstantInfo::Defn(_))),
            "{owner}.match_1 must be declared and admitted by both checkers"
        );
        let Some(ConstantInfo::Defn(definition)) = environment.find(&name(owner)) else {
            panic!("{owner} missing");
        };
        assert!(
            mentions(&definition.value, &matcher_name),
            "{owner} must apply its declared matcher"
        );
    }
    let base = after.logical_root(&KVMap::new());
    let refused = after.check_source_files(
        &["def badOuter (o : Outer) : o = Outer.mk (Wrap.mk 0) Valid.intro :=\n  match o with\n  | ⟨⟨_⟩, _⟩ => rfl".as_bytes()],
        &KVMap::new(),
        limits(),
    );
    assert!(
        refused.is_err(),
        "false dependent equality must be rejected"
    );
    assert_eq!(after.logical_root(&KVMap::new()), base);
}

#[test]
fn pattern_functions_in_types_and_bodies_declare_and_share_matchers() {
    let after = check(
        &with_unit(),
        r#"
inductive Flag where
  | on
  | off
structure Reader where
  run : Flag → Nat
def reader : Reader := { run := fun | .on => 7 | .off => 9 }
def apply (f : Flag → Nat) (b : Flag) : Nat := f b
theorem supplied : apply (fun | .on => 17 | .off => 19) Flag.on = 17 := by rfl
"#,
    );
    let environment = after.environment();
    assert!(matches!(
        environment.find(&name("reader.match_1")),
        Some(ConstantInfo::Defn(_))
    ));
    // `supplied`'s inline pattern function has the same Flag match shape and shares `reader.match_1`.
    assert!(!environment.contains(&name("supplied.match_1")));
    let Some(ConstantInfo::Defn(reader)) = environment.find(&name("reader")) else {
        panic!("reader missing");
    };
    assert!(mentions(&reader.value, &name("reader.match_1")));
    let Some(ConstantInfo::Thm(supplied)) = environment.find(&name("supplied")) else {
        panic!("supplied missing");
    };
    assert!(mentions(&supplied.base.type_, &name("reader.match_1")));

    // Redundant pattern-function alternatives must still be rejected cleanly.
    let base = after.logical_root(&KVMap::new());
    let refused = after.check_source_files(
        &[b"def bad : Flag -> Nat := fun | _ => 1 | .on => 2\n"],
        &KVMap::new(),
        limits(),
    );
    assert!(
        refused.is_err(),
        "redundant pattern-function alternative must be refused"
    );
    assert_eq!(after.logical_root(&KVMap::new()), base);
}

#[test]
fn admitted_matchers_receive_inline_attribute_and_do_not_tag_owners() {
    let after = check(
        &with_unit(),
        r#"
inductive Flag where
  | on
  | off
def compiledMatch (f : Flag) : Nat :=
  match f with
  | .on => 1
  | .off => 0
def sharedMatch (f : Flag) : Nat :=
  match f with
  | .on => 2
  | .off => 3
"#,
    );
    let environment = after.environment();
    assert!(environment.contains(&name("compiledMatch.match_1")));
    assert!(!environment.contains(&name("sharedMatch.match_1")));
    let inline = fln_elab::macro_inline::read_inline(environment).unwrap();
    assert!(
        inline.contains(&name("compiledMatch.match_1")),
        "compiled matchers must carry @[inline] matching Lean's mkMatcherAuxDefinition"
    );
    assert!(
        !inline.contains(&name("compiledMatch")),
        "owner definition must not receive the matcher's @[inline] tag"
    );
}

#[test]
fn single_arm_identifier_match_expands_simply_without_declaring_a_matcher() {
    let after = check(
        &with_unit(),
        r#"
def simpleVar : Nat -> Nat
  | n => n + 1
theorem simpleVar_ok : simpleVar 4 = 5 := rfl
"#,
    );
    assert!(
        !after.environment().contains(&name("simpleVar.match_1")),
        "1-discriminant 1-arm variable match must not declare a matcher (Lean Match.lean:1290)"
    );
}

#[test]
fn single_arm_wildcard_keeps_its_matcher_even_with_a_printable_field_name() {
    let after = check(
        &with_unit(),
        "def simpleWild (x : Nat) : Nat := match x with | _ => 7
theorem simpleWild_ok (x : Nat) : simpleWild x = 7 := rfl",
    );
    let env = after.environment();
    let matcher = name("simpleWild.match_1");
    let row = fln_elab::source::matcher::journal::find(env, &matcher)
        .unwrap()
        .expect("the wildcard binds one field in a declared matcher");
    assert_eq!(row.alt_fields, vec![1]);
    let Some(ConstantInfo::Defn(definition)) = env.find(&name("simpleWild")) else {
        panic!("simpleWild is not a definition");
    };
    assert!(mentions(&definition.value, &matcher));
}

#[test]
fn mixed_constructor_and_nat_literal_patterns_decrement_value_expression() {
    // Regression test for `expandNatValuePattern`: a `Nat` literal `n > 0` in the
    // same column as a constructor (`Nat.zero`) expands to `Nat.succ (n - 1)`,
    // so the inner `compile_values` equality test must compare against `n - 1`
    // (here `1`), not the original `n` (`2`).
    let base = check(
        &with_unit(),
        r#"
def Eq.ndrec_symm.{v, u} {alpha : Sort u} {a : alpha} {motive : alpha -> Sort v}
    (m : motive a) {b : alpha} (h : b = a) : motive b :=
  Eq.rec (motive := fun x _ => motive x -> motive b) (fun y => y) h m
"#,
    );
    let after = check(
        &base,
        r#"
def mixed : Nat -> Nat
  | Nat.zero => 0
  | 2 => 20
  | _ => 99
theorem mixed_0 : mixed 0 = 0 := rfl
theorem mixed_1 : mixed 1 = 99 := rfl
theorem mixed_2 : mixed 2 = 20 := rfl
theorem mixed_3 : mixed 3 = 99 := rfl
"#,
    );
    let env = after.environment();
    let Some(ConstantInfo::Defn(matcher)) = env.find(&name("mixed.match_1")) else {
        panic!("mixed.match_1 must be declared for mixed constructor + Nat literal patterns");
    };
    let Some(ConstantInfo::Defn(mixed)) = env.find(&name("mixed")) else {
        panic!("mixed missing");
    };
    assert!(mentions(&mixed.value, &name("mixed.match_1")));
    // Verify the compiled matcher body (beneath its outer lambda binders, where `h_2`
    // legitimately has domain `Unit → motive 2`) compares against `1`, not `2`.
    let mut inner = &matcher.value;
    while let fln_core::expr::ExprNode::Lam { body, .. } = inner.node() {
        inner = body;
    }
    let body_debug = format!("{inner:?}");
    assert!(
        body_debug.contains("NatLit { limbs: [1] }"),
        "expected decremented literal 1 in mixed.match_1 body, got: {body_debug}"
    );
    assert!(
        !body_debug.contains("NatLit { limbs: [2] }"),
        "stale un-decremented literal 2 must not appear in mixed.match_1 body: {body_debug}"
    );

    // Negative controls: wrong outputs for `mixed 2` and `mixed 3` must be refused.
    let root = after.logical_root(&KVMap::new());
    for bad in [
        "theorem bad1 : mixed 2 = 99 := rfl",
        "theorem bad2 : mixed 3 = 20 := rfl",
    ] {
        let refused = after.check_source_files(&[bad.as_bytes()], &KVMap::new(), limits());
        assert!(refused.is_err(), "false statement must be refused: {bad}");
        assert_eq!(after.logical_root(&KVMap::new()), root);
    }

    // Arbitrary-precision `Nat` literals (> u64::MAX, e.g. 2^128) must also
    // capture and declare a checked value-chain matcher (`huge.match_1`).
    // (Note: the bounded source seed defines `instDecidableEqNat` via unary
    // `Nat.rec`, so we verify the compiled 3-limb `2^128` matcher plus `rfl`
    // reduction at `0`; full `Init` uses `Nat.beq` for O(1) `2^128` reduction.)
    let huge = check(
        &base,
        r#"
def huge : Nat -> Nat
  | 340282366920938463463374607431768211456 => 17
  | _ => 19
theorem huge_zero : huge 0 = 19 := rfl
"#,
    );
    let huge_env = huge.environment();
    let Some(ConstantInfo::Defn(huge_matcher)) = huge_env.find(&name("huge.match_1")) else {
        panic!("huge.match_1 must be declared for arbitrary-precision Nat literals");
    };
    assert!(
        format!("{:?}", huge_matcher.value).contains("NatLit { limbs: [0, 0, 1] }"),
        "huge.match_1 must preserve full 2^128 NatLit"
    );
    let Some(ConstantInfo::Defn(huge_def)) = huge_env.find(&name("huge")) else {
        panic!("huge missing");
    };
    assert!(mentions(&huge_def.value, &name("huge.match_1")));
    let huge_root = huge.logical_root(&KVMap::new());
    assert!(
        huge.check_source_files(
            &[b"theorem bad_huge : huge 0 = 17 := rfl"],
            &KVMap::new(),
            limits(),
        )
        .is_err()
    );
    assert_eq!(huge.logical_root(&KVMap::new()), huge_root);
}

#[test]
fn dependent_parameters_generalize_into_matcher_discriminants_matching_pin() {
    let after = check(
        &with_unit(),
        r#"
def sumTo (n : Nat) : Nat := match n with
  | .zero => n
  | .succ k => sumTo k + n

def checkedSteps (n : Nat) (h : n = n) : Nat := match n with
  | .zero => 0
  | .succ k => checkedSteps k rfl + 1

def implDep (n : Nat) {h : n = n} : Nat := match n with
  | .zero => 0
  | .succ k => k

def useDep (n : Nat) (h : n = n) : n = n := match n with
  | .zero => h
  | .succ _ => h

theorem steps_ok : checkedSteps 4 rfl = 4 := rfl
theorem steps_eq_1 (h : (0 : Nat) = 0) : checkedSteps 0 h = 0 := checkedSteps.eq_1 h
theorem steps_eq_2 (k : Nat) (h : Nat.succ k = Nat.succ k) :
    checkedSteps (Nat.succ k) h = checkedSteps k rfl + 1 := checkedSteps.eq_2 k h
theorem impl_ok : implDep 3 (h := rfl) = 2 := rfl
theorem use_dep_ok : useDep 2 rfl = rfl := rfl
"#,
    );
    let env = after.environment();
    assert!(
        matches!(
            env.find(&name("checkedSteps.match_1")),
            Some(ConstantInfo::Defn(_))
        ),
        "checkedSteps must declare its own 2-discriminant matcher rather than sharing sumTo.match_1"
    );
    let row = fln_elab::source::matcher::journal::find(env, &name("checkedSteps.match_1"))
        .unwrap()
        .expect("checkedSteps.match_1 journal row");
    assert_eq!(row.num_discrs, 2);
    assert_eq!(row.alt_fields, vec![1, 2]);
    let Some(ConstantInfo::Defn(sunfold)) = env.find(&name("checkedSteps._sunfold")) else {
        panic!("checkedSteps._sunfold missing");
    };
    assert!(mentions(&sunfold.value, &name("checkedSteps.match_1")));
    assert!(
        matches!(
            env.find(&name("implDep.match_1")),
            Some(ConstantInfo::Defn(_))
        ),
        "implicit dependent parameter must produce its own matcher preserving implicit BinderInfo"
    );
    // Negative control: false step count rejected cleanly.
    let root = after.logical_root(&KVMap::new());
    assert!(
        after
            .check_source_files(
                &[b"theorem bad_steps : checkedSteps 4 rfl = 5 := rfl"],
                &KVMap::new(),
                limits(),
            )
            .is_err()
    );
    assert_eq!(after.logical_root(&KVMap::new()), root);

    // Audit edge cases:
    // 1. Pattern variable shadowing a generalized dependent parameter (`| .succ h => h`).
    // 2. Single-arm nullary constructor pattern (`| Unit.unit => 42`) with dependent `h`.
    // 3. Out-of-order dependent discriminants (`match h, n with | h', .succ k => k`)
    //    realizing well-scoped equations.
    let edges = check(
        &with_unit(),
        r#"
inductive One where
  | mk

def shadowDep (n : Nat) (h : n = n) : Nat := match n with
  | .zero => 0
  | .succ h => h

def onlyOne (u : One) (h : u = u) : Nat := match u with
  | One.mk => 42

def outOfOrderDep (n : Nat) (h : n = n) : Nat := match h, n with
  | _, .zero => 0
  | _, .succ k => k

theorem shadow_ok : shadowDep 4 rfl = 3 := rfl
theorem shadow_eq_2 (h_n : Nat) (h_eq : Nat.succ h_n = Nat.succ h_n) :
    shadowDep (Nat.succ h_n) h_eq = h_n := shadowDep.eq_2 h_n h_eq
theorem only_one_ok : onlyOne One.mk rfl = 42 := rfl
theorem out_of_order_eq_2 (k : Nat) (h : Nat.succ k = Nat.succ k) :
    outOfOrderDep (Nat.succ k) h = k := outOfOrderDep.eq_2 k h
"#,
    );
    let edges_env = edges.environment();
    let shadow_row =
        fln_elab::source::matcher::journal::find(edges_env, &name("shadowDep.match_1"))
            .unwrap()
            .expect("shadowDep.match_1 must be declared despite pattern variable shadowing h");
    assert_eq!(shadow_row.num_discrs, 2);
    let one_row = fln_elab::source::matcher::journal::find(edges_env, &name("onlyOne.match_1"))
        .unwrap()
        .expect("onlyOne.match_1 must generalize h on single-arm nullary constructor match");
    assert_eq!(one_row.num_discrs, 2);
    let edges_root = edges.logical_root(&KVMap::new());
    assert!(
        edges
            .check_source_files(
                &[b"theorem bad_shadow : shadowDep 4 rfl = 4 := rfl"],
                &KVMap::new(),
                limits(),
            )
            .is_err()
    );
    assert_eq!(edges.logical_root(&KVMap::new()), edges_root);
}

#[test]
fn indexed_inductive_free_variable_matchers_and_equations_match_pin() {
    let base = check(
        &with_unit(),
        r#"
inductive Vec (A : Type) : Nat → Type where
  | nil : Vec A 0
  | cons : {n : Nat} → A → Vec A n → Vec A (Nat.succ n)

def copyVec {A : Type} {n : Nat} (xs : Vec A n) : Vec A n :=
  match xs with
  | Vec.nil => Vec.nil
  | Vec.cons x tail => Vec.cons x (copyVec tail)

def indexSum {A : Type} {n : Nat} (xs : Vec A n) : Nat :=
  match xs with
  | Vec.nil => n
  | Vec.cons _ tail => Nat.add n (indexSum tail)

def copyTagged {A : Type} (tag : Bool) (n : Nat) (xs : Vec A n) : Vec A n :=
  match tag, xs with
  | _, Vec.nil => Vec.nil
  | _, Vec.cons x tail => Vec.cons x (copyTagged tag _ tail)

def isNil {A : Type} {n : Nat} (xs : Vec A n) : Bool :=
  match xs with
  | Vec.nil => true
  | _ => false

def wildVec {A : Type} (k : Nat) {n : Nat} (xs : Vec A n) : Bool :=
  match k, xs with
  | Nat.zero, _ => true
  | Nat.succ _, _ => false

def first {A : Type} {n : Nat} : Vec A (Nat.succ n) → A
  | Vec.cons x _ => x

def firstNonEmpty {A : Type} (n : Nat) (xs : Vec A n) (h : n = 0 → False) : A :=
  match xs, h with
  | Vec.nil, h => False.elim (h (by rfl))
  | Vec.cons x _, _ => x

def nestedInIndexedArm {A : Type} (n : Nat) (xs : Vec A n) (k : Nat) : Nat :=
  match xs with
  | Vec.nil => match k with | Nat.zero => 0 | Nat.succ m => m
  | Vec.cons _ _ => k

inductive Tree : Nat → Type where
  | leaf : Nat → Tree 0
  | node : ((n : Nat) → Tree n) → Tree 1

def mapTree (f : Nat → Nat) {n : Nat} (t : Tree n) : Tree n :=
  match t with
  | Tree.leaf x => Tree.leaf (f x)
  | Tree.node g => Tree.node (fun k => mapTree f (g k))

inductive Trace (A : Type) (P : A → Type) : ∀ a : A, P a → Type where
  | stop : (a : A) → (v : P a) → Trace A P a v
  | step : (x y : A) → (vx : P x) → (vy : P y) → Trace A P x vx → Trace A P y vy

def copyTrace {A : Type} {P : A → Type} {a : A} {v : P a} (t : Trace A P a v) : Trace A P a v :=
  match t with
  | Trace.stop a v => Trace.stop a v
  | Trace.step x y vx vy child => Trace.step x y vx vy (copyTrace child)

def taggedTrace {A : Type} {P : A → Type} (tag : Bool) {a : A} {v : P a} (t : Trace A P a v) : Trace A P a v :=
  match tag, t with
  | _, Trace.stop a v => Trace.stop a v
  | _, Trace.step x y vx vy child => Trace.step x y vx vy (taggedTrace tag child)

theorem copyVec_nil : copyVec (Vec.nil : Vec Nat 0) = Vec.nil := rfl
theorem copyVec_cons : copyVec (Vec.cons 3 Vec.nil) = Vec.cons 3 Vec.nil := rfl
theorem copyVec_id {A : Type} {n : Nat} (xs : Vec A n) : copyVec xs = xs := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp only [copyVec, ih]

theorem indexSum_nil : indexSum (Vec.nil : Vec Nat 0) = 0 := indexSum.eq_1
theorem indexSum_cons {n : Nat} (x : Nat) (tail : Vec Nat n) :
    indexSum (Vec.cons x tail) = Nat.add (Nat.succ n) (indexSum tail) := indexSum.eq_2 n x tail
theorem indexSum_eval : indexSum (Vec.cons 7 (Vec.cons 8 Vec.nil)) = 3 := rfl
theorem copyTagged_nil (tag : Bool) : copyTagged tag 0 (Vec.nil : Vec Nat 0) = Vec.nil := copyTagged.eq_1 tag
theorem copyTagged_cons {n : Nat} (tag : Bool) (x : Nat) (tail : Vec Nat n) :
    copyTagged tag (Nat.succ n) (Vec.cons x tail) = Vec.cons x (copyTagged tag n tail) :=
  copyTagged.eq_2 tag n x tail
theorem isNil_nil : isNil (Vec.nil : Vec Nat 0) = true := rfl
theorem isNil_cons : isNil (Vec.cons 1 Vec.nil) = false := rfl
theorem wildVec_zero {A : Type} {n : Nat} (xs : Vec A n) : wildVec 0 xs = true := wildVec.eq_1 xs
theorem first_cons : first (Vec.cons 9 Vec.nil) = 9 := rfl
theorem firstNonEmpty_cons (h : 1 = 0 → False) :
    firstNonEmpty 1 (Vec.cons 40 Vec.nil) h = 40 := rfl
theorem nestedInIndexedArm_nil :
    nestedInIndexedArm (A := Nat) 0 Vec.nil 4 = 3 := rfl
theorem nestedInIndexedArm_cons :
    nestedInIndexedArm 1 (Vec.cons 9 Vec.nil) 7 = 7 := rfl
theorem mapTree_leaf (f : Nat → Nat) (x : Nat) :
    mapTree f (Tree.leaf x) = Tree.leaf (f x) := mapTree.eq_1 f x
theorem mapTree_node (f : Nat → Nat) (g : (n : Nat) → Tree n) :
    mapTree f (Tree.node g) = Tree.node (fun k => mapTree f (g k)) := mapTree.eq_2 f g
theorem copyTrace_stop {A : Type} {P : A → Type} (a : A) (v : P a) :
    copyTrace (Trace.stop a v) = Trace.stop a v := copyTrace.eq_1
theorem copyTrace_step {A : Type} {P : A → Type} (a : A) (v : P a) (x : A) (vx : P x)
    (child : Trace A P x vx) :
    copyTrace (Trace.step x a vx v child) = Trace.step x a vx v (copyTrace child) :=
  copyTrace.eq_2 x vx child
theorem taggedTrace_stop {A : Type} {P : A → Type} (a : A) (v : P a) (tag : Bool) :
    taggedTrace tag (Trace.stop a v) = Trace.stop a v := taggedTrace.eq_1 tag
theorem taggedTrace_step {A : Type} {P : A → Type} (a : A) (v : P a) (tag : Bool)
    (x : A) (vx : P x) (child : Trace A P x vx) :
    taggedTrace tag (Trace.step x a vx v child) = Trace.step x a vx v (taggedTrace tag child) :=
  taggedTrace.eq_2 tag x vx child
"#,
    );
    let env = base.environment();

    // `copyVec.match_1` prepends the free index `n` before `xs` (`num_discrs == 2`) and is shared
    // by `indexSum` (or `indexSum.match_1` also matches the same signature).
    let copy_vec_row = fln_elab::source::matcher::journal::find(env, &name("copyVec.match_1"))
        .unwrap()
        .expect("copyVec.match_1 must be declared for free-variable indexed Vec");
    assert_eq!(
        (
            copy_vec_row.num_params,
            copy_vec_row.num_discrs,
            copy_vec_row.alt_fields
        ),
        (1, 2, vec![0, 3])
    );
    let Some(ConstantInfo::Defn(copy_vec_sunfold)) = env.find(&name("copyVec._sunfold")) else {
        panic!("copyVec._sunfold must be declared");
    };
    assert!(mentions(&copy_vec_sunfold.value, &name("copyVec.match_1")));
    assert!(env.find(&name("copyVec.eq_1")).is_some());
    assert!(env.find(&name("copyVec.eq_2")).is_some());

    // `indexSum` uses the prepended index `n` inside its RHS; it must either share
    // `copyVec.match_1` or declare `indexSum.match_1`, and emit both equation theorems.
    let index_sum_sunfold = match env.find(&name("indexSum._sunfold")) {
        Some(ConstantInfo::Defn(def)) => def,
        _ => panic!("indexSum._sunfold must be declared"),
    };
    assert!(
        mentions(&index_sum_sunfold.value, &name("copyVec.match_1"))
            || mentions(&index_sum_sunfold.value, &name("indexSum.match_1"))
    );
    assert!(env.find(&name("indexSum.eq_1")).is_some());
    assert!(env.find(&name("indexSum.eq_2")).is_some());

    // `copyTagged.match_1` prepends `n` before `tag` and `xs` (`num_discrs == 3`).
    let copy_tagged_row =
        fln_elab::source::matcher::journal::find(env, &name("copyTagged.match_1"))
            .unwrap()
            .expect("copyTagged.match_1 must be declared");
    assert_eq!(
        (
            copy_tagged_row.num_params,
            copy_tagged_row.num_discrs,
            copy_tagged_row.alt_fields
        ),
        (1, 3, vec![1, 4])
    );
    assert!(env.find(&name("copyTagged.eq_1")).is_some());
    assert!(env.find(&name("copyTagged.eq_2")).is_some());

    // Wildcard fallback on indexed inductive (`isNil`) and non-destructured indexed discriminant
    // (`wildVec`, which must keep `{n}` as a parameter rather than prepending it).
    let is_nil_row = fln_elab::source::matcher::journal::find(env, &name("isNil.match_1"))
        .unwrap()
        .expect("isNil.match_1 must be declared");
    assert_eq!(is_nil_row.num_discrs, 2);
    let wild_vec_row = fln_elab::source::matcher::journal::find(env, &name("wildVec.match_1"))
        .unwrap()
        .expect("wildVec.match_1 must be declared");
    assert_eq!((wild_vec_row.num_params, wild_vec_row.num_discrs), (2, 2));

    // A captured match whose arm RHS runs a tactic block (`by rfl`) must keep the enclosing
    // body's `aux_names` (never misclassifying it as a header proof) and propagate any real
    // auxiliary declarations / nested inline matchers created during capture.
    let first_non_empty_row =
        fln_elab::source::matcher::journal::find(env, &name("firstNonEmpty.match_1"))
            .unwrap()
            .expect("firstNonEmpty.match_1 must be declared");
    assert_eq!(first_non_empty_row.num_discrs, 3);
    assert!(env.find(&name("firstNonEmpty")).is_some());
    assert!(
        fln_elab::source::matcher::journal::find(env, &name("nestedInIndexedArm.match_1"))
            .unwrap()
            .is_some()
    );

    // Higher-order indexed inductive (`Tree`).
    let map_tree_row = fln_elab::source::matcher::journal::find(env, &name("mapTree.match_1"))
        .unwrap()
        .expect("mapTree.match_1 must be declared");
    assert_eq!(map_tree_row.num_discrs, 2);
    assert!(env.find(&name("mapTree.eq_1")).is_some());
    assert!(env.find(&name("mapTree.eq_2")).is_some());

    // Dependent 2-index telescope (`Trace A P a v`).
    let copy_trace_row = fln_elab::source::matcher::journal::find(env, &name("copyTrace.match_1"))
        .unwrap()
        .expect("copyTrace.match_1 must be declared");
    assert_eq!(
        (
            copy_trace_row.num_params,
            copy_trace_row.num_discrs,
            copy_trace_row.alt_fields
        ),
        (2, 3, vec![2, 5])
    );
    assert!(env.find(&name("copyTrace.eq_1")).is_some());
    assert!(env.find(&name("copyTrace.eq_2")).is_some());

    // `taggedTrace.match_1` hoists bare-FVar index fields `(y, vy)` ahead of `(b, x, vx, child)`.
    let tagged_trace_row =
        fln_elab::source::matcher::journal::find(env, &name("taggedTrace.match_1"))
            .unwrap()
            .expect("taggedTrace.match_1 must be declared");
    assert_eq!(
        (
            tagged_trace_row.num_params,
            tagged_trace_row.num_discrs,
            tagged_trace_row.alt_fields
        ),
        (2, 4, vec![3, 6])
    );
    let Some(ConstantInfo::Defn(tagged_trace_matcher)) = env.find(&name("taggedTrace.match_1"))
    else {
        panic!("taggedTrace.match_1 missing");
    };
    // Inspect h_2's binder type in `taggedTrace.match_1`: skip 2 params + motive + 4 discrs + h_1.
    let mut cursor = &tagged_trace_matcher.base.type_;
    for _ in 0..8 {
        let fln_core::expr::ExprNode::ForallE { body, .. } = cursor.node() else {
            panic!("expected forall in taggedTrace.match_1");
        };
        cursor = body;
    }
    let fln_core::expr::ExprNode::ForallE {
        binder_type: h_2_ty,
        ..
    } = cursor.node()
    else {
        panic!("expected h_2 forall in taggedTrace.match_1");
    };
    // h_2 should take `(y : A) → (vy : P y) → (b : Bool) → ...` (first 2 binders are A and P y,
    // third is Bool).
    let mut h_2_binders = Vec::new();
    let mut cur = h_2_ty;
    for _ in 0..3 {
        let fln_core::expr::ExprNode::ForallE {
            binder_name, body, ..
        } = cur.node()
        else {
            panic!("expected 3+ binders in h_2");
        };
        h_2_binders.push(binder_name.clone());
        cur = body;
    }
    assert_eq!(h_2_binders[0], name("y"));
    assert_eq!(h_2_binders[1], name("vy"));
    assert!(env.find(&name("taggedTrace.eq_1")).is_some());
    assert!(env.find(&name("taggedTrace.eq_2")).is_some());

    // Negative controls: false claims against indexed defs must fail cleanly and leave root intact.
    let root = base.logical_root(&KVMap::new());
    for bad in [
        "theorem bad_indexSum : indexSum (Vec.cons 7 (Vec.cons 8 Vec.nil)) = 2 := rfl",
        "theorem bad_isNil : isNil (Vec.cons 1 Vec.nil) = true := rfl",
        "theorem bad_trace : copyTrace (Trace.stop (A := Nat) (P := fun _ => Nat) 1 2) = Trace.stop 1 3 := rfl",
    ] {
        assert!(
            base.check_source_files(&[bad.as_bytes()], &KVMap::new(), limits())
                .is_err(),
            "false theorem must fail: {bad}"
        );
    }
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn indexed_inductive_constructor_indices_and_impossible_branches_match_pin() {
    let prelude_eq = check(
        &with_unit(),
        r#"
def id.{u} {alpha : Sort u} (a : alpha) : alpha := a

abbrev Eq.ndrec.{u1, u2} {alpha : Sort u2} {a : alpha} {motive : alpha -> Sort u1}
    (m : motive a) {b : alpha} (h : a = b) : motive b :=
  Eq.rec (motive := fun x _ => motive x) m h

def Eq.ndrec_symm.{u1, u2} {alpha : Sort u2} {a : alpha} {motive : alpha -> Sort u1}
    (m : motive a) {b : alpha} (h : b = a) : motive b :=
  Eq.rec (motive := fun x _ => motive x -> motive b) (fun y => y) h m

theorem congrArg.{u, v} {alpha : Sort u} {beta : Sort v} {a1 a2 : alpha}
    (f : alpha -> beta) (h : a1 = a2) : f a1 = f a2 :=
  Eq.rec (motive := fun x _ => f a1 = f x) rfl h
"#,
    );
    let after = check(
        &prelude_eq,
        r#"
inductive Vec (A : Type) : Nat -> Type where
  | nil : Vec A 0
  | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)

def first {A : Type} (n : Nat) (xs : Vec A (Nat.succ n)) : A :=
  match xs with
  | .cons k x tail => x

def rest {A : Type} (n : Nat) (xs : Vec A (Nat.succ n)) : Vec A n :=
  match xs with
  | .cons k x tail => tail

inductive Flag : Type where
  | yes
  | no

inductive Choice : Flag -> Type where
  | yes (n : Nat) : Choice Flag.yes
  | no (x : Nat) : Choice Flag.no

def selected (x : Choice Flag.yes) : Nat :=
  match x with
  | .yes n => n

inductive Grid (A : Type) : Nat -> Nat -> Type where
  | empty : Grid A 0 0
  | mk (n m : Nat) (v : A) : Grid A (Nat.succ n) (Nat.succ m)

def gridVal {A : Type} (n m : Nat) (g : Grid A (Nat.succ n) (Nat.succ m)) : A :=
  match g with
  | .mk _ _ v => v

theorem first_eq {A : Type} (n : Nat) (x : A) (tail : Vec A n) :
    first n (Vec.cons n x tail) = x := first.eq_1 n x tail
theorem rest_eq {A : Type} (n : Nat) (x : A) (tail : Vec A n) :
    rest n (Vec.cons n x tail) = tail := rest.eq_1 n x tail
theorem selected_eq (n : Nat) : selected (Choice.yes n) = n := selected.eq_1 n
theorem gridVal_eq {A : Type} (n m : Nat) (v : A) :
    gridVal n m (Grid.mk n m v) = v := gridVal.eq_1 n m v

theorem pipeline_eval :
    first 0 (rest 1 (rest 2 (Vec.cons 2 5 (Vec.cons 1 7 (Vec.cons 0 42 Vec.nil))))) = 42 := rfl
theorem selected_eval : selected (Choice.yes 2) = 2 := rfl
inductive DepPair (P : Flag -> Type) : Type where
  | mk (f : Flag) (v : P f) : DepPair P

inductive DepIndexed (P : Flag -> Type) : DepPair P -> Type where
  | one (v : P Flag.yes) : DepIndexed P (DepPair.mk Flag.yes v)

def depIndexedVal (P : Flag -> Type) (v : P Flag.yes)
    (d : DepIndexed P (DepPair.mk Flag.yes v)) : P Flag.yes :=
  match d with
  | .one w => w

def idNat (n : Nat) : Nat := n

def firstId {A : Type} (n : Nat) (xs : Vec A (Nat.succ (idNat n))) : A :=
  match xs with
  | .cons k x tail => x

def second (xs : Vec Nat 2) : Nat := match xs with
  | .cons _ x (.cons _ y rest) => y

def secondNil (xs : Vec Nat (Nat.succ (Nat.succ Nat.zero))) : Nat := match xs with
  | .cons _ x (.cons _ y .nil) => y

inductive PolyVec.{u} (A : Type u) : Nat -> Type u where
  | nil : PolyVec A 0
  | cons (n : Nat) (head : A) (tail : PolyVec A n) : PolyVec A (Nat.succ n)

def secondPoly.{u} {A : Type u} (xs : PolyVec A 2) : A := match xs with
  | .cons _ x (.cons _ y rest) => y

def gridGround (g : Grid Nat 2 1) : Nat := match g with
  | .mk _ _ v => v

def sumHeads (n : Nat) (xs ys : Vec Nat n) : Nat := match xs, ys with
  | .nil, .nil => 0
  | .cons _ x xt, .cons _ y yt => Nat.add x y

def sumHeadsWild (n : Nat) (xs ys : Vec Nat n) : Nat := match xs, ys with
  | .nil, .nil => 0
  | .cons _ x xt, _ => x

def sumHeadsPoly.{u} {A : Type u} (n : Nat) (xs ys : PolyVec A n) (fallback : A) : A :=
  match xs, ys with
  | .nil, .nil => fallback
  | .cons _ x xt, .cons _ y yt => y

theorem gridVal_eval : gridVal 0 0 (Grid.mk 0 0 99) = 99 := rfl
theorem firstId_eval : firstId 0 (Vec.cons 0 77 Vec.nil) = 77 := rfl
theorem second_eval : second (Vec.cons 1 7 (Vec.cons 0 9 Vec.nil)) = 9 := rfl
theorem secondNil_eval : secondNil (Vec.cons 1 7 (Vec.cons 0 11 Vec.nil)) = 11 := rfl
theorem secondPoly_eval : secondPoly (PolyVec.cons 1 7 (PolyVec.cons 0 13 PolyVec.nil)) = 13 := rfl
theorem gridGround_eval : gridGround (Grid.mk 1 0 55) = 55 := rfl
theorem sumHeads_nil_eval : sumHeads 0 Vec.nil Vec.nil = 0 := rfl
theorem sumHeads_cons_eval :
    sumHeads 1 (Vec.cons 0 3 Vec.nil) (Vec.cons 0 7 Vec.nil) = 10 := rfl
theorem sumHeadsWild_eval :
    sumHeadsWild 1 (Vec.cons 0 19 Vec.nil) (Vec.cons 0 4 Vec.nil) = 19 := rfl
theorem sumHeadsPoly_eval :
    sumHeadsPoly 1 (PolyVec.cons 0 3 PolyVec.nil) (PolyVec.cons 0 29 PolyVec.nil) 0 = 29 := rfl
"#,
    );
    let env = after.environment();

    // `first.match_1` prepends `n` (`num_params = 1`, `num_discrs = 2`, 1 alt with 3 fields),
    // and `rest` shares `first.match_1` without declaring `rest.match_1` (matching Lean v4.36.0).
    let first_row = fln_elab::source::matcher::journal::find(env, &name("first.match_1"))
        .unwrap()
        .expect("first.match_1 must be declared for Vec A (Nat.succ n)");
    assert_eq!(
        (
            first_row.num_params,
            first_row.num_discrs,
            first_row.alt_fields
        ),
        (1, 2, vec![3])
    );
    assert!(
        env.find(&name("rest.match_1")).is_none(),
        "rest must share first.match_1"
    );
    let Some(ConstantInfo::Defn(rest_def)) = env.find(&name("rest")) else {
        panic!("rest missing");
    };
    assert!(mentions(&rest_def.value, &name("first.match_1")));

    // `selected.match_1` has ground constructor index `Flag.yes` (`num_params = 0`, `num_discrs = 1`).
    let selected_row = fln_elab::source::matcher::journal::find(env, &name("selected.match_1"))
        .unwrap()
        .expect("selected.match_1 must be declared for Choice Flag.yes");
    assert_eq!(
        (
            selected_row.num_params,
            selected_row.num_discrs,
            selected_row.alt_fields
        ),
        (0, 1, vec![1])
    );

    // `gridVal.match_1` handles 2 simultaneous constructor indices (`Nat.succ n`, `Nat.succ m`).
    let grid_row = fln_elab::source::matcher::journal::find(env, &name("gridVal.match_1"))
        .unwrap()
        .expect("gridVal.match_1 must be declared for Grid A (Nat.succ n) (Nat.succ m)");
    assert_eq!(
        (
            grid_row.num_params,
            grid_row.num_discrs,
            grid_row.alt_fields
        ),
        (1, 3, vec![3])
    );

    // `firstId.match_1` unfolds `idNat n` via whnf during both FVar collection and index solving,
    // while `depIndexedVal` (dependent Sigma-like constructor index `DepPair.mk`) falls back cleanly
    // without generating an ill-typed non-dependent `casesOn` projection.
    assert!(
        fln_elab::source::matcher::journal::find(env, &name("firstId.match_1"))
            .unwrap()
            .is_some()
    );
    assert!(env.find(&name("depIndexedVal")).is_some());

    // Nested & simultaneous concrete-index patterns solve constructor length fields via `Eq.ndrec`.
    let second_row = fln_elab::source::matcher::journal::find(env, &name("second.match_1"))
        .unwrap()
        .expect("second.match_1 must be declared for Vec Nat 2 nested .cons");
    assert_eq!(
        (
            second_row.num_params,
            second_row.num_discrs,
            second_row.alt_fields
        ),
        (0, 1, vec![3])
    );
    let second_nil_row = fln_elab::source::matcher::journal::find(env, &name("secondNil.match_1"))
        .unwrap()
        .expect("secondNil.match_1 must be declared for Nat.succ-formed index + literal pattern");
    assert_eq!(
        (
            second_nil_row.num_params,
            second_nil_row.num_discrs,
            second_nil_row.alt_fields
        ),
        (0, 1, vec![2])
    );
    let second_poly_row =
        fln_elab::source::matcher::journal::find(env, &name("secondPoly.match_1"))
            .unwrap()
            .expect("secondPoly.match_1 must be declared for polymorphic PolyVec A 2");
    assert_eq!(
        (
            second_poly_row.num_params,
            second_poly_row.num_discrs,
            second_poly_row.alt_fields
        ),
        (1, 1, vec![3])
    );
    let grid_ground_row =
        fln_elab::source::matcher::journal::find(env, &name("gridGround.match_1"))
            .unwrap()
            .expect("gridGround.match_1 must be declared for Grid Nat 2 1");
    assert_eq!(
        (
            grid_ground_row.num_params,
            grid_ground_row.num_discrs,
            grid_ground_row.alt_fields
        ),
        (0, 1, vec![1])
    );

    // Shared-index multi-discriminant indexed matchers (`sumHeads`, `sumHeadsWild`, `sumHeadsPoly`).
    let sum_heads_row = fln_elab::source::matcher::journal::find(env, &name("sumHeads.match_1"))
        .unwrap()
        .expect("sumHeads.match_1 must be declared for shared-index Vec Nat n discriminants");
    assert_eq!(
        (
            sum_heads_row.num_params,
            sum_heads_row.num_discrs,
            sum_heads_row.alt_fields
        ),
        (0, 3, vec![0, 5])
    );
    let sum_heads_wild_row =
        fln_elab::source::matcher::journal::find(env, &name("sumHeadsWild.match_1"))
            .unwrap()
            .expect(
                "sumHeadsWild.match_1 must be declared for shared-index with wildcard second discr",
            );
    assert_eq!(
        (
            sum_heads_wild_row.num_params,
            sum_heads_wild_row.num_discrs,
            sum_heads_wild_row.alt_fields
        ),
        (0, 3, vec![0, 4])
    );
    let sum_heads_poly_row = fln_elab::source::matcher::journal::find(
        env,
        &name("sumHeadsPoly.match_1"),
    )
    .unwrap()
    .expect(
        "sumHeadsPoly.match_1 must be declared for universe-polymorphic shared-index PolyVec A n",
    );
    assert_eq!(
        (
            sum_heads_poly_row.num_params,
            sum_heads_poly_row.num_discrs,
            sum_heads_poly_row.alt_fields
        ),
        (1, 3, vec![0, 5])
    );

    // Negative controls: false statements must fail cleanly and leave logical_root unchanged.
    let root = after.logical_root(&KVMap::new());
    for bad in [
        "theorem bad_first : first 0 (Vec.cons 0 42 Vec.nil) = 7 := rfl",
        "theorem bad_selected : selected (Choice.yes 2) = 3 := rfl",
        "theorem bad_grid : gridVal 0 0 (Grid.mk 0 0 99) = 1 := rfl",
        "theorem bad_second : second (Vec.cons 1 7 (Vec.cons 0 9 Vec.nil)) = 7 := rfl",
        "theorem bad_second_nil : secondNil (Vec.cons 1 7 (Vec.cons 0 11 Vec.nil)) = 7 := rfl",
        "theorem bad_grid_ground : gridGround (Grid.mk 1 0 55) = 54 := rfl",
        "theorem bad_sum_heads : sumHeads 1 (Vec.cons 0 3 Vec.nil) (Vec.cons 0 7 Vec.nil) = 9 := rfl",
        "theorem bad_sum_heads_poly : sumHeadsPoly 1 (PolyVec.cons 0 3 PolyVec.nil) (PolyVec.cons 0 29 PolyVec.nil) 0 = 3 := rfl",
    ] {
        assert!(
            after
                .check_source_files(&[bad.as_bytes()], &KVMap::new(), limits())
                .is_err(),
            "false theorem must fail: {bad}"
        );
    }
    assert_eq!(after.logical_root(&KVMap::new()), root);
}

#[test]
fn named_equation_discriminants_and_theorem_matchers_match_pin() {
    let after = check(
        &with_unit(),
        r#"
inductive Flag : Type where
  | off
  | on

def zeroBranch (n : Nat) (h : n = Nat.zero) : Nat := n
def succBranch (n k : Nat) (h : n = Nat.succ k) : Nat := k

def predecessor (n : Nat) : Nat :=
  match h : n with
  | Nat.zero => zeroBranch n h
  | Nat.succ k => succBranch n k h

theorem predecessor_eval : predecessor 5 = 4 := rfl

def classify (f : Flag) : Nat :=
  match h : f with
  | Flag.off => 0
  | Flag.on => 1

def anonClassify (f : Flag) : Nat :=
  match _ : f with
  | Flag.off => 0
  | Flag.on => 1

theorem classify_eval : classify Flag.on = 1 := rfl
theorem anon_eval : anonClassify Flag.off = 0 := rfl

theorem dependent (n : Nat) : n = n :=
  match h : n with
  | Nat.zero => rfl
  | Nat.succ k => rfl

theorem flag_self : forall f : Flag, f = f
  | Flag.on => by
    have h : Flag.on = Flag.on := rfl
    exact h
  | Flag.off => rfl

inductive Vec (A : Type) : Nat -> Type where
  | nil : Vec A Nat.zero
  | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)

def vecEq (n : Nat) (xs : Vec Nat n) : Nat :=
  match h : xs with
  | Vec.nil => 0
  | Vec.cons _ x _ => x

theorem vecEq_nil : vecEq 0 Vec.nil = 0 := rfl
theorem vecEq_cons : vecEq 1 (Vec.cons 0 42 Vec.nil) = 42 := rfl

def shadowEq (n : Nat) : Nat :=
  match h : n with
  | Nat.zero => 0
  | Nat.succ h => 1

theorem shadowEq_eval : shadowEq 3 = 1 := rfl

def applyFlag (g : Flag -> Nat) (f : Flag) : Nat := g f
theorem header_match : applyFlag (fun | Flag.on => 1 | Flag.off => 2) Flag.on = 1 := rfl
"#,
    );
    let env = after.environment();

    // `def predecessor` declares `predecessor.match_1` with `h` fields `[1, 2]`.
    let pred_row = fln_elab::source::matcher::journal::find(env, &name("predecessor.match_1"))
        .unwrap()
        .expect("predecessor.match_1 must be declared for match h : n");
    assert_eq!(
        (
            pred_row.num_params,
            pred_row.num_discrs,
            pred_row.alt_fields,
            pred_row.u_elim_pos
        ),
        (0, 1, vec![1, 2], Some(0))
    );
    let Some(ConstantInfo::Defn(pred_def)) = env.find(&name("predecessor")) else {
        panic!("predecessor missing");
    };
    assert!(mentions(&pred_def.value, &name("predecessor.match_1")));

    // `def classify` declares `classify.match_1` (`[1, 1]`), and `anonClassify` (`match _ : f`)
    // shares `classify.match_1`.
    let class_row = fln_elab::source::matcher::journal::find(env, &name("classify.match_1"))
        .unwrap()
        .expect("classify.match_1 must be declared for match h : f");
    assert_eq!(
        (
            class_row.num_params,
            class_row.num_discrs,
            class_row.alt_fields
        ),
        (0, 1, vec![1, 1])
    );
    assert!(env.find(&name("anonClassify.match_1")).is_none());
    let Some(ConstantInfo::Defn(anon_def)) = env.find(&name("anonClassify")) else {
        panic!("anonClassify missing");
    };
    assert!(mentions(&anon_def.value, &name("classify.match_1")));

    // Theorem proof bodies use Lean's child DeclNameGenerator (`match_1_1`), whereas a match in a
    // theorem's header/type uses the parent generator (`match_1`).
    let dep_row = fln_elab::source::matcher::journal::find(env, &name("dependent.match_1_1"))
        .unwrap()
        .expect("dependent.match_1_1 must be declared for theorem proof-body match h : n");
    assert_eq!(
        (
            dep_row.num_params,
            dep_row.num_discrs,
            dep_row.alt_fields,
            dep_row.u_elim_pos
        ),
        (0, 1, vec![1, 2], None)
    );
    assert!(env.find(&name("dependent.match_1")).is_none());

    let flag_row = fln_elab::source::matcher::journal::find(env, &name("flag_self.match_1_1"))
        .unwrap()
        .expect("flag_self.match_1_1 must be declared for equation-style theorem");
    assert_eq!(
        (
            flag_row.num_params,
            flag_row.num_discrs,
            flag_row.alt_fields,
            flag_row.u_elim_pos
        ),
        (0, 1, vec![0, 0], None)
    );
    assert!(env.find(&name("flag_self.match_1")).is_none());

    assert!(env.find(&name("header_match.match_1")).is_some());
    assert!(env.find(&name("header_match.match_1_1")).is_none());

    // Dependent indexed `match h : xs with` (where `xs : Vec Nat n` depends on index `n`)
    // falls back cleanly without emitting an ill-typed homogeneous `Eq` matcher.
    assert!(env.find(&name("vecEq.match_1")).is_none());
    // `shadowEq` (`match h : n with | Nat.zero => 0 | Nat.succ h => 1`) shares `predecessor.match_1`
    // because Lean permits `h : n = h✝.succ` to shadow the pattern variable `h : Nat`.
    assert!(env.find(&name("shadowEq.match_1")).is_none());
    let Some(ConstantInfo::Defn(shadow_def)) = env.find(&name("shadowEq")) else {
        panic!("shadowEq missing");
    };
    assert!(mentions(&shadow_def.value, &name("predecessor.match_1")));

    // Negative controls: wrong values and mismatched equality types must fail cleanly.
    let root = after.logical_root(&KVMap::new());
    for bad in [
        "theorem bad_pred : predecessor 5 = 5 := rfl",
        "theorem bad_class : classify Flag.on = 0 := rfl",
        "theorem bad_h (n : Nat) : n = n := match h : n with | Nat.zero => h | Nat.succ k => h",
    ] {
        assert!(
            after
                .check_source_files(&[bad.as_bytes()], &KVMap::new(), limits())
                .is_err(),
            "invalid statement must be refused: {bad}"
        );
    }
    assert_eq!(after.logical_root(&KVMap::new()), root);
}

/// What a sparse `casesOn` is made of, which the seed omits.
const HAS_NOT_BIT: &str = r#"
def bitCheck : Nat -> Nat -> Nat
  | 0, _ => 0
  | Nat.succ _, 0 => 1
  | Nat.succ m, Nat.succ k => bitCheck m k

def Nat.hasNotBit (m n : Nat) : Prop :=
  Ne (bitCheck m n) 99

axiom Nat.ne_of_beq_eq_false {n m : Nat} (h : Eq (Nat.beq n m) Bool.false) : Ne n m
"#;

#[test]
fn sparse_cases_on_combinators_declare_reuse_and_split_cleanly() {
    let after = check(
        &check(&with_unit(), HAS_NOT_BIT),
        r#"
inductive Tri : Type where
  | a
  | b
  | c

def priority (x y : Tri) : Nat := match x, y with
  | Tri.b, _ => 1
  | _, Tri.b => 2
  | _, _ => 3

theorem priority_first : priority Tri.b Tri.a = 1 := rfl
theorem priority_second : priority Tri.a Tri.b = 2 := rfl
theorem priority_fallback : priority Tri.c Tri.a = 3 := rfl

-- A second definition splitting `Tri` on `[Tri.b]` reuses `priority._sparseCasesOn_1`.
def secondSparse (x : Tri) (n : Nat) : Nat := match x, n with
  | Tri.b, _ => 10
  | _, Nat.zero => 20
  | _, _ => 30

theorem secondSparse_b : secondSparse Tri.b 7 = 10 := rfl
theorem secondSparse_zero : secondSparse Tri.c 0 = 20 := rfl
theorem secondSparse_other : secondSparse Tri.a 5 = 30 := rfl

-- Exhaustive match over all constructors must NOT emit a sparse casesOn.
def exhaustive (x : Tri) : Nat := match x with
  | Tri.a => 1
  | Tri.b => 2
  | Tri.c => 3

-- `split` tactic works cleanly over a `_sparseCasesOn_1`-backed matcher.
theorem priority_ge_one (x y : Tri) : Eq (priority x y) (priority x y) := by
  unfold priority
  split <;> rfl

-- Recursive inductive with 3 constructors (`Tree.rec` has IH binders): `_sparseCasesOn_1` + `split`.
inductive Tree : Type where
  | empty
  | leaf (n : Nat)
  | branch (l r : Tree)

def treeTag (t : Tree) (y : Tri) : Nat := match t, y with
  | Tree.leaf n, _ => n
  | _, Tri.b => 1
  | _, _ => 2

theorem treeTag_leaf : treeTag (Tree.leaf 9) Tri.a = 9 := rfl
theorem treeTag_branch_b : treeTag (Tree.branch Tree.empty Tree.empty) Tri.b = 1 := rfl
theorem treeTag_empty_c : treeTag Tree.empty Tri.c = 2 := rfl

theorem treeTag_split (t : Tree) (y : Tri) : Eq (treeTag t y) (treeTag t y) := by
  unfold treeTag
  split <;> rfl

-- 2-field matched constructor (`Tree.branch l r`) in `_sparseCasesOn_1` + `split` (tests head_beta).
def treeBranchTag (t : Tree) (y : Tri) : Nat := match t, y with
  | Tree.branch l r, _ => 7
  | _, Tri.b => 1
  | _, _ => 2

theorem treeBranchTag_branch : treeBranchTag (Tree.branch Tree.empty Tree.empty) Tri.c = 7 := rfl
theorem treeBranchTag_split (t : Tree) (y : Tri) : Eq (treeBranchTag t y) (treeBranchTag t y) := by
  unfold treeBranchTag
  split <;> rfl
"#,
    );
    let env = after.environment();
    assert!(
        matches!(
            env.find(&name("treeTag._sparseCasesOn_1")),
            Some(ConstantInfo::Defn(_))
        ),
        "treeTag._sparseCasesOn_1 must be declared for recursive Tree"
    );
    assert!(
        matches!(
            env.find(&name("treeBranchTag._sparseCasesOn_1")),
            Some(ConstantInfo::Defn(_))
        ),
        "treeBranchTag._sparseCasesOn_1 must be declared for 2-field Tree.branch"
    );
    let sparse_name = name("priority._sparseCasesOn_1");
    assert!(
        matches!(env.find(&sparse_name), Some(ConstantInfo::Defn(_))),
        "priority._sparseCasesOn_1 must be declared"
    );
    assert!(
        fln_elab::eliminator_tags::read(env, fln_elab::eliminator_tags::TagKind::SparseCasesOn)
            .unwrap()
            .contains(&sparse_name),
        "priority._sparseCasesOn_1 must be tagged SparseCasesOn"
    );
    assert_eq!(
        fln_elab::reducibility::table(env)
            .unwrap()
            .get(&sparse_name),
        Some(fln_elab::reducibility::Reducibility::Reducible),
        "priority._sparseCasesOn_1 must be @[reducible]"
    );
    let Some(ConstantInfo::Defn(priority_match)) = env.find(&name("priority.match_1")) else {
        panic!("priority.match_1 missing");
    };
    assert!(mentions(&priority_match.value, &sparse_name));
    // Early-leaf selection: `priority.match_1` must invoke `priority._sparseCasesOn_1`
    // exactly twice (once for `x`, once in the else branch for `y`) — never inside `x = Tri.b`.
    let count_const = |expr: &fln_core::expr::Expr, target: &Name| -> usize {
        use fln_core::expr::ExprNode;
        let mut count = 0usize;
        let mut stack = vec![expr];
        while let Some(e) = stack.pop() {
            match e.node() {
                ExprNode::Const { name, .. } if name == target => count += 1,
                ExprNode::App { f, a } => stack.extend([f, a]),
                ExprNode::Lam {
                    binder_type, body, ..
                }
                | ExprNode::ForallE {
                    binder_type, body, ..
                } => stack.extend([binder_type, body]),
                ExprNode::MData { expr, .. } | ExprNode::Proj { expr, .. } => stack.push(expr),
                ExprNode::LetE {
                    type_, value, body, ..
                } => stack.extend([type_, value, body]),
                _ => {}
            }
        }
        count
    };
    assert_eq!(
        count_const(&priority_match.value, &sparse_name),
        2,
        "priority.match_1 must not redundantly split y inside shadowed x = Tri.b arm"
    );
    // Reused both inside `priority.match_1` (no `_sparseCasesOn_2`) and across `secondSparse.match_1`.
    assert!(env.find(&name("priority._sparseCasesOn_2")).is_none());
    assert!(env.find(&name("secondSparse._sparseCasesOn_1")).is_none());
    let Some(ConstantInfo::Defn(second_match)) = env.find(&name("secondSparse.match_1")) else {
        panic!("secondSparse.match_1 missing");
    };
    assert!(mentions(&second_match.value, &sparse_name));
    assert!(env.find(&name("exhaustive._sparseCasesOn_1")).is_none());

    // Negative control: wrong values must be refused without altering state.
    let root = after.logical_root(&KVMap::new());
    assert!(
        after
            .check_source_files(
                &[b"theorem bad_priority : priority Tri.a Tri.b = 3 := rfl"],
                &KVMap::new(),
                limits(),
            )
            .is_err()
    );
    assert_eq!(after.logical_root(&KVMap::new()), root);
}

/// What a proof declares on the side stays with it, as at the pin: no other declaration uses the
/// matcher or the sparse `casesOn` again. Definitions share what earlier definitions declared.
#[test]
fn what_a_proof_declared_is_not_shared() {
    let after = check(
        &check(&with_unit(), HAS_NOT_BIT),
        r#"
inductive C : Type where | a : C | b : C | c : C | d : C
theorem u1 (x : C) (p : Prop) (h : p) : p := match x with | .b => h | _ => h
theorem u2 (x : C) (p : Prop) (h : p) : p := match x with | .b => h | _ => h
def f2 (x : C) : Nat := match x with | .b => 1 | _ => 2
def f3 (x : C) : Nat := match x with | .b => 1 | _ => 2
def g (x y : C) : Nat := match x, y with | .b, .b => 1 | _, _ => 2
"#,
    );
    let env = after.environment();
    let value = |constant: &str| match env.find(&name(constant)) {
        Some(ConstantInfo::Defn(definition)) => definition.value.clone(),
        other => panic!("{constant}: {other:?}"),
    };
    for (matcher, sparse) in [
        ("u1.match_1_1", "u1._sparseCasesOn_1_1"),
        ("u2.match_1_1", "u2._sparseCasesOn_1_1"),
        ("f2.match_1", "f2._sparseCasesOn_1"),
        ("g.match_1", "f2._sparseCasesOn_1"),
    ] {
        assert!(mentions(&value(matcher), &name(sparse)), "{matcher}");
    }
    assert!(mentions(&value("f3"), &name("f2.match_1")));
    for constant in ["f3.match_1", "f3._sparseCasesOn_1", "g._sparseCasesOn_1"] {
        assert!(env.find(&name(constant)).is_none(), "{constant}");
    }
    // An alternative without fields takes a `Unit` whose name nobody can use
    // (`mkSimpleThunkType`).
    let mut type_ = &env.statement(&name("u1.match_1_1")).unwrap().type_;
    for _ in 0..2 {
        let fln_core::expr::ExprNode::ForallE { body, .. } = type_.node() else {
            panic!("{type_:?}")
        };
        type_ = body;
    }
    let fln_core::expr::ExprNode::ForallE { binder_type, .. } = type_.node() else {
        panic!("{type_:?}")
    };
    let fln_core::expr::ExprNode::ForallE { binder_name, .. } = binder_type.node() else {
        panic!("{binder_type:?}")
    };
    assert_eq!(*binder_name, name("_"));
}

#[test]
fn dependent_pattern_lambda_declares_inline_matcher_and_guards_external_deps() {
    let after = check(
        &with_unit(),
        r#"
def identity : forall A : Type, A -> A := fun | A, value => value

theorem kept : identity Nat 11 = 11 := rfl

-- Duplicate discriminant `x, x` must not over-promote `x` into a single parameter.
def dupDiscr (x : Nat) : Nat :=
  let r := match x, x with
    | Nat.zero, _ => 0
    | Nat.succ n, _ => n
  r

theorem dupDiscr_eval : dupDiscr 3 = 2 := rfl

-- External local depending on `A` must prevent unsound generalization of `A`.
def withExternalDep (A : Type) (x : A) (extra : A) : A :=
  let r : A := match A, x with
    | _, _ => extra
  r

theorem withExternalDep_eval : withExternalDep Nat 1 9 = 9 := rfl
"#,
    );
    let env = after.environment();
    let row = fln_elab::source::matcher::journal::find(env, &name("identity.match_1"))
        .unwrap()
        .expect("identity.match_1 must be declared for dependent pattern lambda");
    assert_eq!(
        (row.num_params, row.num_discrs, row.alt_fields),
        (0, 2, vec![2])
    );
    let Some(ConstantInfo::Defn(id_def)) = env.find(&name("identity")) else {
        panic!("identity missing");
    };
    assert!(mentions(&id_def.value, &name("identity.match_1")));

    // Negative control: wrong result must fail cleanly.
    let root = after.logical_root(&KVMap::new());
    assert!(
        after
            .check_source_files(
                &[b"theorem bad_kept : identity Nat 11 = 12 := rfl"],
                &KVMap::new(),
                limits(),
            )
            .is_err()
    );
    assert_eq!(after.logical_root(&KVMap::new()), root);
}
