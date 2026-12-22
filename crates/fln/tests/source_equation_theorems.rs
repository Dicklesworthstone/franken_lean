//! Equation theorems a source command names are generated before it and admitted through both
//! checkers (the pin's reserved-name action, vendored `Lean/Meta/Eqns.lean`); `rw [f]`
//! rewrites with them (`withRWRulesSeq`, vendored `Lean/Elab/Tactic/Rewrite.lean`).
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
fn reject(base: &Engine, source: &str) -> String {
    let root = base.logical_root(&KVMap::new());
    let error = base
        .check_source_files(&[source.as_bytes()], &KVMap::new(), limits())
        .expect_err(source);
    assert_eq!(base.logical_root(&KVMap::new()), root);
    format!("{} {:?}", error.disposition().0, error)
}
fn name(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

#[test]
fn a_named_equation_is_generated_admitted_and_used() {
    let base = check(&engine(), "def wrapped (n : Nat) : Nat := n + 1");
    assert!(!base.environment().contains(&name("wrapped.eq_1")));
    let after = check(
        &base,
        "theorem result (n : Nat) : wrapped n = n + 1 := wrapped.eq_1 n",
    );
    let Some(ConstantInfo::Thm(theorem)) = after.environment().find(&name("wrapped.eq_1")) else {
        panic!("wrapped.eq_1 is not an admitted theorem");
    };
    assert!(theorem.base.level_params.is_empty());
    assert!(!after.environment().contains(&name("wrapped.eq_def")));
    let unfolded = check(
        &base,
        "theorem result : wrapped = fun n => n + 1 := wrapped.eq_unfold",
    );
    // `eq_unfold` is built from the unfolding theorem, which is generated first.
    for generated in ["wrapped.eq_def", "wrapped.eq_unfold"] {
        assert!(
            unfolded.environment().contains(&name(generated)),
            "{generated}"
        );
    }
}

#[test]
fn rewriting_with_a_definition_uses_its_equations_at_the_goal_and_hypotheses() {
    let base = check(&engine(), "def wrapped (n : Nat) : Nat := n + 1");
    check(
        &base,
        "theorem result (n : Nat) : wrapped (wrapped n) = n + 1 + 1 := by rw [wrapped, wrapped]",
    );
    check(
        &base,
        "theorem result (n : Nat) (h : wrapped n = 5) : n + 1 = 5 := by\n  rw [wrapped] at h\n  exact h",
    );
    check(
        &base,
        "theorem result (n : Nat) : n + 1 = wrapped n := by rw [← wrapped]",
    );
    let refused = reject(&base, "theorem bad (n : Nat) : n = n := by rw [wrapped]");
    assert!(refused.contains("RewriteEquations"), "{refused}");
    reject(
        &base,
        "theorem bad (n : Nat) : wrapped n = n := by rw [wrapped]",
    );
}

#[test]
fn an_equation_beyond_the_generated_ones_is_an_unknown_identifier() {
    let base = check(&engine(), "def wrapped (n : Nat) : Nat := n + 1");
    let refused = reject(
        &base,
        "theorem bad : True := (fun _ => True.intro) wrapped.eq_2",
    );
    assert!(refused.contains("UnknownConstant"), "{refused}");
    assert!(!refused.starts_with("capability"), "{refused}");
}

const MATCHING: &str = "def pred' : Nat → Nat\n  | 0 => 0\n  | n+1 => n
def fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n+2 => fib n + fib (n+1)
def pr : Nat → Nat → Nat\n  | 0, _ => 0\n  | k+1, m => pr k m + m
def bool2 : Bool → Bool → Bool\n  | true, true => true\n  | _, _ => false
def nested : Nat → Nat → Nat\n  | 0, m => match m with | 0 => 0 | m => m\n  | n+1, m => nested n m
section\nvariable (k : Nat)\ndef addk : Nat → Nat\n  | 0 => k\n  | n+1 => addk n + 1\nend
def k2 : Nat → Nat := fun n => match n with\n  | 0 => 1\n  | m+1 => m";

#[test]
fn the_equations_of_a_definition_by_matching_are_proved_and_admitted() {
    let base = check(&engine(), MATCHING);
    for (generated, source) in [
        (
            "pred'.eq_2",
            "theorem t (n : Nat) : pred' (n + 1) = n := pred'.eq_2 n",
        ),
        (
            "fib.eq_3",
            "theorem t (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := fib.eq_3 n",
        ),
        (
            "pr.eq_2",
            "theorem t (n m : Nat) : pr (n + 1) m = pr n m + m := pr.eq_2 m n",
        ),
        (
            "bool2.eq_2",
            "theorem t (a b : Bool) (h : a = true → b = true → False) : bool2 a b = false :=
  bool2.eq_2 a b h",
        ),
        (
            "fib.eq_2",
            "theorem t : fib 0 + fib 1 = 1 := by rw [fib, fib]",
        ),
        (
            "addk.eq_2",
            "theorem t (k n : Nat) : addk k (n + 1) = addk k n + 1 := addk.eq_2 k n",
        ),
        (
            "k2.eq_2",
            "theorem t (n : Nat) : k2 (n + 1) = n := k2.eq_2 n",
        ),
    ] {
        let after = check(&base, source);
        let Some(ConstantInfo::Thm(theorem)) = after.environment().find(&name(generated)) else {
            panic!("{generated} is not an admitted theorem");
        };
        assert!(theorem.base.level_params.is_empty(), "{generated}");
    }
    // A wrong statement is still refused by the kernel, and an equation past the alternatives
    // is no name the pin reserves.
    reject(
        &base,
        "theorem bad (n : Nat) : pred' (n + 1) = n + 1 := pred'.eq_2 n",
    );
    let refused = reject(
        &base,
        "theorem bad : True := (fun _ => True.intro) pred'.eq_3",
    );
    assert!(refused.contains("UnknownConstant"), "{refused}");
}

#[test]
fn recursive_method_equations_support_direct_proofs_and_rewriting() {
    let base = check(
        &engine(),
        "inductive Chain where
  | leaf
  | next (t : Chain)
def Chain.depth : Chain → Nat
  | .leaf => 0
  | .next t => t.depth + 1",
    );
    let root = base.logical_root(&KVMap::new());
    assert!(!base.environment().contains(&name("Chain.depth.eq_2")));
    for proof in ["Chain.depth.eq_2 t", "by rw [Chain.depth]"] {
        let after = check(
            &base,
            &format!("theorem step (t : Chain) : (Chain.next t).depth = t.depth + 1 := {proof}"),
        );
        for theorem in ["Chain.depth.eq_1", "Chain.depth.eq_2", "step"] {
            assert!(matches!(
                after.environment().find(&name(theorem)),
                Some(ConstantInfo::Thm(_))
            ));
        }
    }
    let refused = reject(
        &base,
        "theorem bad (t : Chain) : (Chain.next t).depth = t.depth := Chain.depth.eq_2 t",
    );
    assert!(refused.starts_with("elaboration"), "{refused}");
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn an_equation_can_split_an_indexed_major_behind_a_wildcard() {
    use fln_core::expr::ExprNode;

    // The recursive call keeps the flag. Even in the false case reduction
    // needs the constructor of the indexed argument.
    let base = check(
        &engine(),
        "inductive Steps : Nat → Type where
  | nil : Steps 0
  | next : Steps n → Steps (Nat.succ n)
def countIf : Bool → Steps n → Nat
  | false, _ => 0
  | true, .nil => 0
  | true, .next xs => Nat.succ (countIf true xs)",
    );
    let root = base.logical_root(&KVMap::new());
    let statement = "theorem zero (xs : Steps n) : countIf false xs = 0";
    assert!(!base.environment().contains(&name("countIf.eq_1")));
    let refused = reject(&base, &format!("{statement} := rfl"));
    assert!(refused.starts_with("elaboration"), "{refused}");
    for proof in [
        "countIf.eq_1 xs",
        "by rw [countIf]",
        "by simp only [countIf]",
    ] {
        let after = check(&base, &format!("{statement} := {proof}"));
        for theorem in ["countIf.eq_1", "countIf.eq_2", "countIf.eq_3", "zero"] {
            assert!(matches!(
                after.environment().find(&name(theorem)),
                Some(ConstantInfo::Thm(_))
            ));
        }
        // Specializing the flag leaves the vector as the second binder,
        // still scoped at its original position after the index and flag.
        let Some(ConstantInfo::Thm(first)) = after.environment().find(&name("countIf.eq_1")) else {
            panic!("missing first equation");
        };
        let ExprNode::ForallE { body, .. } = first.base.type_.node() else {
            panic!("missing index");
        };
        let ExprNode::ForallE { binder_name, .. } = body.node() else {
            panic!("missing indexed argument");
        };
        let binder = fln_core::name::hygiene::extract_macro_scopes(binder_name).unwrap();
        assert_eq!(binder.name, name("x"));
        assert_eq!(binder.scopes, [2]);
        // Selecting this family in one simp call does not register it as
        // a nonrecursive definition for persistent simp export.
        assert!(
            fln_elab::source::scope::simp::equations::prepare_pattern_owned(
                after.environment(),
                &name("countIf"),
                limits().admission.kernel
            )
            .unwrap()
            .is_empty()
        );
    }
    let collision = unrelated_theorem(&base, "countIf.eq_1");
    let refused = reject(
        &collision,
        &format!("{statement} := by simp only [countIf]"),
    );
    assert!(refused.contains("UnsupportedDeclaration"), "{refused}");
    let refused = reject(
        &base,
        "theorem wrong (xs : Steps n) : countIf false xs = 1 := countIf.eq_1 xs",
    );
    assert!(refused.starts_with("elaboration"), "{refused}");
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn constructor_index_equations_retain_inferred_binders() {
    let _ = check(
        &engine(),
        "inductive V : Nat → Type where
  | nil : V 0
  | cons : Nat → V n → V (n+1)
def hd : V (n+1) → Nat
  | .cons a _ => a
theorem get {n : Nat} (a : Nat) (xs : V n) : hd (V.cons a xs) = a := hd.eq_1 a xs",
    );
}

#[test]
fn previously_realized_pattern_equations_keep_source_simp_fallback() {
    use fln_elab::source::scope::simp;

    let base = engine();
    for proof in [
        "",
        "theorem first : pred' 0 = 0 := pred'.eq_1",
        "theorem first : pred' 0 = 0 := by rw [pred']",
    ] {
        // Keep the definition, first request and attribute in one source file:
        // source ownership permits default simple-equation preparation here.
        let after = check(
            &base,
            &format!(
                "def pred' : Nat → Nat\n  | 0 => 0\n  | n+1 => n\n\
                 {proof}\nattribute [simp] pred'\n\
                 theorem simplified : pred' 0 = 0 := by simp"
            ),
        );
        for equation in ["pred'.eq_1", "pred'.eq_2"] {
            assert!(
                matches!(
                    after.environment().find(&name(equation)),
                    Some(ConstantInfo::Thm(_))
                ),
                "{proof}: {equation} remains a checked pattern equation"
            );
        }
        assert!(matches!(
            simp::equations::prepare_owned(
                after.environment(),
                &name("pred'"),
                limits().admission.kernel
            )
            .unwrap(),
            simp::equations::Preparation::Unsupported
        ));
        // Preserving source unfolding must not grant simple-equation
        // provenance or claim portable metadata for the matched definition.
        assert!(matches!(
            simp::export::registrations(base.environment(), after.environment(), 1 << 20),
            Err(simp::SimpSetError::UnsupportedDeclaration(owner)) if owner == name("pred'")
        ));
    }
}

// Admit a genuine checked theorem, bypassing only source reserved-name
// syntax. Reusing it as an equation must require the re-derived statement.
fn unrelated_theorem(base: &Engine, reserved: &str) -> Engine {
    use fln_env::constants::{ConstantVal, TheoremVal};

    base.admit_declaration(
        fln::Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: name(reserved),
                level_params: Vec::new(),
                type_: fln::Expr::const_(name("True"), Vec::new()),
            },
            value: fln::Expr::const_(name("True.intro"), Vec::new()),
            all: vec![name(reserved)],
        }),
        &KVMap::new(),
        limits().admission,
    )
    .unwrap()
    .into_complete()
    .unwrap()
    .engine
}

#[test]
fn pattern_simp_does_not_adopt_an_existing_theorem_with_an_unrelated_type() {
    use fln_elab::NatDefinitionElabError;
    use fln_elab::source::SourceInferenceError;
    use fln_elab::source::scope::simp;

    let base = check(&engine(), "def pred' : Nat → Nat\n  | 0 => 0\n  | n+1 => n");
    let after = unrelated_theorem(&base, "pred'.eq_1");
    let root = after.logical_root(&KVMap::new());
    assert!(matches!(
        simp::equations::prepare_pattern_owned(
            after.environment(),
            &name("pred'"),
            limits().admission.kernel
        ),
        Err(NatDefinitionElabError::Inference(SourceInferenceError::SimpSet(
            simp::SimpSetError::UnsupportedDeclaration(found)
        ))) if found == name("pred'.eq_1")
    ));
    assert_eq!(after.logical_root(&KVMap::new()), root);
}

#[test]
fn structural_unfolding_equations_are_checked_and_realized_on_demand() {
    // As in source_matchers, the seed needs the Prelude's Unit abbreviations
    // for branches compiled to thunks.
    let prelude = check(
        &engine(),
        "abbrev Unit : Type := PUnit\nabbrev Unit.unit : Unit := PUnit.unit",
    );
    let base = check(&prelude, MATCHING);
    let pointwise = check(&base, "theorem zero : fib 0 = 0 := fib.eq_def 0");
    assert!(!pointwise.environment().contains(&name("fib.eq_unfold")));
    for start in [&base, &pointwise] {
        let after = check(start, "theorem one : fib 1 = 1 := by rw [fib.eq_unfold]");
        for theorem in ["fib.eq_def", "fib.eq_unfold", "one"] {
            assert!(matches!(
                after.environment().find(&name(theorem)),
                Some(ConstantInfo::Thm(_))
            ));
        }
        assert!(!after.environment().contains(&name("fib.eq_1")));
    }
    let refused = reject(&base, "theorem wrong : fib 0 = 1 := fib.eq_def 0");
    assert!(refused.starts_with("elaboration"), "{refused}");
    let collision = unrelated_theorem(&base, "fib.eq_def");
    let refused = reject(
        &collision,
        "theorem bad : True := (fun _ => True.intro) fib.eq_unfold",
    );
    assert!(refused.contains("Unproved"), "{refused}");
    let multi = check(
        &base,
        "theorem twice (m : Nat) : pr 0 m = 0 := by rw [pr.eq_unfold]",
    );
    assert!(matches!(
        multi.environment().find(&name("pr.eq_unfold")),
        Some(ConstantInfo::Thm(_))
    ));
}

#[test]
fn an_equation_without_a_representable_matcher_is_refused_typed() {
    let base = check(&engine(), MATCHING);
    // The pin splits the inner match too and states `nested.eq_1 : nested 0 0 = 0`.
    let source = "theorem bad : True := (fun _ => True.intro) nested.eq_1";
    let refused = reject(&base, source);
    assert!(refused.starts_with("capability"), "{source}: {refused}");
    assert!(refused.contains("MatchInStatement"), "{source}: {refused}");
}

#[test]
fn unfolding_equations_state_the_whole_match_in_a_seed_without_unit() {
    // The pin: `fib.eq_def (x✝ : Nat) : fib x✝ = match x✝ with | 0 => 0 | 1 => 1 |
    // n.succ.succ => fib n + fib (n + 1)`, and `fib.eq_unfold` the same under `fun x`.
    let base = check(&engine(), MATCHING);
    let body = "| 0 => 0 | 1 => 1 | n+2 => fib n + fib (n+1)";
    for (generated, statement, proof) in [
        (
            "fib.eq_def",
            format!("(n : Nat) : fib n = match n with {body}"),
            "fib.eq_def n",
        ),
        (
            "fib.eq_unfold",
            format!(": fib = fun n => match n with {body}"),
            "fib.eq_unfold",
        ),
    ] {
        let source = format!("theorem t {statement} := {proof}");
        let after = check(&base, &source);
        for theorem in [generated, "t"] {
            assert!(
                matches!(
                    after.environment().find(&name(theorem)),
                    Some(ConstantInfo::Thm(_))
                ),
                "{theorem}"
            );
        }
        let wrong = source.replacen("1 => 1", "1 => 0", 1);
        let refused = reject(&base, &wrong);
        assert!(refused.starts_with("elaboration"), "{wrong}: {refused}");
    }
}

#[test]
fn simp_lemma_realizes_equations_but_dsimp_reducible_and_projections_do_not() {
    let base = check(
        &engine(),
        r#"
def wrapped (n : Nat) : Nat := n + 1
abbrev abbr (n : Nat) : Nat := n + 1
structure Box where
  val : Nat
def copy (n : Nat) : Nat := match n with
  | .zero => 0
  | .succ k => Nat.succ (copy k)
"#,
    );
    assert!(!base.environment().contains(&name("wrapped.eq_1")));
    assert!(!base.environment().contains(&name("copy.eq_1")));

    // `dsimp [wrapped]`, `simp [abbr]`, and `simp [Box.val]` must NOT realize equations
    // (`Simp.lean:281-282`, `Simp.ignoreEquations`).
    let ignored = check(
        &base,
        r#"
theorem dsimp_only (n : Nat) : wrapped n = n + 1 := by dsimp [wrapped]
theorem simp_abbrev (n : Nat) : abbr n = n + 1 := by simp [abbr]
theorem simp_proj (n : Nat) : (Box.mk n).val = n := by simp [Box.val]
"#,
    );
    assert!(!ignored.environment().contains(&name("wrapped.eq_1")));
    assert!(!ignored.environment().contains(&name("abbr.eq_1")));
    assert!(!ignored.environment().contains(&name("Box.val.eq_1")));

    // Positive `simp` / `simp only` realizes equations for both simple and recursive defs.
    let realized = check(
        &base,
        r#"
theorem simp_wrapped (n : Nat) : wrapped n = n + 1 := by simp only [wrapped]
theorem simp_copy (n : Nat) : copy n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [copy, ih]
"#,
    );
    assert!(matches!(
        realized.environment().find(&name("wrapped.eq_1")),
        Some(ConstantInfo::Thm(_))
    ));
    assert!(matches!(
        realized.environment().find(&name("copy.eq_1")),
        Some(ConstantInfo::Thm(_))
    ));
    assert!(matches!(
        realized.environment().find(&name("copy.eq_2")),
        Some(ConstantInfo::Thm(_))
    ));
}

#[test]
fn typed_lambda_matches_generate_checked_equations_for_the_complete_telescope() {
    let base = check(
        &engine(),
        r#"
def typedPred : Nat → Nat := fun (n : Nat) => match n with
  | 0 => 1
  | k+1 => k
def typedGrouped : Nat → Nat → Nat := fun (n m : Nat) => match n with
  | 0 => m
  | k+1 => k + m
def typedCurried : Nat → Nat → Nat := fun (n : Nat) => fun (m : Nat) =>
  match n with
  | 0 => m
  | k+1 => k + m
def typedShadow : (α : Type) → α → Nat → α :=
  fun (α : Type) (x : α) (α : Nat) => match α with
  | 0 => x
  | k+1 => x
section
variable (offset : Nat)
def typedSection : Nat → Nat := fun (n : Nat) => match n with
  | 0 => offset
  | k+1 => k + offset
end
"#,
    );
    for (generated, source) in [
        (
            "typedPred.eq_1",
            "theorem result : typedPred 0 = 1 := typedPred.eq_1",
        ),
        (
            "typedPred.eq_2",
            "theorem result (k : Nat) : typedPred (k + 1) = k := typedPred.eq_2 k",
        ),
        (
            "typedGrouped.eq_2",
            "theorem result (k m : Nat) : typedGrouped (k + 1) m = k + m := typedGrouped.eq_2 m k",
        ),
        (
            "typedCurried.eq_2",
            "theorem result (k m : Nat) : typedCurried (k + 1) m = k + m := typedCurried.eq_2 m k",
        ),
        (
            "typedShadow.eq_1",
            "theorem result (α : Type) (x : α) : typedShadow α x 0 = x := typedShadow.eq_1 α x",
        ),
        (
            "typedShadow.eq_2",
            "theorem result (α : Type) (x : α) (k : Nat) : typedShadow α x (k + 1) = x := typedShadow.eq_2 α x k",
        ),
        (
            "typedSection.eq_2",
            "theorem result (offset k : Nat) : typedSection offset (k + 1) = k + offset := typedSection.eq_2 offset k",
        ),
    ] {
        assert!(!base.environment().contains(&name(generated)));
        let after = check(&base, source);
        assert!(
            matches!(
                after.environment().find(&name(generated)),
                Some(ConstantInfo::Thm(_))
            ),
            "{generated}"
        );
    }
    for proof in ["by rw [typedPred]", "by simp only [typedPred]"] {
        let after = check(
            &base,
            &format!("theorem result (k : Nat) : typedPred (k + 1) = k := {proof}"),
        );
        assert!(matches!(
            after.environment().find(&name("typedPred.eq_2")),
            Some(ConstantInfo::Thm(_))
        ));
    }
    reject(
        &base,
        "theorem wrong (k : Nat) : typedPred (k + 1) = k + 1 := typedPred.eq_2 k",
    );
    let refused = reject(
        &base,
        "theorem absent : True := (fun _ => True.intro) typedPred.eq_3",
    );
    assert!(refused.contains("UnknownConstant"), "{refused}");
}

#[test]
fn typed_lambda_equation_capture_does_not_bypass_written_domain_checks() {
    let base = engine();
    let refused = reject(
        &base,
        "def wrong : Nat → Nat := fun (n : Bool) => match n with | false => 0 | true => 1",
    );
    assert!(refused.starts_with("elaboration"), "{refused}");
}

#[test]
fn implicit_lambda_equations_preserve_inference_and_binder_styles() {
    use fln_core::expr::{BinderInfo, ExprNode};

    let base = check(
        &engine(),
        r#"
def hiddenPair : {a b : Nat} → Nat → Nat :=
  fun {a b : Nat} (n : Nat) => match n with
  | 0 => a
  | k+1 => b + k
def implicitChoice : {α : Type} → α → Nat → α :=
  fun {α} (x : α) (n : Nat) => match n with
  | 0 => x
  | k+1 => x
def strictChoice : ⦃α : Type⦄ → α → Nat → α :=
  fun ⦃α⦄ (x : α) (n : Nat) => match n with
  | 0 => x
  | k+1 => x
class EquationValue (α : Type) where
  value : α
def classChoice : {α : Type} → [inst : EquationValue α] → Nat → α :=
  fun {α} [inst : EquationValue α] (n : Nat) => match n with
  | 0 => EquationValue.value
  | k+1 => EquationValue.value
def anonymousChoice : {α : Type} → [EquationValue α] → Nat → α :=
  fun {α} [EquationValue α] (n : Nat) => match n with
  | 0 => EquationValue.value
  | k+1 => EquationValue.value
"#,
    );
    for (generated, source, expected) in [
        (
            "hiddenPair.eq_2",
            "theorem result (a b k : Nat) : hiddenPair (a := a) (b := b) (k + 1) = b + k := hiddenPair.eq_2 (a := a) (b := b) k",
            vec![
                BinderInfo::Implicit,
                BinderInfo::Implicit,
                BinderInfo::Default,
            ],
        ),
        (
            "implicitChoice.eq_2",
            "theorem result {α : Type} (x : α) (k : Nat) : implicitChoice x (k + 1) = x := implicitChoice.eq_2 x k",
            vec![
                BinderInfo::Implicit,
                BinderInfo::Default,
                BinderInfo::Default,
            ],
        ),
        (
            "strictChoice.eq_2",
            "theorem result {α : Type} (x : α) (k : Nat) : strictChoice x (k + 1) = x := strictChoice.eq_2 x k",
            vec![
                BinderInfo::StrictImplicit,
                BinderInfo::Default,
                BinderInfo::Default,
            ],
        ),
        (
            "classChoice.eq_2",
            "theorem result {α : Type} [inst : EquationValue α] (k : Nat) : classChoice (α := α) (k + 1) = EquationValue.value := classChoice.eq_2 k",
            vec![
                BinderInfo::Implicit,
                BinderInfo::InstImplicit,
                BinderInfo::Default,
            ],
        ),
        (
            "anonymousChoice.eq_2",
            "theorem result {α : Type} [inst : EquationValue α] (k : Nat) : anonymousChoice (α := α) (k + 1) = EquationValue.value := anonymousChoice.eq_2 k",
            vec![
                BinderInfo::Implicit,
                BinderInfo::InstImplicit,
                BinderInfo::Default,
            ],
        ),
    ] {
        assert!(!base.environment().contains(&name(generated)));
        let after = check(&base, source);
        let Some(ConstantInfo::Thm(theorem)) = after.environment().find(&name(generated)) else {
            panic!("{generated} is not an admitted theorem");
        };
        let mut type_ = &theorem.base.type_;
        let mut actual = Vec::new();
        while let ExprNode::ForallE {
            binder_info, body, ..
        } = type_.node()
        {
            actual.push(*binder_info);
            type_ = body;
        }
        assert_eq!(actual, expected, "{generated}");
    }
    for function in ["classChoice", "anonymousChoice"] {
        for proof in [
            format!("by rw [{function}]"),
            format!("by simp only [{function}]"),
        ] {
            check(
                &base,
                &format!(
                    "theorem result {{α : Type}} [inst : EquationValue α] (k : Nat) : {function} (α := α) (k + 1) = EquationValue.value := {proof}"
                ),
            );
        }
    }
    for source in [
        "def wrong : {n : Nat} → Nat → Nat := fun {n : Bool} (m : Nat) => match m with | 0 => 0 | k+1 => k",
        "def wrong := fun [inst : Nat] (n : Nat) => match n with | 0 => 0 | k+1 => k",
        "def wrong := fun [Nat] (n : Nat) => match n with | 0 => 0 | k+1 => k",
    ] {
        let refused = reject(&base, source);
        assert!(refused.starts_with("elaboration"), "{refused}");
    }
}
