//! Independent simplification of evidence and goals, with real closure required.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Outcome, SourceCheckLimits};
fn engine() -> Engine {
    Engine::with_source_seed(EngineAdmissionLimits::new(Budget::for_stack_bytes(
        2 * 1024 * 1024,
    )))
    .unwrap()
    .into_complete()
    .unwrap()
}
fn check(base: &Engine, source: &str) {
    base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
            2 * 1024 * 1024,
        ))),
    )
    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
    .into_complete()
    .expect("must complete");
}
fn refuse(base: &Engine, source: &str) {
    let root = base.logical_root(&KVMap::new());
    let result = base.check_source_files(
        &[source.as_bytes()],
        &KVMap::new(),
        SourceCheckLimits::new(EngineAdmissionLimits::new(Budget::for_stack_bytes(
            2 * 1024 * 1024,
        ))),
    );
    assert!(!matches!(result, Ok(Outcome::Complete(_))), "{source}");
    assert_eq!(root, base.logical_root(&KVMap::new()));
}

#[test]
fn simpa_normalizes_goal_and_using_evidence_and_closes_by_assumption() {
    let base = engine();
    // Pin-audited 2026-10-06/07 (v4.32.0): bare `simpa` simplifies the goal
    // and closes with plain `assumption` against the UNSIMPLIFIED
    // hypotheses — including when simp makes no progress — so `fromShape`
    // needs evidence already in the simplified shape, while the old `loc`
    // encoding (evidence `P (f x)`) is the pin's "Tactic `assumption`
    // failed" (reference_differential.tsv, native_simpa Reference 16).
    check(
        &base,
        r#"
      theorem supplied (P : Nat -> Prop) (f g : Nat -> Nat) (x : Nat)
          (hf : f x = x) (hg : g x = x) (p : P (f x)) : P (g x) := by
        simpa only [hf, hg] using p
      theorem fromShape (P : Nat -> Prop) (g : Nat -> Nat) (x : Nat)
          (hg : g x = x) (p : P x) : P (g x) := by
        simpa only [hg]
      theorem noProgress (P : Prop) (h1 : P) : P := by
        simpa only []
      theorem wildcard (P : Nat -> Prop) (f g : Nat -> Nat) (x : Nat)
          (hf : f x = x) (hg : g x = x) (p : P (f x)) : P (g x) := by
        simpa only [*] using p
      theorem reflexive (x : Nat) : x = x := by simpa only []
      theorem application (x : Nat) : x = x := by simpa only [] using (Eq.refl x)
      theorem universeProof.{u} {A : Sort u} (x : A) : x = x := by
        simpa only [] using (Eq.refl x)
      theorem inferredUniverse {A : Sort _} (x : A) : x = x := by
        simpa only [] using (Eq.refl x)
      theorem lets (P : Nat -> Prop) (n : Nat) (p : P n) : P n := by
        let x := n
        have hx : P x := p
        simpa only [x] using hx
    "#,
    );
    refuse(
        &base,
        r#"
      theorem loc (P : Nat -> Prop) (f g : Nat -> Nat) (x : Nat)
          (hf : f x = x) (hg : g x = x) (p : P (f x)) : P (g x) := by
        simpa only [hf, hg]
    "#,
    );
}

#[test]
fn simpa_handles_registered_equivalences_unfolding_and_type_valued_goals() {
    let base = engine();
    check(
        &base,
        r#"
      def wrap (P : Prop) : Prop := P
      @[simp] theorem unwrap (P : Prop) : wrap P ↔ P := by
        constructor
        · intro h; exact h
        · intro h; exact h
      theorem withDefaults (P : Prop) (h : wrap (wrap P)) : P := by simpa using h
      theorem selected (P : Prop) (h : wrap P) : P := by simpa only [wrap] using h
      def transport (F : Nat -> Type) (f g : Nat -> Nat) (x : Nat)
          (hf : f x = x) (hg : g x = x) (p : F (f x)) : F (g x) := by
        simpa only [hf, hg] using p
    "#,
    );
}

#[test]
fn simpa_requires_completion_and_keeps_using_evidence_out_of_the_rule_set() {
    let base = engine();
    for source in [
        "theorem missing (P Q : Prop) (p : P) : Q := by simpa using p",
        "theorem falseProof : (0 : Nat) = 1 := by simpa using (Eq.refl 0)",
        "theorem progress (P : Nat -> Prop) (x y : Nat) (h : x = y) : P x := by simpa only [h]; fail",
        "theorem unknown (P : Prop) (p : P) : P := by simpa only [missing] using p",
        "theorem self (P Q : Prop) (h : P ↔ Q) (p : P) : Q := by simpa only [] using p",
        "theorem badAnnotation (P Q : Prop) (p : P) (q : Q) : P := by simpa using (q : P)",
        "def discard (P Q : Prop) (p : P) (q : Q) : P := p\ntheorem erased (P Q : Prop) (p : P) : P := by simpa using (discard P Q p (p : Q))",
    ] {
        refuse(&base, source);
    }
}

#[test]
fn simpa_failed_alternatives_preserve_siblings_and_original_context() {
    let base = engine();
    check(
        &base,
        r#"
      theorem alternatives (P Q : Prop) (p : P) (q : Q) : P := by
        first | simpa only [] using q | simpa only [] using p
      theorem noProgressIsFailure (P : Nat -> Prop) (x y : Nat) (h : x = y) (p : P x) : P x := by
        first | simpa only [h] using h | exact p
      def discard (P Q : Prop) (p : P) (q : Q) : P := p
      theorem discardedArgumentIsStillChecked (P Q : Prop) (p : P) : P := by
        first | simpa using (discard P Q p (p : Q)) | exact p
      theorem wrongAnnotationIsRecoverable (P Q : Prop) (p : P) (q : Q) : P := by
        first | simpa using (q : P) | exact p
      theorem siblings (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by
        constructor
        · simpa only [] using p
        · simpa only [] using q
    "#,
    );
}

#[test]
fn simpa_composes_with_true_false_and_keeps_supplied_proofs_out_of_the_simp_set() {
    let base = engine();
    check(
        &base,
        r#"
      theorem trueGoal : True := by simpa only []
      theorem trueUsing (P : Prop) (p : P) : True := by simpa only [p] using p
      theorem trueUsingAny (P : Prop) (p : P) : True := by simpa only [] using p
      theorem viaWildcard (P : Prop) (p : P) : P := by simpa only [*] using p
      def typeTransport (F : Prop -> Type) (P : Prop) (p : P) (value : F True) : F P := by
        simpa only [p] using value
      theorem mismatchFallback (P : Prop) (p : P) : P := by
        first | simpa only [] using True.intro | exact p
    "#,
    );
    // The generated private evidence local is not itself a simp hypothesis.
    refuse(
        &base,
        "theorem notARewrite (P : Prop) (p : P) : P = True := by simpa only [] using p",
    );
    refuse(
        &base,
        "theorem falseGoal (P : Prop) (np : ¬ P) : P := by simpa only [np]",
    );
}

#[test]
fn simpa_using_instantiates_implicit_binders_and_resolves_deferred_evidence_mvars() {
    let base = engine();
    check(
        &base,
        r#"
      theorem implicitBare {P : Nat → Prop} {n : Nat} : (∀ k, P k) → P n :=
        fun h => h n
      theorem implicitOnly {α : Type} {x : α} (P : α → Prop) (h : ∀ y, P y) : P x :=
        h x
      theorem bareUsingWithImplicit (f : Nat → Nat) (hf : ∀ n, f n = n)
          (P : Nat → Prop) (h : ∀ k, P k) (n : Nat) : P (f n) := by
        simpa [hf] using implicitOnly P h
      axiom Reflects (b : Bool) (p : Prop) : Prop
      axiom toBool {p : Prop} (d : Nat) : Bool
      axiom reflects_toBool {p : Prop} {d : Nat} : Reflects (toBool (p := p) d) p
      theorem bareIdentWithLeadingImplicits (g : Nat → Bool) (hg : ∀ d, g d = toBool (p := True) d)
          (d : Nat) : Reflects (g d) True := by
        simpa [hg] using reflects_toBool
      class Tag (n : Nat) where
        proof : True
      instance : Tag 0 where
        proof := True.intro
      theorem withInst {n : Nat} [t : Tag n] (P : Nat → Prop) (h : ∀ k, P k) : P n :=
        h n
      theorem usingWithInstImplicit (f : Nat → Nat) (hf : ∀ n, f n = n)
          (P : Nat → Prop) (h : ∀ k, P k) : P (f 0) := by
        simpa [hf] using withInst P h
    "#,
    );
    // An unused implicit hole that neither unification nor instance synthesis
    // resolves must still be refused cleanly.
    refuse(
        &base,
        r#"
      theorem unusedImplicit {α : Type} {unused : α} (P : Prop) (h : P) : P := h
      theorem badUnresolved (P : Prop) (h : P) : P := by
        simpa only [] using unusedImplicit (α := Nat) P h
    "#,
    );
    // Recoverable inside `first | ... | ...` when an alternative fails with
    // unresolved implicit holes.
    check(
        &base,
        r#"
      theorem unusedImplicit {α : Type} {unused : α} (P : Prop) (h : P) : P := h
      theorem fallbackAfterUnresolved (P : Prop) (h : P) : P := by
        first
        | simpa only [] using unusedImplicit (α := Nat) P h
        | exact h
    "#,
    );
}

#[test]
fn simpa_using_bang_unfolds_semireducible_and_executes_postponed_tactics() {
    let base = engine();
    check(
        &base,
        r#"
      def wrapProp (P : Prop) : Prop := P
      theorem usingBangUnfoldsSemireducible (P : Prop) (h : wrapProp P) : P := by
        simpa only [] using! h
      theorem usingBangPostponesNestedPropTactic (P Q : Prop) (f : P → Q) (hp : P) : wrapProp Q := by
        simpa only [] using! f (by exact hp)
      theorem usingPostponesNestedDataTactic (n : Nat) : n = n := by
        simpa only [] using (Eq.refl (by exact n : Nat))
    "#,
    );
    // Without `!`, `simpa using` compares at reducible transparency and must not
    // unfold semireducible definitions (`Lean/Elab/Tactic/Simpa.lean:121`).
    refuse(
        &base,
        r#"
      def wrapProp (P : Prop) : Prop := P
      theorem usingWithoutBangRejectsSemireducible (P : Prop) (h : wrapProp P) : P := by
        simpa only [] using h
    "#,
    );
    // A broken nested `by ...` tactic inside `simpa using!` must always be executed
    // and rejected, never bypassed by proof irrelevance.
    refuse(
        &base,
        r#"
      def wrapProp (P : Prop) : Prop := P
      theorem usingBangRejectsBrokenNestedTactic (P Q : Prop) (f : P → Q) : wrapProp Q := by
        simpa only [] using! f (by exact Nat.zero)
    "#,
    );
}
