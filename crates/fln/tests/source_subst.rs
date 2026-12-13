//! `h ▸ e` through the real parser, elaborator, kernel and independent checker (the pin's
//! `elabSubst`, `Lean/Elab/BuiltinNotation.lean:457`).
//!
//! Verdicts and messages are checked against pinned `lean` (v4.32.0). The
//! quantified-equality, conversion and rollback cases were checked 2026-10-26.
//! A diagnostic assertion uses the pin's own first line.
#![forbid(unsafe_code)]
use fln::{Budget, Engine, EngineAdmissionLimits, KVMap, Outcome, SourceCheckLimits};

fn limits() -> EngineAdmissionLimits {
    EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
}
fn check(
    source: &str,
) -> Result<Outcome<fln::SourceFileCheck>, fln::source_check::SourceCheckError> {
    Engine::with_source_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        )
}

/// The pin accepts each of these: the motive abstracts the equality's right side in the
/// expected type, and the operand is checked at its left side.
#[test]
fn substitution_rewrites_the_expected_type_along_the_equality() {
    for source in [
        "theorem t (x y z : Nat) (h1 : x = y) (h2 : y = z) : x = z := h2 ▸ h1",
        "theorem t (p : Nat → Prop) (x y : Nat) (h : x = y) (hp : p x) : p y := h ▸ hp",
        "theorem t (x y : Nat) (h : x = y) : y + 0 = y + 0 := h ▸ rfl",
        "theorem t (p : Nat → Prop) (x y z : Nat) (h1 : x = y) (h2 : y = z) (hp : p x) : p z := h2 ▸ h1 ▸ hp",
    ] {
        assert!(
            matches!(check(source), Ok(Outcome::Complete(_))),
            "{source}: {:?}",
            check(source)
        );
    }
}

/// The pin refuses this with this first line: neither side of the equality occurs in the
/// expected type.
#[test]
fn an_unmentioned_equality_is_refused_with_the_pins_message() {
    let source = "theorem t (x y : Nat) (h : x = y) : 1 = 1 := h ▸ (rfl : 2 = 2)";
    let error = check(source).expect_err(source);
    assert_eq!(error.disposition().0, "elaboration", "{source}: {error}");
    assert!(
        error
            .to_string()
            .contains("invalid `▸` notation, expected result type of cast is"),
        "{error}"
    );
}

/// A refused `▸` is an ordinary elaboration error, so `first` and `try` recover from it. The
/// pin accepts the three recoveries and refuses the bare `exact` (checked 2026-10-28).
#[test]
fn a_refused_substitution_is_a_failure_that_first_and_try_recover_from() {
    for source in [
        "theorem t (x y : Nat) (h : x = y) : 1 = 1 := by\n  first | exact h ▸ (rfl : 2 = 2) | rfl",
        "theorem t (x y : Nat) (h : x = y) : 1 = 1 := by\n  first | exact x ▸ (rfl : 1 = 1) | rfl",
        "theorem t (x y : Nat) (h : x = y) : 1 = 1 := by\n  try exact h ▸ (rfl : 2 = 2)\n  rfl",
    ] {
        assert!(
            matches!(check(source), Ok(Outcome::Complete(_))),
            "{source}: {:?}",
            check(source)
        );
    }
    let source = "theorem t (x y : Nat) (h : x = y) : 1 = 1 := by\n  exact h ▸ (rfl : 2 = 2)";
    let error = check(source).expect_err(source);
    assert!(
        error.to_string().contains("invalid `▸` notation"),
        "{error}"
    );
}

/// The cast's result supplies the arguments of a quantified equality. The
/// abstraction must unify matching heads, and retain the first successful
/// assignment when another occurrence has different arguments.
#[test]
fn substitution_infers_equality_arguments_from_matching_occurrences() {
    for source in [
        "theorem t (f g : Nat → Nat) (h : ∀ n, f n = g n) (p : Nat → Prop) (a : Nat) (hp : p (f a)) : p (g a) := h .. ▸ hp",
        "theorem t (f g : Nat → Nat) (h : ∀ {n}, f n = g n) (p : Nat → Prop) (a : Nat) (hp : p (f a)) : p (g a) := h ▸ hp",
        "theorem t (f g : Nat → Nat) (h : ∀ {n}, f n = g n) (p : Nat → Prop) (a : Nat) (hp : p (f a)) : p (g a) := (h) ▸ hp",
        "theorem t (f g : Nat → Nat) (h : ∀ {n}, f n = g n) (p : Nat → Prop) (a : Nat) (hp : p (f a)) : p (g a) := @h a ▸ hp",
        "theorem t (f g : Nat → Nat) (h : ∀ n, f n = g n) (p : Nat → Nat → Prop) (a b : Nat) (hp : p (f a) (g b)) : p (g a) (g b) := h .. ▸ hp",
        "theorem t (f g : Nat → Nat) (h : ∀ n, f n = g n) (p : Nat → Nat → Prop) (a : Nat) (hp : p (f a) (f a)) : p (g a) (g a) := h .. ▸ hp",
        "theorem t (f g : Nat → Nat → Nat) (h : ∀ m n, f m n = g m n) (p : Nat → Prop) (a b : Nat) (hp : p (f b a)) : p (g b a) := h _ a ▸ hp",
        "theorem t (f : Nat → Nat) (h : {n : Nat} → f n = n) (p : Nat → Prop) (a : Nat) (hp : p a) : p (f a) := h ▸ hp",
        "theorem t (f g : Nat → Nat) (h : ∀ n, f n = g n) (p : Nat → Prop) (a : Nat) (hp : ∀ x : Nat, p (f a)) : ∀ x : Nat, p (g a) := h _ ▸ hp",
        "def t (f g : Nat → Nat) (h : ∀ n, f n = g n) (p : Nat → Prop) (a : Nat) (hp : p (f a)) := h _ ▸ hp\ntheorem use (f g : Nat → Nat) (h : ∀ n, f n = g n) (p : Nat → Prop) (a : Nat) (hp : p (f a)) : p (g a) := t f g h p a hp",
    ] {
        let result = check(source);
        assert!(
            matches!(result, Ok(Outcome::Complete(_))),
            "{source}: {result:?}"
        );
    }
}

#[test]
fn substitution_preserves_explicit_and_strict_implicit_equality_arguments() {
    for source in [
        "theorem t (f g : Nat → Nat) (h : ∀ {n}, f n = g n) (p : Nat → Prop) (a : Nat) (hp : p (f a)) : p (g a) := @h ▸ hp",
        "theorem t (f g : Nat → Nat) (h : ∀ ⦃n⦄, f n = g n) (p : Nat → Prop) (a : Nat) (hp : p (f a)) : p (g a) := h ▸ hp",
    ] {
        let error = check(source).expect_err(source);
        assert_eq!(error.disposition().0, "elaboration", "{source}: {error}");
        assert!(
            error.to_string().contains("invalid `▸` notation, argument"),
            "{source}: {error}"
        );
    }
}

#[test]
fn substitution_rolls_back_failed_matches_and_uses_default_transparency() {
    for source in [
        // Matching `g a b` first assigns n := a, then fails on b. That
        // assignment must roll back so the following g c c can choose c.
        "theorem t (f g : Nat → Nat → Nat) (h : ∀ n, f n n = g n n) (p : Nat → Nat → Prop) (a b c : Nat) (hp : p (g a b) (f c c)) : p (g a b) (g c c) := h _ ▸ hp",
        // A regular definition unfolds inside a matching application.
        "def identity (n : Nat) : Nat := n\ntheorem t (f g : Nat → Nat) (p : Nat → Prop) (a : Nat) (h : f (identity a) = g (identity a)) (hp : p (f a)) : p (g a) := h ▸ hp",
    ] {
        let result = check(source);
        assert!(
            matches!(result, Ok(Outcome::Complete(_))),
            "{source}: {result:?}"
        );
    }
}

#[test]
fn substitution_retains_one_specialization_and_respects_binder_scope() {
    for source in [
        // The first g a fixes n := a; a single equality proof cannot also
        // rewrite the distinct g b occurrence using n := b.
        "theorem t (f g : Nat → Nat) (h : ∀ n, f n = g n) (p : Nat → Nat → Prop) (a b : Nat) (hp : p (f a) (f b)) : p (g a) (g b) := h _ ▸ hp",
        // A closed equality argument cannot capture a surrounding binder.
        "theorem t (f g : Nat → Nat) (h : ∀ n, f n = g n) (p : Nat → Prop) (hp : ∀ x : Nat, p (f x)) : ∀ x : Nat, p (g x) := h _ ▸ hp",
    ] {
        let error = check(source).expect_err(source);
        assert_eq!(error.disposition().0, "elaboration", "{source}: {error}");
    }
}

#[test]
fn substitution_does_not_treat_convertible_heads_or_bare_holes_as_occurrences() {
    for source in [
        "def wrap (f : Nat → Nat) (n : Nat) : Nat := f n\ntheorem t (f g : Nat → Nat) (p : Nat → Prop) (a : Nat) (h : f a = g a) (hp : p (f a)) : p (wrap g a) := h ▸ hp",
        "theorem t (f : Nat → Nat) (h : {n : Nat} → f n = n) (p : Nat → Prop) (a : Nat) (hp : p (f a)) : p a := h ▸ hp",
    ] {
        let error = check(source).expect_err(source);
        assert_eq!(error.disposition().0, "elaboration", "{source}: {error}");
        assert!(
            error
                .to_string()
                .contains("invalid `▸` notation, expected result type of cast is"),
            "{source}: {error}"
        );
    }
    // The same wrapped result is convertible once an explicit ascription
    // supplies a matching head to the substitution itself.
    let source = "def wrap (f : Nat → Nat) (n : Nat) : Nat := f n\ntheorem t (f g : Nat → Nat) (p : Nat → Prop) (a : Nat) (h : f a = g a) (hp : p (f a)) : p (wrap g a) := ((h ▸ hp) : p (g a))";
    let result = check(source);
    assert!(matches!(result, Ok(Outcome::Complete(_))), "{result:?}");
}

/// `(e :)` (`elabTypeAscription`, `Lean/Elab/BuiltinNotation.lean:433-435`) drops the
/// outer expected type, synthesizes `e`'s own instance goals without postponing, and
/// checks the resulting term against the outer expected type.
#[test]
fn empty_type_ascription_drops_expected_type_and_synthesizes_locally() {
    for source in [
        // Exact `Init/Prelude.lean` `Nat.decLe` shape: `(h' ▸ h :)` drops the
        // polymorphic expected equality so `▸` rewrites `h` directly.
        "theorem falseOfTrueEqFalse : true = false → False := by intro h; contradiction\ntheorem t (a : Bool) (h1 : a = true) (h2 : a = false) : False := falseOfTrueEqFalse (h1 ▸ h2 :)",
        "def okNat : Nat := (1 :)",
        "def okNested : Nat := ((42 :) :)",
        "def okFun : Nat → Nat := (fun x => x :)",
        "def okCdot : Nat → Nat := (· + 1 :)",
        "def myId {α : Sort u} (a : α) : α := a\ndef okApplied : Nat := (myId :) 1\ndef okUnapplied : Nat → Nat := (myId :)",
        "theorem okRfl : 1 = 1 := (rfl :)",
        "theorem okExplicitRfl : 1 = 1 := (@Eq.refl Nat 1 :)",
        "def okCtor : Bool := (Bool.true :)",
        "structure Prod (α : Type u) (β : Type v) where\n  fst : α\n  snd : β\ndef okProd : (Nat :) × Nat := (1, 2)",
        "def okPolyAdd [Add α] (a b : α) : α := (a + b :)",
        // Pending outer `OfNat` goals remain untouched when `(1 :)` synthesizes locally.
        "structure Tiny where\n  v : Nat\ninstance : OfNat Tiny 2 := ⟨⟨2⟩⟩\ndef takeAfter (x : Nat) (y : Tiny) : Tiny := y\ndef takeBefore (y : Tiny) (x : Nat) : Tiny := y\ndef okAfter : Tiny := takeAfter (1 :) 2\ndef okBefore : Tiny := takeBefore 2 (1 :)",
    ] {
        let result = check(source);
        assert!(
            matches!(result, Ok(Outcome::Complete(_))),
            "{source}: {result:?}"
        );
    }
    // Default `Nat` synthesis followed by coercion to the outer expected type.
    let coe_source = "structure Wrap where\n  v : Nat\ninstance : Coe Nat Wrap := ⟨Wrap.mk⟩\ndef okCoe : Wrap := (1 :)";
    let coe_result = Engine::with_coercion_seed(limits())
        .unwrap()
        .into_complete()
        .unwrap()
        .check_source_files(
            &[coe_source.as_bytes()],
            &KVMap::new(),
            SourceCheckLimits::new(limits()),
        );
    assert!(
        matches!(coe_result, Ok(Outcome::Complete(_))),
        "{coe_source}: {coe_result:?}"
    );
}

#[test]
fn empty_type_ascription_refuses_expected_dependent_terms_and_stuck_instances() {
    for source in [
        // `1` defaults to `Nat` inside `(1 :)`, so a non-coercible target fails even
        // when `OfNat Tiny 1` exists.
        "structure Tiny where\n  v : Nat\ninstance : OfNat Tiny 1 := ⟨⟨1⟩⟩\ndef bad : Tiny := (1 :)",
        "def bad : Bool := (1 :)",
        "def bad : Bool := (.true :)",
        "structure Pair (α β : Type) where\n  a : α\n  b : β\ndef bad : Pair Nat Nat := (⟨1, 2⟩ :)",
        // `withSynthesize (postpone := .no)` rejects stuck typeclass goals instead of
        // waiting for the outer expected type to instantiate `?α`.
        "class MyCls (α : Type) where\n  val : α\ndef getVal {α : Type} [MyCls α] : α := MyCls.val\ninstance : MyCls Nat := ⟨1⟩\ndef bad : Nat := (getVal :)",
    ] {
        let error = check(source).expect_err(source);
        assert_eq!(error.disposition().0, "elaboration", "{source}: {error}");
    }
}

/// When abstracting an equality endpoint out of the expected type produces an
/// ill-typed `Eq.rec` motive (for example because the expected type mentions the
/// equality witness itself, as in `Init/Prelude.lean`'s `List.hasDecEq.go`),
/// `elabSubst` falls back to `subst` on a free-variable endpoint.
#[test]
fn substitution_falls_back_to_subst_on_ill_typed_dependent_motives() {
    for source in [
        // Forward dependent motive mentioning `h : a = b`.
        "def depFwd {α : Type} (a b : α) {P : (x : α) → a = x → Type} (h : a = b) (v : P a rfl) : P b h := h ▸ v",
        // Reverse dependent motive mentioning `h : a = b`.
        "def depRev {α : Type} (a b : α) {P : (x : α) → x = b → Type} (h : a = b) (v : P b rfl) : P a h := h ▸ v",
        // Prop-valued dependent motive.
        "theorem depProp {α : Type} (a b : α) {P : (x : α) → a = x → Prop} (h : a = b) (v : P a rfl) : P b h := h ▸ v",
        // Compound equality proof (`withLocalIdentFor` binds `aux_heq`).
        "theorem mySymm {α : Type} {a b : α} (h : a = b) : b = a := h ▸ rfl\ndef depCompound {α : Type} (a b : α) {P : (x : α) → a = x → Type} (h : b = a) (v : P a rfl) : P b (mySymm h) := (mySymm h) ▸ v",
        // Non-FVar operand (`withLocalIdentFor` binds `aux_op`).
        "def depOpApp {α : Type} (a b : α) {P : (x : α) → a = x → Type} (mk : (x : α) → (q : a = x) → P x q) (h : a = b) : P b h := h ▸ (mk a rfl)",
        // Dependent local alongside `h : a = b`.
        "def depExtraLocal {α : Type} (a b : α) {P : (x : α) → a = x → Type} {Q : α → Type} (h : a = b) (q : Q b) (use : Q a → P a rfl) : P b h := h ▸ (use (h ▸ q))",
        // Exact `Init/Prelude.lean` `List.hasDecEq.go` shape: `Bool.Reflects` on
        // an unreduced `@isTrue (a = b) h` inside the expected type of `h' ▸ h ▸ rfl`.
        r#"
def reflects (b : Bool) (p : Prop) : Prop :=
  match b with
  | true => p
  | false => Not p

structure Dec (p : Prop) where
  decide : Bool
  ok : reflects decide p

abbrev yes {p : Prop} (h : p) : Dec p := Dec.mk true h

theorem list_deceq_shape {α : Type} (a b : α) (as bs : List α)
    (h : reflects true (a = b)) (h' : reflects true (as = bs)) :
    reflects (Dec.decide (yes h)) (List.cons a as = List.cons b bs) :=
  h' ▸ h ▸ rfl
"#,
    ] {
        let result = check(source);
        assert!(
            matches!(result, Ok(Outcome::Complete(_))),
            "{source}: {result:?}"
        );
    }
}

#[test]
fn substitution_refuses_bad_motive_without_subst_candidate_and_backtracks_in_first() {
    for source in [
        // Neither endpoint is a free variable: `subst` cannot apply.
        "def badNonVar {α : Type} (f : Nat → α) {P : (x : α) → f 0 = x → Type} (h : f 0 = f 1) (v : P (f 0) rfl) : P (f 1) h := h ▸ v",
        // Cyclic variable equation `a = f a`: `isSubstCandidate` is false.
        "def badCyclic {α : Type} (a : α) (f : α → α) {P : (x : α) → a = x → Type} (h : a = f a) (v : P a rfl) : P (f a) h := h ▸ v",
        // No expected type (`(h ▸ v :)`): `elabSubst` does not run `subst` fallback.
        "def badNoExp {α : Type} (a b : α) {P : (x : α) → x = b → Type} (h : a = b) (v : P a h) : P b rfl := (h ▸ v :)",
    ] {
        let error = check(source).expect_err(source);
        assert_eq!(error.disposition().0, "elaboration", "{source}: {error}");
        assert!(
            error
                .to_string()
                .contains("invalid `▸` notation, failed to compute motive for the substitution"),
            "{source}: unexpected error {error}"
        );
    }
    let backtrack = "theorem recovers {α : Type} (f : Nat → α) {P : (x : α) → f 0 = x → Prop} (h : f 0 = f 1) (v : P (f 0) rfl) (ok : P (f 1) h) : P (f 1) h := by\n  first\n  | exact (h ▸ v)\n  | exact ok";
    let result = check(backtrack);
    assert!(matches!(result, Ok(Outcome::Complete(_))), "{result:?}");
}
