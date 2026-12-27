//! `split` through the installed drop-in `lean`, over `prelude` and the smallest `Init` modules
//! that have it. The pin's `split` (vendored `Lean/Elab/Tactic/Split.lean`) splits the first `if`
//! of the goal, or of one hypothesis, by cases on its decision (`SplitIf.splitIfAt?`, vendored
//! `Lean/Meta/Tactic/SplitIf.lean:261-271`), tagging the cases `isTrue` and `isFalse` and naming
//! the hypothesis `h✝`, then reduces in each case every conditional a hypothesis decides
//! (`simpIfTarget`/`simpIfLocalDecl` under `backward.split`, lines 284-313). Exhaustive source
//! constructor matches use checked recursor splitters in their written alternative order, and
//! declared `f.match_<n>` matcher applications (single- and multi-discriminant, nested,
//! overlapping, computed, repeated, and polymorphic) split with checked `casesOn` + `Eq.rec`
//! splitters. Unrecorded inline catch-all/literal-test matches retain a typed refusal.
//!
//! Every program was run through the pinned `lean` with the same header first, and its output is
//! compared with the pinned binary's again when that is present.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Conditionals in the goal and in hypotheses: source `if`s on a proposition and on a `Bool`,
/// with and without evidence, nested, applied, under a binder, and the pin's `ite` written out;
/// `split at`, `split at *`, `split <;>`, `next` naming, and proofs closed after the split.
const PROGRAM: &str = r#"prelude
import Init.SimpLemmas
example (x : Nat) : (if x = 0 then 1 else 2) > 0 := by
  split
  trace_state
  all_goals sorry
example (x : Nat) (f : (x : Nat) → x ≠ 0 → Nat) : (if h : x ≠ 0 then f x h else 2) > 0 := by
  split
  trace_state
  all_goals sorry
example (x y : Nat) : (if x = 0 then (if y = 0 then 1 else 2) else 3) > 0 := by
  split
  split
  trace_state
  all_goals sorry
example (x y : Nat) (hy : y = 0) : (if x = 0 then (if y = 0 then 1 else 2) else 3) > 0 := by
  split
  trace_state
  all_goals sorry
example (x y : Nat) (h : (if x = y then 1 else 2) = 3) : False := by
  split at h
  trace_state
  all_goals sorry
example (p : Prop) [Decidable p] (h : ite p 1 2 = 3) (h2 : h = h) : True := by
  split at h
  trace_state
  all_goals sorry
example (b : Bool) (f g : Nat → Nat) : (if b then f else g) 3 = 37 := by
  split
  trace_state
  all_goals sorry
example (x : Nat) : ∀ y : Nat, (if x = 0 then y else 2) ≥ 0 := by
  split
  trace_state
  all_goals sorry
example (x y : Nat) : ite (x = 0) (ite (y = 0) 1 2) 3 > 0 := by
  split
  trace_state
  all_goals sorry
example (x : Nat) (h1 : True) (h : (if x = 0 then 1 else 2) = 5) : False := by
  split at *
  trace_state
  all_goals sorry
example (x : Nat) : (if x = 0 then 1 else 2) > 0 := by
  split
  next h =>
    trace_state
    decide
  next h => decide
example (b : Bool) : (if b then 1 else if b then 1 else 0) = (if b then 1 else 0) := by
  split <;> rfl
example (b : Bool) : (if _h : (if b then true else true) then 1 else 2) = 1 := by
  split
  next h' => rfl
  next h' => rfl
example (x : Nat) (f : (x : Nat) → x = 0 → Nat) (hf : ∀ x h, f x h = 0) :
    (if h : x = 0 then f x h else 0) = 0 := by
  split
  next h => exact hf x h
  next => rfl
example (x y : Nat) (h : (if x = y then 1 else 2) = 1) : x = y := by
  split at h
  next hxy => exact hxy
  next => exact Nat.noConfusion (Nat.succ.inj h)
example (p : Prop) [Decidable p] (a b : Nat) (h : (if p then a else b) = 3) (hb : b = 3) :
    (if p then a else b) = 3 := by
  split at h
  next hp =>
    split
    next => exact h
    next => contradiction
  next hp =>
    split
    next => contradiction
    next => exact hb
example {A B : Type} {p : Prop} [Decidable p] (h : if p then A else B) : Sum A B := by
  split at h
  next => exact .inl h
  next => exact .inr h
example (x : Nat) (h : ∀ y : Nat, (if x = 0 then y else 0) = y) : x = 0 := by
  split at h
  next hx => exact hx
  next => exact absurd (h 1) (fun h1 => Nat.noConfusion h1)
"#;

/// The pin's output for [`PROGRAM`]. A hypothesis decides every conditional it can, not only the
/// split one (`hy`); a dependent hypothesis stays, shadowed, beside its reduced copy.
const EXPECTED: &str = r#"case isTrue
x : Nat
h✝ : x = 0
⊢ 1 > 0

case isFalse
x : Nat
h✝ : ¬x = 0
⊢ 2 > 0
Split.lean:3:0: warning: declaration uses `sorry`
case isTrue
x : Nat
f : (x : Nat) → x ≠ 0 → Nat
h✝ : x ≠ 0
⊢ f x h✝ > 0

case isFalse
x : Nat
f : (x : Nat) → x ≠ 0 → Nat
h✝ : ¬x ≠ 0
⊢ 2 > 0
Split.lean:7:0: warning: declaration uses `sorry`
case isTrue.isTrue
x y : Nat
h✝¹ : x = 0
h✝ : y = 0
⊢ 1 > 0

case isTrue.isFalse
x y : Nat
h✝¹ : x = 0
h✝ : ¬y = 0
⊢ 2 > 0

case isFalse
x y : Nat
h✝ : ¬x = 0
⊢ 3 > 0
Split.lean:11:0: warning: declaration uses `sorry`
case isTrue
x y : Nat
hy : y = 0
h✝ : x = 0
⊢ 1 > 0

case isFalse
x y : Nat
hy : y = 0
h✝ : ¬x = 0
⊢ 3 > 0
Split.lean:16:0: warning: declaration uses `sorry`
case isTrue
x y : Nat
h✝ : x = y
h : 1 = 3
⊢ False

case isFalse
x y : Nat
h✝ : ¬x = y
h : 2 = 3
⊢ False
Split.lean:20:0: warning: declaration uses `sorry`
case isTrue
p : Prop
inst✝ : Decidable p
h✝¹ : ite p 1 2 = 3
h2 : h✝¹ = h✝¹
h✝ : p
h : 1 = 3
⊢ True

case isFalse
p : Prop
inst✝ : Decidable p
h✝¹ : ite p 1 2 = 3
h2 : h✝¹ = h✝¹
h✝ : ¬p
h : 2 = 3
⊢ True
Split.lean:24:0: warning: declaration uses `sorry`
case isTrue
b : Bool
f g : Nat → Nat
h✝ : b = true
⊢ f 3 = 37

case isFalse
b : Bool
f g : Nat → Nat
h✝ : ¬b = true
⊢ g 3 = 37
Split.lean:28:0: warning: declaration uses `sorry`
case isTrue
x : Nat
h✝ : x = 0
⊢ ∀ (y : Nat), y ≥ 0

case isFalse
x : Nat
h✝ : ¬x = 0
⊢ ∀ (y : Nat), 2 ≥ 0
Split.lean:32:0: warning: declaration uses `sorry`
case isTrue
x y : Nat
h✝ : x = 0
⊢ ite (y = 0) 1 2 > 0

case isFalse
x y : Nat
h✝ : ¬x = 0
⊢ 3 > 0
Split.lean:36:0: warning: declaration uses `sorry`
case isTrue
x : Nat
h1 : True
h✝ : x = 0
h : 1 = 5
⊢ False

case isFalse
x : Nat
h1 : True
h✝ : ¬x = 0
h : 2 = 5
⊢ False
Split.lean:40:0: warning: declaration uses `sorry`
x : Nat
h : x = 0
⊢ 1 > 0
"#;

/// An `ite` from an imported statement (`Nat.div_eq`), in the goal and in a hypothesis.
const IMPORTED: &str = r#"prelude
import Init.Data.Nat.Div.Basic
example (n : Nat) : (n + 2) / 2 < n + 3 := by
  rw [Nat.div_eq_ite]
  split
  trace_state
  all_goals sorry
example (n : Nat) (h : n / 2 = 5) : 2 ≤ n := by
  rw [Nat.div_eq_ite] at h
  split at h
  next hn => exact hn.2
  next => exact Nat.noConfusion h
"#;

/// The pin's output for [`IMPORTED`].
const IMPORTED_EXPECTED: &str = r#"case isTrue
n : Nat
h✝ : 0 < 2 ∧ 2 ≤ n + 2
⊢ (n + 2 - 2) / 2 + 1 < n + 3

case isFalse
n : Nat
h✝ : ¬(0 < 2 ∧ 2 ≤ n + 2)
⊢ 0 < n + 3
Imported.lean:3:0: warning: declaration uses `sorry`
"#;

/// Programs the pin refuses: the name, the program, the pin's message (before the goal it
/// appends), and this engine's refusal, which names the hypothesis where the pin prints its type.
const REFUSED: &[(&str, &str, &str, &str)] = &[
    (
        "Nothing.lean",
        "prelude\nimport Init.SimpLemmas\nexample (x : Nat) : x = x := by\n  split\n",
        "Tactic `split` failed: Could not split an `if` or `match` expression in the goal\n\nHint: Use `set_option trace.split.failure true` to display additional diagnostic information\n",
        "Tactic `split` failed: Could not split an `if` or `match` expression in the goal\n\nHint: Use `set_option trace.split.failure true` to display additional diagnostic information\n",
    ),
    (
        "Conj.lean",
        "prelude\nimport Init.SimpLemmas\nexample (p q : Prop) (h : p ∧ q) : p := by\n  split at h\n",
        "Tactic `split` failed: Could not split an `if` or `match` expression in the type `p ∧ q` of `h`\n\nHint: If you meant to destruct this conjunction, use the `cases` tactic instead\n\nHint: Use `set_option trace.split.failure true` to display additional diagnostic information\n",
        "Tactic `split` failed: Could not split an `if` or `match` expression in the type of `h`\n\nHint: If you meant to destruct this conjunction, use the `cases` tactic instead\n\nHint: Use `set_option trace.split.failure true` to display additional diagnostic information\n",
    ),
    (
        "Wild.lean",
        "prelude\nimport Init.SimpLemmas\nexample (x : Nat) (h1 : True) : x = x := by\n  split at *\n",
        "Tactic `split` failed: Could not split the goal or any of the following hypotheses: `h1`\n\nNote: `split at *` does not attempt to split at non-propositional hypotheses or those on which other hypotheses depend. It may still be possible to manually split a hypothesis using `split at`\n\nHint: Use `set_option trace.split.failure true` to display additional diagnostic information\n",
        "Tactic `split` failed: Could not split the goal or any of the following hypotheses: `h1`\n\nNote: `split at *` does not attempt to split at non-propositional hypotheses or those on which other hypotheses depend. It may still be possible to manually split a hypothesis using `split at`\n\nHint: Use `set_option trace.split.failure true` to display additional diagnostic information\n",
    ),
    (
        "Term.lean",
        "prelude\nimport Init.SimpLemmas\nexample (p : Prop) [Decidable p] (h : if p then True else True) : True := by\n  split h\n",
        "Tactic `split` failed: Specifying a term to split is not supported yet\n\nHint: To apply `split` at the hypothesis `h`, use `split at h`:\n  split a\u{332}t\u{332} \u{332}h\n",
        "Tactic `split` failed: Specifying a term to split is not supported yet\n\nHint: To apply `split` at the hypothesis `h`, use `split at h`:\n  split a\u{332}t\u{332} \u{332}h\n",
    ),
    (
        "Many.lean",
        "prelude\nimport Init.SimpLemmas\nexample (p q : Prop) (h : p) (h2 : q) : p := by\n  split at h h2\n",
        "Tactic `split` failed: Specifying multiple targets (hypotheses`h` and `h2`) is not supported\n\nHint: Specify a single target to split, or use `split at *` to split the first target that can be automatically split\n",
        "Tactic `split` failed: Specifying multiple targets (hypotheses`h` and `h2`) is not supported\n\nHint: Specify a single target to split, or use `split at *` to split the first target that can be automatically split\n",
    ),
];

/// A `String`-literal catch-all `match` whose matcher is not yet compiled to `dite` here.
/// Constructor splitting must refuse it with a typed capability error rather than dropping
/// overlap/exclusion premises.
const MATCH: &str = "prelude\nimport Init.SimpLemmas\nexample (s : String) : (match s with | \"a\" => 1 | _ => 2) > 0 := by\n  split\n  all_goals sorry\n";

const CONSTRUCTOR_MATCHES: &str = r#"prelude
import Init.SimpLemmas
set_option linter.unusedVariables false
example (x : Nat) : (match x with | Nat.zero => 1 | Nat.succ y => y + 2) > 0 := by
  split
  trace_state
  all_goals sorry
example (b : Bool) : (match b with | true => 7 | false => 3) > 0 := by
  split
  trace_state
  all_goals sorry
example (x : Option Nat) : (match x with | .some y => y + 1 | .none => 3) > 0 := by
  split
  trace_state
  all_goals sorry
example (x : Nat) (h : (match x with | Nat.zero => 1 | Nat.succ y => y + 2) = 0) : False := by
  split at h
  trace_state
  all_goals sorry
"#;

const CONSTRUCTOR_MATCHES_EXPECTED: &str = r#"case h_1
x✝ : Nat
⊢ 1 > 0

case h_2
x✝ y✝ : Nat
⊢ y✝ + 2 > 0
ConstructorMatches.lean:4:0: warning: declaration uses `sorry`
case h_1
b✝ : Bool
⊢ 7 > 0

case h_2
b✝ : Bool
⊢ 3 > 0
ConstructorMatches.lean:8:0: warning: declaration uses `sorry`
case h_1
x✝ : Option Nat
y✝ : Nat
⊢ y✝ + 1 > 0

case h_2
x✝ : Option Nat
⊢ 3 > 0
ConstructorMatches.lean:12:0: warning: declaration uses `sorry`
case h_1
x✝ : Nat
h : 1 = 0
⊢ False

case h_2
x✝ y✝ : Nat
h : y✝ + 2 = 0
⊢ False
ConstructorMatches.lean:16:0: warning: declaration uses `sorry`
"#;

const CONSTRUCTOR_PROOFS: &str = r#"prelude
import Init.SimpLemmas
set_option linter.unusedVariables false
theorem split_nat_reconstruction (x : Nat) : (match x with | Nat.zero => 0 | Nat.succ n => n.succ) = x := by
  split <;> rfl
theorem split_function_valued_match (b : Bool) (f g : Nat → Nat) (x : Nat) :
    (match b with | true => f | false => g) x =
      (match b with | true => f x | false => g x) := by
  split <;> rfl
theorem split_option_some_first (x : Option Nat) (h : match x with | .some n => n = 0 | .none => False) :
    x = Option.some 0 := by
  split at h
  next n => cases h; rfl
  next => exact False.elim h
theorem split_option_none_first (x : Option Nat) (h : match x with | .none => False | .some n => n = 0) :
    x = Option.some 0 := by
  split at *
  next => exact False.elim h
  next n => cases h; rfl
theorem split_polymorphic_option {α : Type} (x : Option α) (p : α → Prop) (hp : ∀ a, p a) :
    match x with | .none => True | .some a => p a := by
  split
  next => exact True.intro
  next a => exact hp a
inductive Side where
  | right | left | center
theorem split_enumeration_source_order (s : Side) : match s with | .left => True | .center => True | .right => True := by
  split <;> exact True.intro
"#;

/// Indexed constructor alternatives refine the indices in both the target and its dependent
/// context. The recursive vector also checks that hidden induction hypotheses and the retained
/// original discriminant stay well scoped; the two-index family checks the recursor position.
const INDEXED_MATCH_PROOFS: &str = r#"prelude
import Init.SimpLemmas
set_option linter.unusedVariables false
inductive SplitFlag : Bool → Type where
  | off : SplitFlag false
  | on : SplitFlag true
theorem split_indexed_flag (b : Bool) (s : SplitFlag b) :
    (match s with | .off => false | .on => true) = b := by
  split <;> rfl
theorem split_indexed_dependent_hypothesis (b : Bool) (s : SplitFlag b)
    (P : Bool → Prop) (h : P b) :
    match s with | .on => P true | .off => P false := by
  split <;> assumption
theorem split_indexed_selected_hypothesis (b : Bool) (s : SplitFlag b)
    (P : Bool → Prop) (q : P b)
    (h : match s with | .on => P true | .off => P false) : P b := by
  split at h <;> exact h
inductive SplitVec (α : Type) : Nat → Type where
  | nil : SplitVec α 0
  | cons (n : Nat) (head : α) (tail : SplitVec α n) : SplitVec α (Nat.succ n)
theorem split_indexed_length {α : Type} (n : Nat) (xs : SplitVec α n) :
    (match xs with | .nil => 0 | .cons k a tail => Nat.succ k) = n := by
  split <;> rfl
theorem split_indexed_reconstruction {α : Type} (n : Nat) (xs : SplitVec α n) :
    ((match xs with | .nil => SplitVec.nil | .cons k a tail => SplitVec.cons k a tail) : SplitVec α n) = xs := by
  split <;> rfl
theorem split_indexed_hypothesis_source_order (n : Nat) (xs : SplitVec Nat n)
    (h : match xs with | .cons k a tail => a = 0 | .nil => False) :
    match xs with | .nil => False | .cons k a tail => a = 0 := by
  split at h
  next k a tail => exact h
  next => exact False.elim h
theorem split_indexed_forward_hypothesis {α : Type} (n : Nat) (xs : SplitVec α n)
    (h : match xs with | .nil => False | .cons k a tail => True) (q : h = h) : True := by
  split at h <;> exact True.intro
theorem split_match_dependent_target (b : Bool)
    (h : match b with | true => True | false => True) : h = h := by
  split at h <;> rfl
theorem split_match_transitive_dependencies (b : Bool)
    (h : match b with | true => True | false => True) (q : h = h) (r : q = q) : q = q := by
  split at h <;> exact r
theorem split_match_dependent_let (b : Bool)
    (h : match b with | true => True | false => True) : True := by
  let q := h
  have r : q = q := rfl
  have checked : q = q := by
    split at h <;> exact r
  exact True.intro
theorem split_indexed_under_binder {α : Type} (n : Nat) (xs : SplitVec α n) :
    ∀ y : Nat, (match xs with | .nil => y | .cons k a tail => y) = y := by
  split <;> intro y <;> rfl
inductive SplitTwo : Bool → Nat → Type where
  | zero : SplitTwo false 0
  | step (n : Nat) : SplitTwo true (Nat.succ n)
theorem split_two_indices (b : Bool) (n : Nat) (s : SplitTwo b n) :
    (match s with | .step k => Nat.succ k | .zero => 0) = n := by
  split <;> rfl
"#;

const INDEXED_MATCH_FAMILY: &str =
    "inductive SplitFlag : Bool → Type where\n  | off : SplitFlag false\n  | on : SplitFlag true\n";

/// Each failing proof must reach both constructor obligations. A false branch, an omitted
/// branch, or a false claim about the resulting index must never be discharged by metadata.
/// Other index-dependent hypotheses become inaccessible; the selected hypothesis's forward
/// dependency telescope keeps its names.
const INDEXED_MATCH_REFUSALS: &[(&str, &str)] = &[
    (
        "IndexedFalseBranch.lean",
        "example (b : Bool) (s : SplitFlag b) : (match s with | .off => True | .on => False) := by\n  split <;> exact True.intro\n",
    ),
    (
        "IndexedMissingBranch.lean",
        "example (b : Bool) (s : SplitFlag b) : (match s with | .off => True | .on => True) := by\n  split\n  exact True.intro\n",
    ),
    (
        "IndexedWrongIndex.lean",
        "example (b : Bool) (s : SplitFlag b) : (match s with | .off => false | .on => true) = false := by\n  split <;> rfl\n",
    ),
    (
        "IndexedHiddenHypothesis.lean",
        "example (b : Bool) (s : SplitFlag b) (P : Bool → Prop) (h : P b) : (match s with | .on => P true | .off => P false) := by\n  split <;> exact h\n",
    ),
    (
        "IndexedHiddenSibling.lean",
        "example (b : Bool) (s : SplitFlag b) (P : Bool → Prop) (q : P b) (h : match s with | .on => P true | .off => P false) : P b := by\n  split at h <;> exact q\n",
    ),
    (
        "DependentFalseBranch.lean",
        "example (b : Bool) (h : match b with | true => True | false => True) (q : h = h) : False := by\n  split at h <;> exact True.intro\n",
    ),
    (
        "DependentMissingBranch.lean",
        "example (b : Bool) (h : match b with | true => True | false => True) (q : h = h) : True := by\n  split at h\n  exact True.intro\n",
    ),
];

/// Computed discriminants are generalized only at their matcher applications. The ordinary
/// occurrences in branch bodies, the rest of the target and existing hypotheses stay fixed;
/// the generated equality is the evidence relating each constructor to the original term.
const COMPUTED_MATCH_PROOFS: &str = r#"prelude
import Init.SimpLemmas
set_option linter.unusedVariables false
theorem split_computed_reconstruction (f : Nat → Nat) (x : Nat) :
    (match f x with | Nat.zero => 0 | Nat.succ n => n.succ) = f x := by
  split
  next h => symm; exact h
  next n h => symm; exact h
theorem split_computed_branch_occurrences (f : Nat → Nat) (x : Nat) :
    (match f x with | Nat.zero => f x | Nat.succ n => f x) = f x := by
  split
  all_goals change f x = f x
  all_goals rfl
theorem split_computed_existing_hypothesis (f : Nat → Nat) (x : Nat)
    (p : Nat → Prop) (hp : p (f x)) :
    match f x with | Nat.zero => p (f x) | Nat.succ n => p (f x) := by
  split <;> exact hp
theorem split_computed_under_binder (f : Nat → Nat) (x : Nat) :
    ∀ y : Nat, (match f x with | Nat.zero => 0 | Nat.succ n => n.succ) = f x := by
  split
  next h => intro y; symm; exact h
  next n h => intro y; symm; exact h
theorem split_computed_hypothesis (f : Nat → Option Nat) (x : Nat)
    (h : match f x with | .some n => n = 0 | .none => False) : f x = Option.some 0 := by
  split at h
  next n heq => cases h; exact heq
  next heq => exact False.elim h
theorem split_computed_wildcard (f : Nat → Option Nat) (x : Nat)
    (h : match f x with | .none => False | .some n => n = 0) : f x = Option.some 0 := by
  split at *
  next heq => exact False.elim h
  next n heq => cases h; exact heq
theorem split_computed_let_argument (f : Nat → Nat) (x : Nat) : True := by
  let y := x
  have h : (match f y with | Nat.zero => 0 | Nat.succ n => n.succ) = f y := by
    split
    next h => symm; exact h
    next n h => symm; exact h
  exact True.intro
"#;

/// The last field distinguishes false/incomplete proofs that must reach branch obligations
/// from a direct let-bound discriminant, which the pin's splitter itself refuses.
const COMPUTED_MATCH_REFUSALS: &[(&str, &str, bool)] = &[
    (
        "ComputedFalseBranch.lean",
        "example (f : Nat → Bool) (x : Nat) : (match f x with | true => True | false => False) := by\n  split <;> exact True.intro\n",
        true,
    ),
    (
        "ComputedMissingBranch.lean",
        "example (f : Nat → Bool) (x : Nat) : (match f x with | true => True | false => True) := by\n  split\n  exact True.intro\n",
        true,
    ),
    (
        "ComputedWrongEquality.lean",
        "example (f : Nat → Nat) (x : Nat) : (match f x with | Nat.zero => 1 | Nat.succ n => n.succ) = f x := by\n  split\n  next h => symm; exact h\n  next n h => symm; exact h\n",
        true,
    ),
    (
        "DirectLetDiscriminant.lean",
        "example (f : Nat → Nat) (x : Nat) : True := by\n  let y := f x\n  have h : (match y with | Nat.zero => 0 | Nat.succ n => n.succ) = y := by\n    split <;> rfl\n  exact True.intro\n",
        false,
    ),
];

/// Source conditionals must have the same heads as the imported conditional lemmas.
/// A recursor with equivalent evaluation cannot replace `ite`/`dite` here: `simp only`
/// and `rw` select the imported lemmas by their actual applications.
const SOURCE_CONDITIONALS: &str = r#"prelude
import Init.SimpLemmas
import Init.ByCases
set_option linter.unusedVariables false
set_option linter.deprecated false
example : (if True then 1 else 2) = 1 := by simp only [ite_true]
example : (if True then 1 else 2) = 1 := by simp only [if_true]
example : (if False then 1 else 2) = 2 := by simp only [ite_false]
example (c : Prop) [Decidable c] (a : Nat) : (if c then a else a) = a := by
  simp only [ite_self]
example (c : Prop) [Decidable c] (a b : Nat) (h : c) : (if c then a else b) = a := by
  rw [if_pos h]
example (c : Prop) [Decidable c] (a b : Nat) (h : ¬ c) : (if c then a else b) = b := by
  rw [if_neg h]
example (c : Prop) [Decidable c] (yes : c → Nat) (no : ¬ c → Nat) (h : c) :
    (if h : c then yes h else no h) = yes h := by
  rw [dif_pos h]
example (c : Prop) [Decidable c] (yes : c → Nat) (no : ¬ c → Nat) (h : ¬ c) :
    (if h : c then yes h else no h) = no h := by
  rw [dif_neg h]
example (b : Bool) (a c : Nat) : (if b then a else c) = ite (b = true) a c := rfl
example (b : Bool) (h : b = true) (f : b = true → Nat) :
    (if h : b then f h else 0) = f h := by
  rw [dif_pos h]
example (c : Prop) [Decidable c] (a : Nat) :
    (if _ : c then a else a) = a := by
  split <;> rfl
example (c : Prop) [Decidable c] (a b : Nat) :
    (if c then a else b) = (if c then a else b) := by
  split <;> rfl
def inferred (b : Bool) := if b then 17 else 19
example : inferred true = 17 := rfl
example : inferred false = 19 := rfl
def shadow (h : Nat) (b : Bool) :=
  let result := if h : b then (fun h : Nat => h + 1) 40 else 7
  h + result
example : shadow 1 true = 42 := rfl
example : shadow 1 false = 8 := rfl
example (p q : Prop) [Decidable p] [Decidable q]
    (yes : p → q → Nat) (no : Nat) (hp : p) (hq : q) :
    (if h : p then (if h : q then yes hp h else no) else no) = yes hp hq := by
  rw [dif_pos hp, dif_pos hq]
"#;

/// Printing uses exactly the notation imported by this header. `Init.SimpLemmas`
/// has no `ite` unexpander: the pin prints `ite`, while `dite` has binder syntax.
const SOURCE_CONDITIONAL_PRINTING: &str = r#"prelude
import Init.SimpLemmas
set_option linter.unusedVariables false
def choose (c : Prop) [Decidable c] (a b : Nat) : Nat := if c then a else b
#print choose
#check if 1 = 1 then 3 else 4
#check fun (b : Bool) => if b then 1 else 2
def chooseEvidence (c : Prop) [Decidable c] (yes : c → Nat) (no : ¬ c → Nat) : Nat :=
  if h : c then yes h else no h
#print chooseEvidence
#check fun (c : Prop) [Decidable c] => if c then Nat.succ else Nat.pred
#check if _ : True then 1 else 0
def globalName : Nat := 9
def shadowGlobal (p : Prop) [Decidable p] : Nat :=
  dite p (fun globalName => 0) (fun other => globalName)
#print shadowGlobal
"#;

const SOURCE_CONDITIONAL_PRINTED: &str = "def choose : (c : Prop) → [Decidable c] → Nat → Nat → Nat :=\n\
fun c [Decidable c] a b => ite c a b\n\
ite (1 = 1) 3 4 : Nat\n\
fun b => ite (b = true) 1 2 : Bool → Nat\n\
def chooseEvidence : (c : Prop) → [Decidable c] → (c → Nat) → (¬c → Nat) → Nat :=\n\
fun c [Decidable c] yes no => if h : c then yes h else no h\n\
fun c [Decidable c] => ite c Nat.succ Nat.pred : (c : Prop) → [Decidable c] → Nat → Nat\n\
if x : True then 1 else 0 : Nat\n\
def shadowGlobal : (p : Prop) → [Decidable p] → Nat :=\n\
fun p [Decidable p] => if globalName : p then 0 else _root_.globalName\n";

const SOURCE_CONDITIONAL_NOTATION: &str = "def choose : (c : Prop) → [Decidable c] → Nat → Nat → Nat :=\n\
fun c [Decidable c] a b => if c then a else b\n\
if 1 = 1 then 3 else 4 : Nat\n\
fun b => if b = true then 1 else 2 : Bool → Nat\n\
def chooseEvidence : (c : Prop) → [Decidable c] → (c → Nat) → (¬c → Nat) → Nat :=\n\
fun c [Decidable c] yes no => if h : c then yes h else no h\n\
fun c [Decidable c] => if c then Nat.succ else Nat.pred : (c : Prop) → [Decidable c] → Nat → Nat\n\
if x : True then 1 else 0 : Nat\n\
def shadowGlobal : (p : Prop) → [Decidable p] → Nat :=\n\
fun p [Decidable p] => if globalName : p then 0 else _root_.globalName\n";

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home)
                    .join(".elan/toolchains")
                    .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                    .join("lib/lean")
            })
        })
        .filter(|lib| lib.join("Init/Data/Nat/Div/Basic.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference library is required"
    );
    if lib.is_none() {
        eprintln!("SKIP: pinned Reference lib/lean absent");
    }
    lib
}

fn workspace() -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let seq = NEXT.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!(
        "fln-split-tactic-{}-{seq}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

/// The pinned `lean`'s stdout and exit code on `name` in `root`, when the binary is present.
/// Both binaries run from `root` on a relative name, so a message names the file as given.
fn pinned(lib: &Path, root: &Path, name: &str) -> Option<(i32, String)> {
    let lean = lib.parent()?.parent()?.join("bin/lean");
    if !lean.is_file() {
        return None;
    }
    let output = Command::new(lean)
        .arg(name)
        .current_dir(root)
        .env("LEAN_PATH", lib)
        .output()
        .expect("run the pinned lean");
    Some((
        output.status.code().expect("normal pinned exit"),
        String::from_utf8(output.stdout).unwrap(),
    ))
}

/// The installed `lean` on `name` in `root`: its exit code, stdout and stderr. Every program of
/// a test shares one import record, so only the first admits its imports cold.
fn ours(lib: &Path, root: &Path, name: &str) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(name)
        .current_dir(root)
        .env("LEAN_PATH", lib)
        .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
        .output()
        .expect("run lean");
    (
        output.status.code().expect("normal exit"),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// `program` as `name` in `root`, its output compared with `expected`, the pin's.
fn accepted(lib: &Path, root: &Path, name: &str, program: &str, expected: &str) {
    std::fs::write(root.join(name), program).unwrap();
    if let Some((code, stdout)) = pinned(lib, root, name) {
        assert_eq!((code, stdout.as_str()), (0, expected), "the pin moved");
    }
    let (code, stdout, stderr) = ours(lib, root, name);
    assert_eq!(code, 0, "{stderr}");
    assert_eq!(stdout, expected, "{stderr}");
}

#[test]
fn split_cases_on_conditionals_as_the_pin_does() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(&lib, &root, "Split.lean", PROGRAM, EXPECTED);
}

#[test]
fn split_cases_on_an_imported_ite_as_the_pin_does() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(&lib, &root, "Imported.lean", IMPORTED, IMPORTED_EXPECTED);
}

#[test]
fn split_constructor_matches_preserves_source_order_and_goal_contexts() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(
        &lib,
        &root,
        "ConstructorMatches.lean",
        CONSTRUCTOR_MATCHES,
        CONSTRUCTOR_MATCHES_EXPECTED,
    );
    accepted(
        &lib,
        &root,
        "ConstructorProofs.lean",
        CONSTRUCTOR_PROOFS,
        "",
    );
}

/// The same complete proofs also run over the native admitted seed, independently of the
/// installed library and its import cache. Both failing programs must reach real split goals.
#[test]
fn split_constructor_matches_checks_native_seed_proofs_and_every_branch() {
    let limits = fln::SourceCheckLimits::new(fln::EngineAdmissionLimits::new(
        fln::Budget::for_stack_bytes(8 * 1024 * 1024),
    ));
    let options = fln::KVMap::new();
    let base = fln::Engine::with_source_seed(limits.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let root = base.logical_root(&options);
    let program = CONSTRUCTOR_PROOFS
        .strip_prefix("prelude\nimport Init.SimpLemmas\nset_option linter.unusedVariables false\n")
        .expect("the shared proof fixture has only its import header removed");
    let checked = base
        .check_source_files(&[program.as_bytes()], &options, limits)
        .unwrap_or_else(|error| panic!("{program}\n{error:?}"))
        .into_complete()
        .unwrap();
    assert_eq!(checked.theorems, 6, "every theorem checks an actual proof");
    assert_eq!(base.logical_root(&options), root);

    for program in [
        "example (b : Bool) : (match b with | true => True | false => False) := by\n  split <;> exact True.intro\n",
        "example (b : Bool) : (match b with | true => True | false => True) := by\n  split\n  exact True.intro\n",
    ] {
        let error = base
            .check_source_files(&[program.as_bytes()], &options, limits)
            .expect_err("a false or unfinished split branch must reject the theorem");
        assert!(
            !format!("{error:?}").contains("SplitMatchUnsupported"),
            "the negative control must split the match: {error:?}"
        );
        assert_eq!(base.logical_root(&options), root);
    }
}

#[test]
fn split_indexed_matches_checks_native_proofs_and_every_branch() {
    let limits = fln::SourceCheckLimits::new(fln::EngineAdmissionLimits::new(
        fln::Budget::for_stack_bytes(8 * 1024 * 1024),
    ));
    let options = fln::KVMap::new();
    let base = fln::Engine::with_source_seed(limits.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let root = base.logical_root(&options);
    let program = INDEXED_MATCH_PROOFS
        .strip_prefix("prelude\nimport Init.SimpLemmas\nset_option linter.unusedVariables false\n")
        .expect("only the shared fixture's import header is removed");
    let checked = base
        .check_source_files(&[program.as_bytes()], &options, limits)
        .unwrap_or_else(|error| panic!("{program}\n{error:?}"))
        .into_complete()
        .unwrap();
    assert_eq!(
        checked.theorems, 12,
        "every indexed branch supplies a proof"
    );
    assert_eq!(base.logical_root(&options), root);
    for (name, body) in INDEXED_MATCH_REFUSALS {
        let program = format!("{INDEXED_MATCH_FAMILY}{body}");
        let error = base
            .check_source_files(&[program.as_bytes()], &options, limits)
            .expect_err("false or unfinished indexed branches must reject the theorem");
        let diagnostic = format!("{error:?}");
        assert!(
            !diagnostic.contains("SplitMatchUnsupported"),
            "{name} must reach its constructor proof obligations: {error:?}"
        );
        if name.starts_with("IndexedHidden") {
            assert!(
                diagnostic.contains("UnknownConstant"),
                "{name} must reject the hidden source name: {error:?}"
            );
        }
        assert_eq!(base.logical_root(&options), root);
    }
    // Metadata must not bypass the remaining capability boundaries: specialized indices,
    // computed indexed majors, or a computed discriminant with a dependent selected hypothesis.
    for body in [
        "example (b : Bool) (s : SplitFlag b) :\n  (match s with | .off => false | .on => true) = b := by\n  cases b\n  all_goals split\n  all_goals rfl\n",
        "example (b : Bool) (f : Nat → SplitFlag b) (x : Nat) :\n  (match f x with | .off => false | .on => true) = b := by\n  split <;> rfl\n",
        "example (f : Nat → Bool) (x : Nat) (h : match f x with | true => True | false => True) (q : h = h) : True := by\n  split at h <;> exact True.intro\n",
    ] {
        let program = format!("{INDEXED_MATCH_FAMILY}{body}");
        let error = base
            .check_source_files(&[program.as_bytes()], &options, limits)
            .expect_err(
                "constrained or computed dependent matchers still need equality refinement",
            );
        assert!(
            format!("{error:?}").contains("SplitMatchUnsupported"),
            "constrained or computed dependent matches must retain a typed refusal: {error:?}"
        );
        assert_eq!(base.logical_root(&options), root);
    }
}

#[test]
fn split_indexed_matches_matches_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(&lib, &root, "IndexedMatches.lean", INDEXED_MATCH_PROOFS, "");
    for (name, body) in INDEXED_MATCH_REFUSALS {
        let program = format!("prelude\nimport Init.SimpLemmas\n{INDEXED_MATCH_FAMILY}{body}");
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            !format!("{stdout}{stderr}")
                .contains("split on a `match` expression is not implemented"),
            "{name} must reach its constructor proof obligations: {stdout}{stderr}"
        );
    }
}

#[test]
fn split_computed_discriminants_checks_native_proofs_and_every_branch() {
    let limits = fln::SourceCheckLimits::new(fln::EngineAdmissionLimits::new(
        fln::Budget::for_stack_bytes(8 * 1024 * 1024),
    ));
    let options = fln::KVMap::new();
    let base = fln::Engine::with_source_seed(limits.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let root = base.logical_root(&options);
    let program = COMPUTED_MATCH_PROOFS
        .strip_prefix("prelude\nimport Init.SimpLemmas\nset_option linter.unusedVariables false\n")
        .expect("only the shared fixture's import header is removed");
    let checked = base
        .check_source_files(&[program.as_bytes()], &options, limits)
        .unwrap_or_else(|error| panic!("{program}\n{error:?}"))
        .into_complete()
        .unwrap();
    assert_eq!(checked.theorems, 7, "every branch supplies a checked proof");
    assert_eq!(base.logical_root(&options), root);
    for (name, program, must_split) in COMPUTED_MATCH_REFUSALS {
        let error = base
            .check_source_files(&[program.as_bytes()], &options, limits)
            .expect_err("false or unfinished computed branches must reject the theorem");
        if *must_split {
            assert!(
                !format!("{error:?}").contains("SplitMatchUnsupported"),
                "{name} must reach the generated proof obligations: {error:?}"
            );
        }
        assert_eq!(base.logical_root(&options), root);
    }
}

#[test]
fn split_computed_discriminants_matches_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(
        &lib,
        &root,
        "ComputedMatches.lean",
        COMPUTED_MATCH_PROOFS,
        "",
    );
    for (name, body, must_split) in COMPUTED_MATCH_REFUSALS {
        let program = format!("prelude\nimport Init.SimpLemmas\n{body}");
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        if *must_split {
            assert!(
                !format!("{stdout}{stderr}")
                    .contains("split on a `match` expression is not implemented"),
                "{stdout}{stderr}"
            );
        }
    }
}

#[test]
fn split_constructor_matches_keeps_every_branch_as_a_checked_obligation() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    for (name, body) in [
        (
            "FalseBranch.lean",
            "example (b : Bool) : (match b with | true => True | false => False) := by\n  split <;> exact True.intro\n",
        ),
        (
            "MissingBranch.lean",
            "example (b : Bool) : (match b with | true => True | false => True) := by\n  split\n  exact True.intro\n",
        ),
    ] {
        let program = format!("prelude\nimport Init.SimpLemmas\n{body}");
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            !format!("{stdout}{stderr}")
                .contains("split on a `match` expression is not implemented"),
            "{stdout}{stderr}"
        );
    }
}

#[test]
fn source_conditionals_use_imported_ite_and_dite_lemmas() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(&lib, &root, "SourceIf.lean", SOURCE_CONDITIONALS, "");
}

#[test]
fn source_conditionals_print_with_the_imported_notation() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(
        &lib,
        &root,
        "PrintIf.lean",
        SOURCE_CONDITIONAL_PRINTING,
        SOURCE_CONDITIONAL_PRINTED,
    );
    let with_notation = SOURCE_CONDITIONAL_PRINTING.replacen(
        "import Init.SimpLemmas",
        "import Init.SimpLemmas\nimport Init.NotationExtra",
        1,
    );
    accepted(
        &lib,
        &root,
        "PrintIfNotation.lean",
        &with_notation,
        SOURCE_CONDITIONAL_NOTATION,
    );
}

#[test]
fn source_conditionals_do_not_refine_the_discriminant_or_leak_evidence() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    for (name, body) in [
        (
            "NoRefinement.lean",
            "example (b : Bool) : b = true ∨ b = false :=\n  if b then Or.inl rfl else Or.inr rfl\n",
        ),
        (
            "NoEvidenceLeak.lean",
            "def bad (b : Bool) : Nat :=\n  let n := if h : b then 1 else 2\n  h + n\n",
        ),
        (
            "BothBranchesChecked.lean",
            "def bad : Nat := if True then 1 else \"not a Nat\"\n",
        ),
    ] {
        let program = format!("prelude\nimport Init.SimpLemmas\n{body}");
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(stdout.starts_with(&format!("{name}:")), "{name}: {stdout}");
        let tag = if name == "NoEvidenceLeak.lean" {
            "error(lean.unknownIdentifier)"
        } else {
            "error"
        };
        assert!(stdout.contains(&format!(": {tag}: ")), "{name}: {stdout}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

#[test]
fn split_is_refused_where_the_pin_refuses_it() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    for (name, program, pin_message, message) in REFUSED {
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
            // The message, then the goal the pin appends after a blank line, if any.
            let at = stdout
                .find(&format!("error: {pin_message}"))
                .map(|at| at + "error: ".len() + pin_message.len());
            assert!(
                at.is_some_and(|at| stdout[at..].is_empty() || stdout[at..].starts_with('\n')),
                "{name}: the pin moved: {stdout}"
            );
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            stdout.ends_with(&format!(": error: {message}")),
            "{name}: {stdout}{stderr}"
        );
        assert!(stdout.starts_with(&format!("{name}:")), "{stdout}");
        assert!(stderr.is_empty(), "{name}: {stderr}");
    }
}

/// A catch-all needs the matcher's overlap/exclusion evidence. Constructor splitting must not
/// silently replace that goal by a narrower successor-constructor goal.
#[test]
fn split_on_a_match_is_refused_typed() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    std::fs::write(root.join("Match.lean"), MATCH).unwrap();
    if let Some((code, stdout)) = pinned(&lib, &root, "Match.lean") {
        assert_eq!(
            (code, stdout.as_str()),
            (0, "Match.lean:3:0: warning: declaration uses `sorry`\n"),
            "the pin moved"
        );
    }
    let (code, stdout, stderr) = ours(&lib, &root, "Match.lean");
    assert_eq!(code, 5, "{stdout}{stderr}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(
        stderr.contains("lean: capability:")
            && stderr.contains("split on a `match` expression is not implemented"),
        "{stderr}"
    );
}

/// Declared `f.match_<n>` matchers split in the goal and `at h`: local, computed, nested,
/// multi-discriminant overlapping, universe-polymorphic, repeated-discriminant, and
/// computed-discriminant definitions (including the `tests/elab/splitIssue.lean` shape).
const DECLARED_MATCHER_TRACES: &str = r#"prelude
import Init.SimpLemmas
set_option linter.unusedVariables false

def pred' : Nat → Nat
  | 0 => 0
  | n + 1 => n

def oget : Option Nat → Nat
  | some n => n
  | none => 0

def tri : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => n

def opt2 : Option (Option Nat) → Nat
  | some (some n) => n
  | some none => 1
  | none => 0

def bool2 : Bool → Bool → Bool
  | true, true => true
  | _, _ => false

def lst2 : List Nat → Nat
  | a :: b :: _ => a + b
  | _ => 0

def hd {α : Type u} (d : α) : List α → α
  | List.nil => d
  | a :: _ => a

def g (x : Nat) := 2 * x + 1

def compPred (x : Nat) : Nat :=
  match g x with
  | 0 => 1
  | y + 1 => g x

inductive Foo where
  | ctor1 (s : Nat)
  | ctor2 (s : String)

def fooProp (x y : Foo) : Prop :=
  match (x, y) with
  | (.ctor1 s₁, .ctor1 s₂) => ¬s₁ = s₂
  | _ => False

example (n : Nat) : pred' n = n := by
  unfold pred'
  split
  trace_state
  all_goals sorry

example (a b : Nat) : pred' (a + b) = a + b := by
  unfold pred'
  split
  trace_state
  all_goals sorry

example (o : Option Nat) (h : oget o = 5) : True := by
  unfold oget at h
  split at h
  trace_state
  all_goals sorry

example (n : Nat) : tri n = n := by
  unfold tri
  split
  trace_state
  all_goals sorry

example (o : Option (Option Nat)) : opt2 o = 0 := by
  unfold opt2
  split
  trace_state
  all_goals sorry

example (a b : Bool) : bool2 a b = false := by
  unfold bool2
  split
  trace_state
  all_goals sorry

example (a b : Bool) (h : bool2 a b = true) : a = true := by
  unfold bool2 at h
  split at h
  trace_state
  all_goals sorry

example (xs : List Nat) : lst2 xs = 0 := by
  unfold lst2
  split
  trace_state
  all_goals sorry

example {α : Type u} (d : α) (xs : List α) : hd d xs = d := by
  unfold hd
  split
  trace_state
  all_goals sorry

example (x : Nat) : compPred x = 2 * x + 1 := by
  unfold compPred
  split
  next h =>
    simp [g] at h
  next y h =>
    trace_state
    show g x = 2 * x + 1
    simp [g]

example (x y : Foo) (h : fooProp x y) : True := by
  unfold fooProp at h
  split at h
  trace_state
  all_goals sorry

example (a : Bool) : bool2 a a = false := by
  unfold bool2
  split
  trace_state
  all_goals sorry

example (x y : Nat) : bool2 (Nat.beq x 0) (Nat.beq y 0) = false := by
  unfold bool2
  split
  trace_state
  all_goals sorry
"#;

const DECLARED_MATCHER_TRACES_EXPECTED: &str = r#"case h_1
x✝ : Nat
⊢ 0 = 0

case h_2
x✝ n✝ : Nat
⊢ n✝ = n✝.succ
DeclaredMatchers.lean:51:0: warning: declaration uses `sorry`
case h_1
a b x✝ : Nat
heq✝ : a + b = 0
⊢ 0 = a + b

case h_2
a b x✝ n✝ : Nat
heq✝ : a + b = n✝.succ
⊢ n✝ = a + b
DeclaredMatchers.lean:57:0: warning: declaration uses `sorry`
case h_1
x✝ : Option Nat
n✝ : Nat
h : n✝ = 5
⊢ True

case h_2
x✝ : Option Nat
h : 0 = 5
⊢ True
DeclaredMatchers.lean:63:0: warning: declaration uses `sorry`
case h_1
x✝ : Nat
⊢ 0 = 0

case h_2
x✝ : Nat
⊢ 1 = 1

case h_3
x✝ n✝ : Nat
⊢ n✝ = n✝.succ.succ
DeclaredMatchers.lean:69:0: warning: declaration uses `sorry`
case h_1
x✝ : Option (Option Nat)
n✝ : Nat
⊢ n✝ = 0

case h_2
x✝ : Option (Option Nat)
⊢ 1 = 0

case h_3
x✝ : Option (Option Nat)
⊢ 0 = 0
DeclaredMatchers.lean:75:0: warning: declaration uses `sorry`
case h_1
x✝¹ x✝ : Bool
⊢ true = false

case h_2
a b x✝² x✝¹ : Bool
x✝ : a = true → b = true → False
⊢ false = false
DeclaredMatchers.lean:81:0: warning: declaration uses `sorry`
case h_1
x✝¹ x✝ : Bool
h : true = true
⊢ true = true

case h_2
a b x✝² x✝¹ : Bool
x✝ : a = true → b = true → False
h : false = true
⊢ a = true
DeclaredMatchers.lean:87:0: warning: declaration uses `sorry`
case h_1
x✝ : List Nat
a✝ b✝ : Nat
tail✝ : List Nat
⊢ a✝ + b✝ = 0

case h_2
xs x✝¹ : List Nat
x✝ : ∀ (a b : Nat) (tail : List Nat), xs = a :: b :: tail → False
⊢ 0 = 0
DeclaredMatchers.lean:93:0: warning: declaration uses `sorry`
case h_1
α : Type u
d : α
x✝ : List α
⊢ d = d

case h_2
α : Type u
d : α
x✝ : List α
a✝ : α
tail✝ : List α
⊢ a✝ = d
DeclaredMatchers.lean:99:0: warning: declaration uses `sorry`
x x✝ y : Nat
h : g x = y.succ
⊢ g x = 2 * x + 1
case h_1
x y : Foo
x✝ : Foo × Foo
s₁✝ s₂✝ : Nat
heq✝ : { fst := x, snd := y } = { fst := Foo.ctor1 s₁✝, snd := Foo.ctor1 s₂✝ }
h : ¬s₁✝ = s₂✝
⊢ True

case h_2
x y : Foo
x✝¹ : Foo × Foo
x✝ : ∀ (s₁ s₂ : Nat), { fst := x, snd := y } = { fst := Foo.ctor1 s₁, snd := Foo.ctor1 s₂ } → False
h : False
⊢ True
DeclaredMatchers.lean:115:0: warning: declaration uses `sorry`
case h_1
x✝¹ x✝ : Bool
⊢ true = false

case h_2
a x✝² x✝¹ : Bool
x✝ : a = true → a = true → False
⊢ false = false
DeclaredMatchers.lean:121:0: warning: declaration uses `sorry`
case h_1
x y : Nat
x✝¹ x✝ : Bool
heq✝¹ : x.beq 0 = true
heq✝ : y.beq 0 = true
⊢ true = false

case h_2
x y : Nat
x✝² x✝¹ : Bool
x✝ : x.beq 0 = true → y.beq 0 = true → False
⊢ false = false
DeclaredMatchers.lean:127:0: warning: declaration uses `sorry`
"#;

/// Complete, sorry-free kernel-checked proofs exercising every declared-matcher `split` path:
/// `rw [eq_def]`, computed discriminants, `split at h`, `split at *`, nested constructors,
/// overlapping wildcards consuming `x✝`, `Nat` literal + constructor overlap injection,
/// universe-polymorphic closures, over-applied matchers, shared matchers with two distinct
/// applications, repeated discriminants, dependent hypotheses, two computed discriminants,
/// matchers under `ForallE`, `Type`-valued goals, and computed tuple discriminants.
const DECLARED_MATCHER_PROOFS: &str = r#"prelude
import Init.SimpLemmas
set_option linter.unusedVariables false

def pred' : Nat → Nat
  | 0 => 0
  | n + 1 => n

def oget : Option Nat → Nat
  | some n => n
  | none => 0

def tri : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => n

def bool2 : Bool → Bool → Bool
  | true, true => true
  | _, _ => false

def bool2fn (f g : Nat → Nat) : Bool → Bool → (Nat → Nat)
  | true, true => f
  | _, _ => g

def lst2 : List Nat → Nat
  | a :: b :: _ => a + b
  | _ => 0

def lit2 : Nat → Nat → Nat
  | Nat.zero, 1 => 10
  | Nat.zero, _ + 2 => 20
  | _, _ => 30

def hd {α : Type u} (d : α) : List α → α
  | List.nil => d
  | a :: _ => a

inductive Foo where
  | ctor1 (s : Nat)
  | ctor2 (s : String)

def fooProp (x y : Foo) : Prop :=
  match (x, y) with
  | (.ctor1 s₁, .ctor1 s₂) => ¬s₁ = s₂
  | _ => False

theorem t_pred_eq_def (n : Nat) : pred' n = 0 ∨ pred' n + 1 = n := by
  rw [pred'.eq_def]
  split
  next => exact Or.inl rfl
  next k => exact Or.inr rfl

theorem t_pred_computed (a b : Nat) (h : pred' (a + b) = 0) : a + b = 0 ∨ a + b = 1 := by
  unfold pred' at h
  split at h
  next heq => exact Or.inl heq
  next n heq =>
    cases h
    exact Or.inr heq

theorem t_oget_at_h (o : Option Nat) (h : oget o = 5) : o = Option.some 5 := by
  unfold oget at h
  split at h
  next n => cases h; rfl
  next => exact Nat.noConfusion h

theorem t_oget_at_star (o : Option Nat) (h1 : True) (h : oget o = 5) : o = Option.some 5 := by
  unfold oget at h
  split at *
  next n => cases h; rfl
  next => exact Nat.noConfusion h

theorem t_tri_complete (n : Nat) : tri n = 0 ∨ tri n = 1 ∨ tri n + 2 = n := by
  unfold tri
  split
  next => exact Or.inl rfl
  next => exact Or.inr (Or.inl rfl)
  next k => exact Or.inr (Or.inr rfl)

theorem t_bool2_at_h (a b : Bool) (h : bool2 a b = true) : a = true ∧ b = true := by
  unfold bool2 at h
  split at h
  next => exact And.intro rfl rfl
  next => exact Bool.noConfusion h

theorem t_bool2_overlap_used (a b : Bool) (h : bool2 a b = false) : a = true → b = true → False := by
  unfold bool2 at h
  split at h
  next => exact Bool.noConfusion h
  next hov => exact hov

theorem t_lst2_overlap_used (xs : List Nat) (h : lst2 xs = 0) :
    ∀ a b t, xs = List.cons a (List.cons b t) → a + b = 0 := by
  unfold lst2 at h
  split at h
  next a b tail =>
    intro a' b' t heq
    injection heq with ha htail
    injection htail with hb _
    cases ha
    cases hb
    exact h
  next hov =>
    intro a' b' t heq
    exact False.elim (hov a' b' t heq)

theorem t_lit2_overlap (a b : Nat) (h : lit2 a b = 30) :
    (a = 0 → b = 1 → False) ∧ (∀ n, a = 0 → b = n + 2 → False) := by
  unfold lit2 at h
  split at h
  next => contradiction
  next => contradiction
  next h0 h1 => exact And.intro h0 h1

theorem t_hd_poly {α : Type u} (d : α) (xs : List α) (h : xs = List.nil) : hd d xs = d := by
  unfold hd
  split
  next => rfl
  next a tail => cases h

theorem t_over_applied (f g : Nat → Nat) (a b : Bool) (x : Nat) (h : bool2fn f g a b x = f x)
    (hfg : f x ≠ g x) : a = true ∧ b = true := by
  unfold bool2fn at h
  split at h
  next => exact And.intro rfl rfl
  next hov => exact False.elim (hfg h.symm)

theorem t_two_matchers (a b c d : Bool) (h : bool2 c d = bool2 a b) (ha : a = true) (hb : b = true) :
    c = true ∧ d = true := by
  unfold bool2 at h
  split at h
  next => exact And.intro rfl rfl
  next hov1 =>
    split at h
    next => exact Bool.noConfusion h
    next hov2 => exact False.elim (hov2 ha hb)

theorem t_repeated_discr (a : Bool) (h : bool2 a a = true) : a = true := by
  unfold bool2 at h
  split at h
  next => rfl
  next => exact Bool.noConfusion h

theorem t_dependent_hyp (o : Option Nat) (h : oget o = 5) (hq : h = h) : True := by
  unfold oget at h
  split at h <;> exact True.intro

theorem t_both_computed (x y : Nat) (h : bool2 (Nat.beq x 0) (Nat.beq y 0) = true) :
    Nat.beq x 0 = true ∧ Nat.beq y 0 = true := by
  unfold bool2 at h
  split at h
  next heq1 heq2 => exact And.intro heq1 heq2
  next => exact Bool.noConfusion h

theorem t_under_binder (n : Nat) : ∀ y : Nat, pred' n + y = pred' n + y := by
  unfold pred'
  split <;> intro y <;> rfl

theorem t_under_binder_overlap (a b : Bool) : ∀ y : Bool, bool2 a b = y → bool2 a b = y := by
  unfold bool2
  split
  next => intro y hy; exact hy
  next hov => intro y hy; exact hy

theorem t_foo_prop_tuple (x y : Foo) (h : fooProp x y) :
    Exists (fun s₁ => Exists (fun s₂ => x = Foo.ctor1 s₁ ∧ y = Foo.ctor1 s₂ ∧ ¬s₁ = s₂)) := by
  unfold fooProp at h
  split at h
  next s₁ s₂ heq =>
    injection heq with hx hy
    exact Exists.intro s₁ (Exists.intro s₂ (And.intro hx (And.intro hy h)))
  next hov =>
    exact False.elim h

def t_type_goal (b : Bool) : Type := by
  have : bool2 b b = bool2 b b := rfl
  unfold bool2 at this
  split at this
  next => exact Nat
  next => exact Bool
"#;

const DECLARED_MATCHER_REFUSALS: &[(&str, &str, &str)] = &[
    (
        "BoundDiscrMatcher.lean",
        "def pred' : Nat → Nat\n  | 0 => 0\n  | n + 1 => n\nexample : ∀ y : Nat, pred' y = y := by\n  unfold pred'\n  split\n",
        "Tactic `split` failed: Could not split an `if` or `match` expression in the goal",
    ),
    (
        "DeclaredFalseBranch.lean",
        "def bool2 : Bool → Bool → Bool\n  | true, true => true\n  | _, _ => false\nexample (a b : Bool) : bool2 a b = true := by\n  unfold bool2\n  split <;> rfl\n",
        "",
    ),
    (
        "DeclaredMissingBranch.lean",
        "def tri : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => n\nexample (n : Nat) : tri n = tri n := by\n  unfold tri\n  split\n  rfl\n  rfl\n",
        "",
    ),
];

#[test]
fn split_declared_matchers_matches_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(
        &lib,
        &root,
        "DeclaredMatchers.lean",
        DECLARED_MATCHER_TRACES,
        DECLARED_MATCHER_TRACES_EXPECTED,
    );
    accepted(
        &lib,
        &root,
        "DeclaredMatcherProofs.lean",
        DECLARED_MATCHER_PROOFS,
        "",
    );
    for (name, body, required_substring) in DECLARED_MATCHER_REFUSALS {
        let program = format!("prelude\nimport Init.SimpLemmas\n{body}");
        std::fs::write(root.join(name), program).unwrap();
        if let Some((code, stdout)) = pinned(&lib, &root, name) {
            assert_eq!(code, 1, "{name}: the pin moved: {stdout}");
        }
        let (code, stdout, stderr) = ours(&lib, &root, name);
        assert_eq!(code, 1, "{name}: {stdout}{stderr}");
        assert!(
            !format!("{stdout}{stderr}")
                .contains("split on a `match` expression is not implemented"),
            "{name} must not fall back to SplitMatchUnsupported: {stdout}{stderr}"
        );
        if !required_substring.is_empty() {
            assert!(
                stdout.contains(required_substring),
                "{name}: expected `{required_substring}` in:\n{stdout}{stderr}"
            );
        }
    }
}

#[test]
fn split_declared_matchers_checks_native_seed_proofs_and_every_branch() {
    let limits = fln::SourceCheckLimits::new(fln::EngineAdmissionLimits::new(
        fln::Budget::for_stack_bytes(8 * 1024 * 1024),
    ));
    let options = fln::KVMap::new();
    let base = fln::Engine::with_source_seed(limits.admission)
        .unwrap()
        .into_complete()
        .unwrap();
    let base = base
        .check_source_files(
            &[b"abbrev Unit : Type := PUnit\nabbrev Unit.unit : Unit := PUnit.unit\n"],
            &options,
            limits,
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    let root = base.logical_root(&options);
    let program = r#"
inductive Switch where
  | on
  | off

def pred' : Nat → Nat
  | 0 => 0
  | n + 1 => n

def switch2 : Switch → Switch → Switch
  | .on, .on => .on
  | _, _ => .off

def tri : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => n

theorem native_pred_eq_def (n : Nat) : pred' n = 0 ∨ pred' n + 1 = n := by
  rw [pred'.eq_def]
  split
  next => exact Or.inl rfl
  next k => exact Or.inr rfl

theorem native_switch2_overlap (a b : Switch) (h : switch2 a b = Switch.off) :
    a = Switch.on → b = Switch.on → False := by
  unfold switch2 at h
  split at h
  next => cases h
  next hov => exact hov

theorem native_tri_branches (n : Nat) : tri n = 0 ∨ tri n = 1 ∨ tri n + 2 = n := by
  unfold tri
  split
  next => exact Or.inl rfl
  next => exact Or.inr (Or.inl rfl)
  next k => exact Or.inr (Or.inr rfl)
"#;
    let checked = base
        .check_source_files(&[program.as_bytes()], &options, limits)
        .unwrap_or_else(|error| panic!("{program}\n{error:?}"))
        .into_complete()
        .unwrap();
    assert_eq!(
        checked.theorems, 4,
        "three source theorems plus realized `pred'.eq_def` all check"
    );
    assert_eq!(base.logical_root(&options), root);

    for (name, body) in [
        (
            "NativeBoundDiscrMatcher",
            "def pred' : Nat → Nat\n  | 0 => 0\n  | n + 1 => n\nexample : ∀ y : Nat, pred' y = y := by\n  unfold pred'\n  split\n",
        ),
        (
            "NativeDeclaredFalseBranch",
            "inductive Switch where\n  | on\n  | off\ndef switch2 : Switch → Switch → Switch\n  | .on, .on => .on\n  | _, _ => .off\nexample (a b : Switch) : switch2 a b = Switch.on := by\n  unfold switch2\n  split <;> rfl\n",
        ),
        (
            "NativeDeclaredMissingBranch",
            "def tri : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => n\nexample (n : Nat) : tri n = tri n := by\n  unfold tri\n  split\n  rfl\n  rfl\n",
        ),
    ] {
        let error = base
            .check_source_files(&[body.as_bytes()], &options, limits)
            .expect_err("bound discriminant, false branch, or missing branch must fail");
        assert!(
            !format!("{error:?}").contains("SplitMatchUnsupported"),
            "{name} must not fall back to SplitMatchUnsupported: {error:?}"
        );
        assert_eq!(base.logical_root(&options), root);
    }
}

/// Imported `.olean` `Lean.Meta.Match.Extension.extension` matchers (`Option.getD`, `Option.map`,
/// `Option.isSome`, `Option.bind`, `List.head?`, `List.isEmpty`) split through the same checked
/// path as source-declared matchers.
const IMPORTED_MATCHER_TRACES: &str = r#"prelude
import Init.SimpLemmas
set_option linter.unusedVariables false

example (o : Option Nat) (d : Nat) : Option.getD o d = d := by
  unfold Option.getD
  split
  trace_state
  all_goals sorry
"#;

const IMPORTED_MATCHER_TRACES_EXPECTED: &str = r#"case h_1
d : Nat
opt✝ : Option Nat
x✝ : Nat
⊢ x✝ = d

case h_2
d : Nat
opt✝ : Option Nat
⊢ d = d
ImportedMatchers.lean:5:0: warning: declaration uses `sorry`
"#;

const IMPORTED_MATCHER_PROOFS: &str = r#"prelude
import Init.Data.Option.Basic
import Init.Data.List.Basic
set_option linter.unusedVariables false

theorem option_getD_eq_some (o : Option Nat) (h : Option.getD o 0 = 5) : o = Option.some 5 := by
  unfold Option.getD at h
  split at h
  next x => cases h; rfl
  next => exact Nat.noConfusion h

theorem option_getD_computed (f : Nat → Option Nat) (k : Nat) (h : Option.getD (f k) 0 = 7) :
    f k = Option.some 7 := by
  unfold Option.getD at h
  split at h
  next x heq => cases h; exact heq
  next => exact Nat.noConfusion h

theorem option_map_eq_some {α β : Type} (f : α → β) (o : Option α) (b : β)
    (h : Option.map f o = Option.some b) : Exists (fun a => o = Option.some a ∧ f a = b) := by
  unfold Option.map at h
  split at h
  next a =>
    injection h with hfa
    exact Exists.intro a (And.intro rfl hfa)
  next => cases h

theorem option_isSome_iff {α : Type} (o : Option α) (h : Option.isSome o = true) :
    Exists (fun a => o = Option.some a) := by
  unfold Option.isSome at h
  split at h
  next a => exact Exists.intro a rfl
  next => exact Bool.noConfusion h

theorem option_bind_eq_some {α β : Type} (o : Option α) (f : α → Option β) (b : β)
    (h : Option.bind o f = Option.some b) : Exists (fun a => o = Option.some a ∧ f a = Option.some b) := by
  unfold Option.bind at h
  split at h
  next => cases h
  next a => exact Exists.intro a (And.intro rfl h)

theorem list_head?_eq_some {α : Type} (xs : List α) (a : α) (h : List.head? xs = Option.some a) :
    Exists (fun tl => xs = List.cons a tl) := by
  unfold List.head? at h
  split at h
  next => cases h
  next x tl =>
    injection h with hxa
    cases hxa
    exact Exists.intro tl rfl

theorem list_isEmpty_false {α : Type} (xs : List α) (h : List.isEmpty xs = false) :
    Exists (fun a => Exists (fun tl => xs = List.cons a tl)) := by
  unfold List.isEmpty at h
  split at h
  next => exact Bool.noConfusion h
  next a tl => exact Exists.intro a (Exists.intro tl rfl)
"#;

#[test]
fn split_imported_init_matchers_matches_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(
        &lib,
        &root,
        "ImportedMatchers.lean",
        IMPORTED_MATCHER_TRACES,
        IMPORTED_MATCHER_TRACES_EXPECTED,
    );
    accepted(
        &lib,
        &root,
        "ImportedMatcherProofs.lean",
        IMPORTED_MATCHER_PROOFS,
        "",
    );
    let false_branch = "prelude\nimport Init.SimpLemmas\nexample (o : Option Nat) (d : Nat) : Option.getD o d = d := by\n  unfold Option.getD\n  split <;> rfl\n";
    std::fs::write(root.join("ImportedFalseBranch.lean"), false_branch).unwrap();
    if let Some((code, stdout)) = pinned(&lib, &root, "ImportedFalseBranch.lean") {
        assert_eq!(code, 1, "ImportedFalseBranch.lean: the pin moved: {stdout}");
    }
    let (code, stdout, stderr) = ours(&lib, &root, "ImportedFalseBranch.lean");
    assert_eq!(code, 1, "ImportedFalseBranch.lean: {stdout}{stderr}");
    assert!(
        !format!("{stdout}{stderr}").contains("split on a `match` expression is not implemented"),
        "imported matcher must split and reject false branch: {stdout}{stderr}"
    );
}

const DITE_AND_INLINE_PROOFS: &str = r#"prelude
import Init.SimpLemmas
set_option linter.unusedVariables false

-- simpMatch.lean: 2-column literal-test `dite` matcher.
def fLit (x y : Nat) : Nat :=
  match x, y with
  | 0, 0 => 1
  | _, _ => 2

theorem fLit_inline_rfl (x y : Nat) :
    fLit x y = (match x, y with | 0, 0 => 1 | _, _ => 2) := rfl

example (h : fLit x y = 1) : fLit x y ≠ 2 := by
  simp [fLit] at *
  split
  next => decide
  next x' y' hnp =>
    set_option linter.unusedSimpArgs false in
    simp [hnp] at h

-- Multi-literal 1-column `dite` matcher + def/inline `rfl`.
def gLit (x : Nat) : Nat :=
  match x with
  | 0 => 10
  | 1 => 20
  | _ => 30

theorem gLit_inline_rfl (x : Nat) :
    gLit x = (match x with | 0 => 10 | 1 => 20 | _ => 30) := rfl

theorem gLit_split (x : Nat) : gLit x ≥ 10 := by
  unfold gLit
  split
  next => decide
  next => decide
  next => decide

-- Inline `Nat` literal catch-all `match` (formerly refused as `MATCH`).
example (x : Nat) : (match x with | 0 => 1 | _ => 2) > 0 := by
  split
  next => decide
  next => decide

-- 1168.lean: 1-arm wildcard inline `match` in theorem signature.
theorem ex_1168 : True ∧ (match True with | _ => True) := by
  constructor; exact trivial
  split; trivial

-- 1200.lean: inline `match` on polymorphic `none` with auto-bound `{α}`.
example
(h : match none (α := α) with
  | some _ => True
  | _ => True) : True := by
  split at h <;> trivial

-- splitAtCode.lean: inline tuple `match` inside `Decidable (...)` return type.
inductive FooCode where
  | ctor1 (s : Nat)
  | ctor2 (s : String)

def test_splitAtCode (x y : FooCode) : Decidable (match (x, y) with
  | (.ctor1 s₁, .ctor1 s₂) => ¬s₁ = s₂
  | _ => False) := by
  split <;> infer_instance

-- 4313.lean: Prop `if`, Type `if`, and auto-bound Type inline `match`.
example {A B : Prop} {p : Prop} [Decidable p] (h : if p then A else B) : A ∨ B := by
  split at h
  next => exact .inl h
  next => exact .inr h

example {A B : Type} {p : Prop} [Decidable p] (h : if p then A else B) : Sum A B := by
  split at h
  next => exact .inl h
  next => exact .inr h

example {A B : Type} (h : match b with | true => A | false => B) : Sum A B := by
  split at h
  next => exact .inl h
  next => exact .inr h

-- 3229.lean: cached `discharge?` across nested `if`.
example (b : Bool) : (if b then 1 else if b then 1 else 0) = (if b then 1 else 0) := by
  split <;> rfl
"#;

const OVERAPPLIED_AND_BACKWARD_TRACES: &str = r#"prelude
import Init.SimpLemmas

example {P} [Decidable P] {f g : Nat → Nat} {x : Nat} : (if P then f else g) x = 37 := by
  split
  next => trace_state; sorry
  next => trace_state; sorry

example {P} [Decidable P] {f g : Nat → Nat} {x : Nat} {b : Bool} :
    (match b with | true => f | false => g) x = 37 := by
  split
  next => trace_state; sorry
  next => trace_state; sorry

example (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] (hp : p) :
    (if q then 0 else 1) + (if r then (if p then 1 else 2) else 3) = 0 := by
  split
  next => trace_state; sorry
  next => trace_state; sorry

set_option backward.split false

example (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] (hp : p) :
    (if q then 0 else 1) + (if r then (if p then 1 else 2) else 3) = 0 := by
  split
  next => trace_state; sorry
  next => trace_state; sorry
"#;

const OVERAPPLIED_AND_BACKWARD_EXPECTED: &str = r#"P : Prop
inst✝ : Decidable P
f g : Nat → Nat
x : Nat
h✝ : P
⊢ f x = 37
P : Prop
inst✝ : Decidable P
f g : Nat → Nat
x : Nat
h✝ : ¬P
⊢ g x = 37
OverappliedAndBackward.lean:4:0: warning: declaration uses `sorry`
P : Prop
inst✝ : Decidable P
f g : Nat → Nat
x : Nat
b✝ : Bool
⊢ f x = 37
P : Prop
inst✝ : Decidable P
f g : Nat → Nat
x : Nat
b✝ : Bool
⊢ g x = 37
OverappliedAndBackward.lean:9:0: warning: declaration uses `sorry`
p q r : Prop
inst✝² : Decidable p
inst✝¹ : Decidable q
inst✝ : Decidable r
hp : p
h✝ : q
⊢ 0 + ite r 1 3 = 0
p q r : Prop
inst✝² : Decidable p
inst✝¹ : Decidable q
inst✝ : Decidable r
hp : p
h✝ : ¬q
⊢ 1 + ite r 1 3 = 0
OverappliedAndBackward.lean:15:0: warning: declaration uses `sorry`
p q r : Prop
inst✝² : Decidable p
inst✝¹ : Decidable q
inst✝ : Decidable r
hp : p
h✝ : q
⊢ 0 + ite r (ite p 1 2) 3 = 0
p q r : Prop
inst✝² : Decidable p
inst✝¹ : Decidable q
inst✝ : Decidable r
hp : p
h✝ : ¬q
⊢ 1 + ite r (ite p 1 2) 3 = 0
OverappliedAndBackward.lean:23:0: warning: declaration uses `sorry`
"#;

#[test]
fn literal_split_rebinds_both_earlier_exclusions_and_checks_the_third_branch() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    let program = |third: u32| {
        format!(
            "prelude
import Init.SimpLemmas
def dispatchLit (x : Nat) : Nat :=
  match x with
  | 0 => 10
  | 1 => 20
  | 2 => {third}
  | _ => 40

theorem dispatchLit_split (x : Nat) : dispatchLit x ≥ 10 := by
  unfold dispatchLit
  split
  next => decide
  next => decide
  next => decide
  next => decide
"
        )
    };
    accepted(&lib, &root, "ThreeLit.lean", &program(30), "");
    let name = "ThreeBad.lean";
    std::fs::write(root.join(name), program(3)).unwrap();
    if let Some((code, stdout)) = pinned(&lib, &root, name) {
        assert_eq!(code, 1, "the pin moved: {stdout}");
    }
    let (code, stdout, stderr) = ours(&lib, &root, name);
    assert_eq!(code, 1, "{stdout}{stderr}");
    assert!(
        stdout.contains("Tactic `decide` proved that the proposition\n  3 ≥ 10\nis false"),
        "{stdout}{stderr}"
    );
}

#[test]
fn split_dite_inline_and_options_matches_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    accepted(
        &lib,
        &root,
        "DiteAndInlineProofs.lean",
        DITE_AND_INLINE_PROOFS,
        "",
    );
    accepted(
        &lib,
        &root,
        "OverappliedAndBackward.lean",
        OVERAPPLIED_AND_BACKWARD_TRACES,
        OVERAPPLIED_AND_BACKWARD_EXPECTED,
    );
    // `splitErrors.lean`: structure cases hint (`Equivalence R`) and `trace.split.failure true`
    // suppressing the `Use set_option trace.split.failure true` hint.
    let struct_hint = "prelude\nimport Init.SimpLemmas\nexample {R : α → α → Prop} (h : Equivalence R) : False := by\n  split at h\n";
    std::fs::write(root.join("StructHint.lean"), struct_hint).unwrap();
    if let Some((code, stdout)) = pinned(&lib, &root, "StructHint.lean") {
        assert_eq!(code, 1, "StructHint.lean: the pin moved: {stdout}");
        assert!(
            stdout.contains(
                "If you meant to destruct this structure, use the `cases` tactic instead"
            ),
            "StructHint.lean: pin moved: {stdout}"
        );
    }
    let (code, stdout, stderr) = ours(&lib, &root, "StructHint.lean");
    assert_eq!(code, 1, "StructHint.lean: {stdout}{stderr}");
    assert!(
        stdout.contains("If you meant to destruct this structure, use the `cases` tactic instead"),
        "StructHint.lean: {stdout}{stderr}"
    );
    assert!(
        stdout.contains("Use `set_option trace.split.failure true`"),
        "StructHint.lean: {stdout}{stderr}"
    );

    let trace_opt = "prelude\nimport Init.SimpLemmas\nexample : False := by\n  have t : True := trivial\n  set_option trace.split.failure true in\n  split at *\n";
    std::fs::write(root.join("TraceSplitOpt.lean"), trace_opt).unwrap();
    if let Some((code, stdout)) = pinned(&lib, &root, "TraceSplitOpt.lean") {
        assert_eq!(code, 1, "TraceSplitOpt.lean: the pin moved: {stdout}");
        assert!(
            !stdout.contains("Use `set_option trace.split.failure true`"),
            "TraceSplitOpt.lean: pin moved: {stdout}"
        );
    }
    let (code, stdout, stderr) = ours(&lib, &root, "TraceSplitOpt.lean");
    assert_eq!(code, 1, "TraceSplitOpt.lean: {stdout}{stderr}");
    assert!(
        stdout.contains("Could not split the goal or any of the following hypotheses: `t`"),
        "TraceSplitOpt.lean: {stdout}{stderr}"
    );
    assert!(
        !stdout.contains("Use `set_option trace.split.failure true`"),
        "TraceSplitOpt.lean must omit the hint when trace.split.failure is true: {stdout}{stderr}"
    );
}
