//! Matchers: a definition by pattern matching declares `f.match_<n>` and applies it, as the
//! pin's `match` elaboration does (vendored `Lean/Meta/Match/Match.lean`, `mkMatcher` and
//! `mkMatcherAuxDefinition`), and `match` prints from it (`delabAppMatch`,
//! `Lean/PrettyPrinter/Delaborator/Builtins.lean`).
//!
//! Through the installed `lean` over `prelude` with `Init.Data.Repr` and
//! `Init.Data.List.Basic`. Every program is compared byte-for-byte with the pinned `lean`
//! binary when it is present. A `match` this engine still compiles to recursors is refused
//! typed where the pin prints its matcher, never printed otherwise.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

const HEADER: &str = "prelude\nimport Init.Data.Repr\nimport Init.Data.List.Basic\n";

/// Programs the pin accepts, and its stdout.
const ACCEPTED: &[(&str, &str, &str)] = &[
    (
        "nested_recursion",
        "inductive Nested where
  | leaf : Nat → Nested
  | children : List Nested → Nested
def Nested.walk (tree : Nested) : Nat := match tree with
  | .leaf n => n
  | .children .nil => 0
  | .children (.cons t _) => Nested.walk t
termination_by structural tree
#print Nested.walk
",
        "def Nested.walk : Nested → Nat :=
fun tree => tree.brecOn Nested.walk._f fun t f => PUnit.unit
",
    ),
    (
        "discriminant_and_pattern_shadowing",
        "set_option linter.unusedVariables false
def shadowBranch (x x : Nat) :=
  match x with
  | 0 => x + 1
  | Nat.succ _ => x + 2
#print shadowBranch
set_option pp.safeShadowing false in
#print shadowBranch
def copyBranch (n : Nat) :=
  match n with
  | 0 => n
  | Nat.succ k => k + n
#print copyBranch
def patternBranch (n : Nat) :=
  match n with
  | 0 => 0
  | Nat.succ n => n
#print patternBranch
theorem shadowZero (n : Nat) : shadowBranch n 0 = 1 := rfl
theorem copyOne : copyBranch 1 = 1 := rfl
theorem patternOne : patternBranch 1 = 0 := rfl
",
        "def shadowBranch : Nat → Nat → Nat :=
fun x x_1 =>
  match x_1 with
  | 0 => x_1 + 1
  | n.succ => x_1 + 2
def shadowBranch : Nat → Nat → Nat :=
fun x x_1 =>
  match x_1 with
  | 0 => x_1 + 1
  | n.succ => x_1 + 2
def copyBranch : Nat → Nat :=
fun n =>
  match n with
  | 0 => n
  | k.succ => k + n
def patternBranch : Nat → Nat :=
fun n =>
  match n with
  | 0 => 0
  | n.succ => n
",
    ),
    (
        "structural_recursion",
        "def len : List Nat → Nat\n  | [] => 0\n  | _ :: t => len t + 1\n#print len\n",
        "def len : List Nat → Nat :=\nfun x => List.brecOn x len._f\n",
    ),
    (
        "structural_parameters",
        "def count : Nat → Nat
  | 0 => 0
  | n+1 => count n + 1
#print count
def collect (n : Nat) : Nat := match n with
  | 0 => 0
  | k+1 => collect k
#print collect
def size {α : Type u} : List α → Nat
  | [] => 0
  | _ :: t => size t + 1
#print size
def sumFrom (base : Nat) : List Nat → Nat
  | [] => base
  | x :: xs => x + sumFrom base xs
#print sumFrom
",
        "def count : Nat → Nat :=
fun x => Nat.brecOn x count._f
def collect : Nat → Nat :=
fun n => Nat.brecOn n collect._f
def size.{u} : {α : Type u} → List α → Nat :=
fun {α} x => List.brecOn x size._f
def sumFrom : Nat → List Nat → Nat :=
fun base x => List.brecOn x (sumFrom._f base)
",
    ),
    (
        "structural_names",
        "def walk (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => walk x n + 1
#print walk
def skip (xs : List Nat) (base : Nat) : Nat := match xs with
  | [] => base
  | _ :: tail => skip tail base
#print skip
def addN (n : Nat) : Nat → Nat := match n with
  | 0 => fun k => k
  | m+1 => fun k => addN m k + 1
#print addN
",
        "def walk : Nat → Nat → Nat :=
fun x x_1 => Nat.brecOn x_1 (walk._f x)
def skip : List Nat → Nat → Nat :=
fun xs base => List.brecOn xs (skip._f base)
def addN : Nat → Nat → Nat :=
fun n => Nat.brecOn (motive := fun n => Nat → Nat) n addN._f
",
    ),
    (
        "varying_accumulator",
        "def acc : List Nat → Nat → Nat
  | [], n => n
  | x :: xs, n => acc xs (x + n)
#print acc
def jump (acc n : Nat) : Nat := match n with
  | 0 => acc
  | 1 => acc
  | k+2 => jump (acc+2) k
termination_by structural n
#print jump
def both (base a n b : Nat) : Nat := match n with
  | 0 => base + a + b
  | k+1 => both base (a+1) k (b+2)
termination_by structural n
#print both
def spread : Nat → Nat → Nat → Nat
  | 0, a, b => a + b
  | k+1, a, b => spread k (a+1) (b+2)
#print spread
",
        "def acc : List Nat → Nat → Nat :=
fun x x_1 => List.brecOn (motive := fun x => Nat → Nat) x acc._f x_1
def jump : Nat → Nat → Nat :=
fun acc n => Nat.brecOn (motive := fun n => Nat → Nat) n jump._f acc
def both : Nat → Nat → Nat → Nat → Nat :=
fun base a n b => Nat.brecOn (motive := fun n => Nat → Nat → Nat) n (both._f base) a b
def spread : Nat → Nat → Nat → Nat :=
fun x x_1 x_2 => Nat.brecOn (motive := fun x => Nat → Nat → Nat) x spread._f x_1 x_2
",
    ),
    (
        "indexed_recursion",
        "inductive CourseVec (A : Type u) : Nat → Type u where
  | nil : CourseVec A 0
  | cons (n : Nat) : A → CourseVec A n → CourseVec A (Nat.succ n)
def countVec {A : Type u} (n : Nat) (xs : CourseVec A n) : Nat := match xs with
  | .nil => 0
  | .cons _ _ .nil => 1
  | .cons _ _ (.cons k _ tail) => countVec k tail + 2
termination_by structural xs
#print countVec
",
        "def countVec.{u} : {A : Type u} → (n : Nat) → CourseVec A n → Nat :=
fun {A} n xs => CourseVec.brecOn xs countVec._f
",
    ),
    (
        "printing_definitions_by_matching",
        "def pred' : Nat → Nat
  | 0 => 0
  | n+1 => n
#print pred'
#check @pred'.match_1
def bool2 : Bool → Bool → Bool
  | true, true => true
  | _, _ => false
#print bool2
#check @bool2.match_1
def boolOr : Bool → Bool → Bool
  | false, b => b
  | true, _ => true
#print boolOr
def lst2 : List Nat → Nat
  | a :: b :: _ => a + b
  | _ => 0
#print lst2
#check @lst2.match_1
#check lst2.eq_2
def tri : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => n
#print tri
#check @tri.match_1
",
        "def pred' : Nat → Nat :=
fun x =>
  match x with
  | 0 => 0
  | n.succ => n
pred'.match_1 : (motive : Nat → Sort u_1) → (x : Nat) → (Unit → motive 0) → ((n : Nat) → motive n.succ) → motive x
def bool2 : Bool → Bool → Bool :=
fun x x_1 =>
  match x, x_1 with
  | true, true => true
  | x, x_2 => false
bool2.match_1 : (motive : Bool → Bool → Sort u_1) →
  (x x_1 : Bool) → (Unit → motive true true) → ((x x_2 : Bool) → motive x x_2) → motive x x_1
def boolOr : Bool → Bool → Bool :=
fun x x_1 =>
  match x, x_1 with
  | false, b => b
  | true, x => true
def lst2 : List Nat → Nat :=
fun x =>
  match x with
  | a :: b :: tail => a + b
  | x => 0
lst2.match_1 : (motive : List Nat → Sort u_1) →
  (x : List Nat) → ((a b : Nat) → (tail : List Nat) → motive (a :: b :: tail)) → ((x : List Nat) → motive x) → motive x
lst2.eq_2 (x✝ : List Nat) (x_2 : ∀ (a b : Nat) (tail : List Nat), x✝ = a :: b :: tail → False) : lst2 x✝ = 0
def tri : Nat → Nat :=
fun x =>
  match x with
  | 0 => 0
  | 1 => 1
  | n.succ.succ => n
tri.match_1 : (motive : Nat → Sort u_1) →
  (x : Nat) → (Unit → motive 0) → (Unit → motive 1) → ((n : Nat) → motive n.succ.succ) → motive x
",
    ),
    (
        "closures_universes_and_constructors",
        "def hd {α : Type u} (d : α) : List α → α
  | [] => d
  | a :: _ => a
#print hd
#check @hd.match_1
def first [Inhabited α] : List α → α
  | [] => default
  | a :: _ => a
#print first
def sw : Nat × Nat → Nat × Nat
  | (a, b) => (b, a)
#print sw
#check @sw.match_1
inductive C where | r | g | b
def cn : C → Nat
  | .r => 0
  | .g => 1
  | .b => 2
#print cn
#check @cn.match_1
def opt2 : Option (Option Nat) → Nat
  | some (some n) => n
  | some none => 1
  | none => 0
#print opt2
#check @opt2.match_1
structure P where
  a : Nat
  b : Nat
def swp : P → P
  | ⟨x, y⟩ => ⟨y, x⟩
#print swp
def k : Nat → Nat := fun n => match n with
  | 0 => 1
  | m+1 => m
#print k
",
        "def hd.{u} : {α : Type u} → α → List α → α :=
fun {α} d x =>
  match x with
  | List.nil => d
  | a :: tail => a
@hd.match_1 : {α : Type u_1} →
  (motive : List α → Sort u_2) →
    (x : List α) → (Unit → motive List.nil) → ((a : α) → (tail : List α) → motive (a :: tail)) → motive x
def first.{u_1} : {α : Type u_1} → [Inhabited α] → List α → α :=
fun {α} [Inhabited α] x =>
  match x with
  | List.nil => default
  | a :: tail => a
def sw : Nat × Nat → Nat × Nat :=
fun x =>
  match x with
  | { fst := a, snd := b } => { fst := b, snd := a }
sw.match_1 : (motive : Nat × Nat → Sort u_1) →
  (x : Nat × Nat) → ((a b : Nat) → motive { fst := a, snd := b }) → motive x
def cn : C → Nat :=
fun x =>
  match x with
  | C.r => 0
  | C.g => 1
  | C.b => 2
cn.match_1 : (motive : C → Sort u_1) →
  (x : C) → (Unit → motive C.r) → (Unit → motive C.g) → (Unit → motive C.b) → motive x
def opt2 : Option (Option Nat) → Nat :=
fun x =>
  match x with
  | some (some n) => n
  | some none => 1
  | none => 0
opt2.match_1 : (motive : Option (Option Nat) → Sort u_1) →
  (x : Option (Option Nat)) →
    ((n : Nat) → motive (some (some n))) → (Unit → motive (some none)) → (Unit → motive none) → motive x
def swp : P → P :=
fun x =>
  match x with
  | { a := x, b := y } => { a := y, b := x }
def k : Nat → Nat :=
fun n =>
  match n with
  | 0 => 1
  | m.succ => m
",
    ),
    (
        "unfolding_theorems_state_the_matcher",
        "def pred' : Nat → Nat
  | 0 => 0
  | n+1 => n
#check @pred'.eq_def
#check @pred'.eq_unfold
#check pred'.eq_2
def oget : Option Nat → Nat
  | some x => x
  | none => 0
#check oget.eq_def
#check oget.eq_unfold
def bool2 : Bool → Bool → Bool
  | true, true => true
  | _, _ => false
#check bool2.eq_def
#check bool2.eq_2
def hd {α : Type u} (d : α) : List α → α
  | [] => d
  | a :: _ => a
#check @hd.eq_def
#check hd.eq_unfold
theorem t (n : Nat) : pred' n = (match n with | 0 => 0 | k+1 => k) := pred'.eq_def n
",
        "pred'.eq_def : ∀ (x : Nat),
  pred' x =
    match x with
    | 0 => 0
    | n.succ => n
pred'.eq_unfold : pred' = fun x =>
  match x with
  | 0 => 0
  | n.succ => n
pred'.eq_2 (n : Nat) : pred' n.succ = n
oget.eq_def (x✝ : Option Nat) :
  oget x✝ =
    match x✝ with
    | some x => x
    | none => 0
oget.eq_unfold :
  oget = fun x =>
    match x with
    | some x => x
    | none => 0
bool2.eq_def (x✝ x✝¹ : Bool) :
  bool2 x✝ x✝¹ =
    match x✝, x✝¹ with
    | true, true => true
    | x, x_1 => false
bool2.eq_2 (x✝ x✝¹ : Bool) (x_4 : x✝ = true → x✝¹ = true → False) : bool2 x✝ x✝¹ = false
@hd.eq_def : ∀ {α : Type u_1} (d : α) (x : List α),
  hd d x =
    match x with
    | List.nil => d
    | a :: tail => a
hd.eq_unfold.{u} :
  @hd = fun {α} d x =>
    match x with
    | List.nil => d
    | a :: tail => a
",
    ),
    (
        "sharing_namespaces_sections_and_privacy",
        "def pred' : Nat → Nat
  | 0 => 0
  | n+1 => n
def pred2 (n : Nat) : Nat := match n with
  | 0 => 0
  | k+1 => k
#print pred2
#check pred2.eq_2
#check @pred2.eq_def
private def pv : Bool → Nat
  | true => 1
  | false => 0
#print pv
#print pv.match_1
#check pv.eq_def
#check @pv.match_1
namespace Foo
def dbl : Bool → Nat
  | true => 2
  | false => 0
end Foo
#print Foo.dbl
open Foo in
#check dbl.eq_def
section
variable (k : Nat)
def addk : Bool → Nat
  | true => k
  | false => 0
#print addk
end
",
        "def pred2 : Nat → Nat :=
fun n =>
  match n with
  | 0 => 0
  | k.succ => k
pred2.eq_2 (n_1 : Nat) : pred2 n_1.succ = n_1
pred2.eq_def : ∀ (n : Nat),
  pred2 n =
    match n with
    | 0 => 0
    | k.succ => k
private def pv : Bool → Nat :=
fun x =>
  match x with
  | true => 1
  | false => 0
private def pv.match_1.{u_1} : (motive : Bool → Sort u_1) →
  (x : Bool) → (Unit → motive true) → (Unit → motive false) → motive x :=
fun motive x h_1 h_2 => Bool.casesOn x (h_2 Unit.unit) (h_1 Unit.unit)
pv.eq_def (x✝ : Bool) :
  pv x✝ =
    match x✝ with
    | true => 1
    | false => 0
pv.match_1 : (motive : Bool → Sort u_1) → (x : Bool) → (Unit → motive true) → (Unit → motive false) → motive x
def Foo.dbl : Bool → Nat :=
fun x =>
  match x with
  | true => 2
  | false => 0
Foo.dbl.eq_def (x✝ : Bool) :
  dbl x✝ =
    match x✝ with
    | true => 2
    | false => 0
def addk : Nat → Bool → Nat :=
fun k x =>
  match x with
  | true => k
  | false => 0
",
    ),
    (
        "matcher_terms_and_reduction",
        "def bool2 : Bool → Bool → Bool
  | true, true => true
  | _, _ => false
example : bool2 true true = true := rfl
example : bool2 true false = false := by decide
#eval bool2 true true
theorem e (a b : Bool) :
    bool2 a b = bool2.match_1 (fun _ _ => Bool) a b (fun _ => true) (fun _ _ => false) := rfl
theorem s (b : Bool) : bool2 false b = false := by simp [bool2]
def pred1 : Nat → Nat
  | 0 => 0
  | n+1 => n
theorem p1 (n : Nat) : pred1 (Nat.succ n) = n := by simp only [pred1]
theorem p2 (n : Nat) : pred1 (n + 1) = n := by unfold pred1; rfl
theorem p3 (n : Nat) : pred1 (n + 1) = n := by rw [pred1]
theorem p4 (n : Nat) : pred1 n = (match n with | 0 => 0 | k+1 => k) := rfl
#eval pred1 10
def hd {α : Type u} (d : α) : List α → α
  | [] => d
  | a :: _ => a
#eval hd 0 [3, 4]
theorem h1 (a : Nat) (l : List Nat) : hd 0 (a :: l) = a := by simp [hd]
def f (xs ys : List α) : Nat :=
  match xs, ys with
  | [], [] => 0
  | _,  [] => 1
  | _,  _  => 2
#eval f [1] ([] : List Nat)
#check fun {α : Type} (motive : List α → List α → Type)
  (h1 : Unit → motive [] [])
  (h2 : (x : List α) → motive x [])
  (h3 : (x x_1 : List α) → motive x x_1)
  => f.match_1 (motive := motive) [] [] h1 h2 h3
",
        "true
9
3
1
fun {α} motive h1 h2 h3 =>
  match List.nil, List.nil with
  | List.nil, List.nil => h1 Unit.unit
  | x, List.nil => h2 x
  | x, x_1 =>
    h3 x
      x_1 : {α : Type} →
  (motive : List α → List α → Type) →
    (Unit → motive List.nil List.nil) →
      ((x : List α) → motive x List.nil) → ((x x_1 : List α) → motive x x_1) → motive List.nil List.nil
",
    ),
    (
        "structural_recursion_matcher_and_sunfold",
        "def Tower : Nat → Type
  | 0 => Nat
  | n + 1 => Tower n → Tower n
#check @Tower.match_1
#print Tower.match_1
#check @Tower._sunfold
#print Tower._sunfold
def Tower.below : Nat := 1
def Tower.brecOn : Nat := 1
def plain (n : Nat) : Nat := match n with
  | 0 => 1
  | k + 1 => k
#print plain
def plain.match_1 : Nat := 1
def plain._sunfold : Nat := 1
def plain.splitter : Nat := 1
def plain.congr_eq_1 : Nat := 1
#check plain.match_1
",
        "Tower.match_1 : (motive : Nat → Sort u_1) → (x : Nat) → (Unit → motive 0) → ((n : Nat) → motive n.succ) → motive x
@[instance_reducible] def Tower.match_1.{u_1} : (motive : Nat → Sort u_1) →
  (x : Nat) → (Unit → motive 0) → ((n : Nat) → motive n.succ) → motive x :=
fun motive x h_1 h_2 => Nat.casesOn x (h_1 Unit.unit) fun n => h_2 n
Tower._sunfold : Nat → Type
def Tower._sunfold : Nat → Type :=
fun x =>
  match x with
  | 0 => Nat
  | n.succ => Tower n → Tower n
def plain : Nat → Nat :=
fun n =>
  match n with
  | 0 => 1
  | k.succ => k
plain.match_1 : Nat
",
    ),
    (
        "a_literal_test",
        "def isZero : Nat → Bool | 0 => true | _ => false\n#print isZero\n",
        "def isZero : Nat → Bool :=
fun x =>
  match x with
  | 0 => true
  | x => false
",
    ),
    (
        "pattern_functions_in_types_and_bodies",
        "structure Reader where
  run : Bool → Nat
def reader : Reader := { run := fun | true => 7 | false => 9 }
def apply (f : Bool → Nat) (b : Bool) : Nat := f b
theorem supplied : apply (fun | true => 17 | false => 19) true = 17 := by rfl
theorem callback : (fun | 7 => 11 | _ => 13) 7 = 11 := by rfl
#print reader
#check @reader.match_1
#print supplied
#print callback
#check @callback.match_1
",
        "def reader : Reader :=
{
  run := fun x =>
    match x with
    | true => 7
    | false => 9 }
reader.match_1 : (motive : Bool → Sort u_1) → (x : Bool) → (Unit → motive true) → (Unit → motive false) → motive x
theorem supplied : apply
    (fun x =>
      match x with
      | true => 17
      | false => 19)
    true =
  17 :=
Eq.refl
  (apply
    (fun x =>
      match x with
      | true => 17
      | false => 19)
    true)
theorem callback : (fun x =>
      match x with
      | 7 => 11
      | x => 13)
    7 =
  11 :=
Eq.refl
  ((fun x =>
      match x with
      | 7 => 11
      | x => 13)
    7)
callback.match_1 : (motive : Nat → Sort u_1) → (x : Nat) → (Unit → motive 7) → ((x : Nat) → motive x) → motive x
",
    ),
];

/// Programs the pin refuses because the definition's auxiliary was already declared or reserved.
const CONFLICTS: &[(&str, &str, &str)] = &[
    (
        "redeclare_tower_match_1",
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\ndef Tower.match_1 : Nat := 1\n",
        "`Tower.match_1` has already been declared",
    ),
    (
        "redeclare_tower_sunfold",
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\ndef Tower._sunfold : Nat := 1\n",
        "`Tower._sunfold` has already been declared",
    ),
    (
        "redeclare_tower_f",
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\ndef Tower._f : Nat := 1\n",
        "`Tower._f` has already been declared",
    ),
    (
        "redeclare_plain_match_1",
        "def plain (n : Nat) : Nat := match n with\n  | 0 => 1\n  | k + 1 => k\ndef plain.match_1 : Nat := 1\n",
        "`plain.match_1` has already been declared",
    ),
    (
        "redeclare_prop_sunfold",
        "def P : Nat → Prop\n  | 0 => True\n  | n + 1 => P n\ndef P._sunfold : Nat := 1\n",
        "`P._sunfold` has already been declared",
    ),
    (
        "redeclare_prop_match_1",
        "def P : Nat → Prop\n  | 0 => True\n  | n + 1 => P n\ndef P.match_1 : Nat := 1\n",
        "`P.match_1` has already been declared",
    ),
    (
        "reserve_tower_match_1_splitter",
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\ndef Tower.match_1.splitter : Nat := 1\n",
        "`Tower.match_1.splitter` is a reserved name",
    ),
    (
        "reserve_tower_match_1_congr_eq_1",
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\ndef Tower.match_1.congr_eq_1 : Nat := 1\n",
        "`Tower.match_1.congr_eq_1` is a reserved name",
    ),
    (
        "reserve_tower_match_1_congr_eq_0",
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\ndef Tower.match_1.congr_eq_0 : Nat := 1\n",
        "`Tower.match_1.congr_eq_0` is a reserved name",
    ),
    (
        "reserve_tower_eq_1",
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\ndef Tower.eq_1 : Nat := 1\n",
        "`Tower.eq_1` is a reserved name",
    ),
    (
        "reserve_tower_eq_def",
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\ndef Tower.eq_def : Nat := 1\n",
        "`Tower.eq_def` is a reserved name",
    ),
    (
        "reserve_tower_induct",
        "def Tower : Nat → Type\n  | 0 => Nat\n  | n + 1 => Tower n → Tower n\ndef Tower.induct : Nat := 1\n",
        "`Tower.induct` is a reserved name",
    ),
    (
        "reserve_plain_eq_1",
        "def plain (n : Nat) : Nat := match n with\n  | 0 => 1\n  | k + 1 => k\ndef plain.eq_1 : Nat := 1\n",
        "`plain.eq_1` is a reserved name",
    ),
];

/// The wrapper prints a reference to the functional. Its own compiled
/// body still lacks the pin's matcher and must not leak private terms.
const COMPILED: &[(&str, &str, &str)] = &[(
    "nested_functional",
    "inductive Nested where
  | leaf : Nat → Nested
  | children : List Nested → Nested
def Nested.walk (tree : Nested) : Nat := match tree with
  | .leaf n => n
  | .children .nil => 0
  | .children (.cons t _) => Nested.walk t
termination_by structural tree
#print Nested.walk._f
",
    "#print cannot print a compiled `match` or recursion the way the pin does",
)];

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
        .filter(|lib| lib.join("Init/Core.olean").is_file());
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
    let path = std::env::temp_dir().join(format!(
        "fln-matchers-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

/// The installed `lean` on `HEADER` + `program`, and the pinned binary's run when present. The
/// file is named relatively, so diagnostics print as the pin prints them.
fn run(lib: &Path, root: &Path, name: &str, program: &str) -> (Run, Option<Run>) {
    let file = format!("{name}.lean");
    std::fs::write(root.join(&file), format!("{HEADER}{program}")).unwrap();
    let collect = |output: std::process::Output| Run {
        code: output.status.code().expect("normal process exit"),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    };
    let ours = collect(
        Command::new(env!("CARGO_BIN_EXE_lean"))
            .arg(&file)
            .current_dir(root)
            .env("LEAN_PATH", lib)
            .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
            .output()
            .expect("run the installed lean"),
    );
    let theirs = lib
        .parent()
        .and_then(Path::parent)
        .map(|toolchain| toolchain.join("bin/lean"))
        .filter(|lean| lean.is_file())
        .map(|pinned| {
            collect(
                Command::new(pinned)
                    .arg(&file)
                    .current_dir(root)
                    .env("LEAN_PATH", lib)
                    .output()
                    .expect("run the pinned lean"),
            )
        });
    (ours, theirs)
}

#[test]
fn definitions_by_matching_declare_and_print_the_pins_matchers() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    for (name, program, expected) in ACCEPTED {
        let (ours, pinned) = run(&lib, &root, name, program);
        assert_eq!(ours.code, 0, "{name}: {program}\n{}", ours.stderr);
        assert_eq!(&ours.stdout, expected, "{name}");
        if let Some(pinned) = pinned {
            assert_eq!(pinned.code, 0, "{name}: the pinned lean refuses it");
            assert_eq!(&pinned.stdout, expected, "{name}: the pin's stdout moved");
        }
    }
    for (name, program, message) in CONFLICTS {
        let (ours, pinned) = run(&lib, &root, name, program);
        assert_eq!(
            ours.code, 1,
            "{name}: {program}\nstdout={}\nstderr={}",
            ours.stdout, ours.stderr
        );
        let ours_combined = format!("{}{}", ours.stdout, ours.stderr);
        assert!(ours_combined.contains(message), "{name}: {ours_combined}");
        if let Some(pinned) = pinned {
            assert_eq!(pinned.code, 1, "{name}: the pinned lean accepted it");
            let pinned_combined = format!("{}{}", pinned.stdout, pinned.stderr);
            assert!(
                pinned_combined.contains(message),
                "{name}: {pinned_combined}"
            );
        }
    }
    for (name, program, message) in COMPILED {
        let (ours, pinned) = run(&lib, &root, name, program);
        assert_eq!(ours.code, 5, "{name}: {program}\n{}", ours.stderr);
        assert!(ours.stderr.contains(message), "{name}: {}", ours.stderr);
        assert!(ours.stdout.is_empty(), "{name}: {}", ours.stdout);
        if let Some(pinned) = pinned {
            assert_eq!(pinned.code, 0, "{name}: the pinned lean refuses it");
        }
    }
}
