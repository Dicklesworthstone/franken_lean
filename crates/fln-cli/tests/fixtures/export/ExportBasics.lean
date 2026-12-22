prelude
set_option autoImplicit false
set_option genCtorIdx false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
universe u v

unsafe axiom lcProof {α : Prop} : α
unsafe axiom lcAny : Type
unsafe axiom lcErased : Type
unsafe axiom lcVoid : Type

axiom Ax : Sort u → Sort (max 1 u)

inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

init_quot

set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit

structure PProd (α : Sort u) (β : Sort v) where
  fst : α
  snd : β

inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat

class OfNat (α : Type u) (_ : Nat) where
  ofNat : α

instance (n : Nat) : OfNat Nat n := OfNat.mk n

inductive List (α : Type u) where
  | nil : List α
  | cons (head : α) (tail : List α) : List α

structure Char where
  val : Nat

def Char.ofNat (n : Nat) : Char := Char.mk n

structure String where
  chars : List Char

def String.ofList (chars : List Char) : String := String.mk chars

structure Pair (α : Type u) (β : Type v) where
  fst : α
  snd : β

inductive Tree (α : Type u) where
  | node (value : α) (children : List (Tree α)) : Tree α

mutual
inductive Even : Nat → Prop where
  | zero : Even Nat.zero
  | step (n : Nat) (h : Odd n) : Even (Nat.succ n)
inductive Odd : Nat → Prop where
  | step (n : Nat) (h : Even n) : Odd (Nat.succ n)
end

abbrev Unary := Nat → Nat

def compose {α β : Type u} (f : α → β) (g : β → α) (a : α) : α := g (f a)

def twice (f : Unary) (n : Nat) : Nat :=
  let once := f n
  f once

def swap {α : Type u} {β : Type v} (p : Pair α β) : Pair β α := Pair.mk p.2 p.1

def big : Nat := 340282366920938463463374607431768211456

def text : String := "tab\t quote\" slash\\ line\n nul\x00 é 🎉"

theorem same {α : Sort u} (a : α) : Eq a a := Eq.refl a

theorem lifted {α : Sort u} (r : α → α → Prop) (a : α) : Eq (Quot.mk r a) (Quot.mk r a) :=
  same (Quot.mk r a)

opaque hidden : Nat := Nat.succ Nat.zero

unsafe def loop (n : Nat) : Nat := loop n

def «odd name».«with.dot» (_x : Nat) : Nat := _x
