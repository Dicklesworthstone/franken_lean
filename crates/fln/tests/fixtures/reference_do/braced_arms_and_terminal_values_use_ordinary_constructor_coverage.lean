prelude
import Init.Data.Repr

-- Test body
inductive Choice (A : Type) where
  | absent
  | found (value : A)
def choose (x : Choice Nat) : Id Nat := do
  match x with
  | .found n => { let m := n + 1; return m }
  | .absent => { let n <- (23 : Id Nat); return n }
theorem selected : choose (Choice.found 41) = 42 := by rfl
theorem absent : choose Choice.absent = 23 := by rfl
def termBranches (x : Bool) : Id Nat := do
  match x with
  | true => (17 : Id Nat)
  | false => (23 : Id Nat)
theorem termResult : termBranches false = 23 := by rfl
