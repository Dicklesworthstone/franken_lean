prelude
import Init.Data.Repr

inductive Choice (A : Type) where
  | missing
  | found (value : A)
-- Test body
def choose (item : Choice Nat) : Id Nat := do
  if let Choice.found x := item then
    return x
  return 9
theorem found : choose (Choice.found 7) = 7 := by rfl
theorem missing : choose Choice.missing = 9 := by rfl
def nested (item : Choice (Choice Nat)) : Id Nat := do
  if let Choice.found (Choice.found x) := item then return x
  return 9
theorem nestedFound : nested (Choice.found (Choice.found 42)) = 42 := by rfl
theorem nestedMissing : nested (Choice.found Choice.missing) = 9 := by rfl
theorem outerMissing : nested Choice.missing = 9 := by rfl
