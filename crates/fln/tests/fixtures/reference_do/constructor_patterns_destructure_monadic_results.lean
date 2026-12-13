prelude
import Init.Data.Repr

structure Pair where
  first : Nat
  second : Nat
-- Test body
def addPair (action : Id Pair) : Id Nat := do
  let Pair.mk a b ← action
  return (a + b)
def annotated (action : Id Pair) : Id Nat := do {
  let Pair.mk a b : Pair <- action;
  return (a * 10 + b)
}
theorem added : addPair (Pair.mk 20 22) = 42 := by rfl
theorem annotatedValue : annotated (Pair.mk 4 2) = 42 := by rfl
