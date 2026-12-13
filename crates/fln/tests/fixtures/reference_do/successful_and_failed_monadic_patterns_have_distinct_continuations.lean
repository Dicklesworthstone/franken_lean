prelude
import Init.Data.Repr

inductive Maybe (A : Type) where
  | none
  | some (value : A)
-- Test body
def unwrap (action : Id (Maybe Nat)) : Id Nat := do
  let Maybe.some x ← action | return 0
  return (x + 1)
theorem found : unwrap (Maybe.some 41) = 42 := by rfl
theorem absent : unwrap Maybe.none = 0 := by rfl
