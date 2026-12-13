prelude
import Init.Data.Repr

-- Test body
structure Package where
  domain : Type
  value : domain
  tag : Nat
def unpackPackage (p : Package) : Id Nat := do
  let (Package.mk A value tag) := p
  let _ : A := value
  return tag
theorem packageValue : unpackPackage (Package.mk Nat 7 42) = 42 := by rfl
