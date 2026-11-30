module

prelude
public import Init

public section

@[noinline] def nativeNameHashKey (component : Nat) : Lean.Name :=
  .num (.str .anonymous "scope\x00λ") component

@[noinline] def nativeNameHash (component : Nat) : Nat :=
  (nativeNameHashKey component).hash.toNat

@[noinline, nospecialize] def nativeNameHashUse
    (f : Lean.Name → UInt64) (value : Lean.Name) : Nat :=
  (f value).toNat

@[noinline] def nativeNameHashClosure (component : Nat) : Nat :=
  nativeNameHashUse Lean.Name.hash (nativeNameHashKey component)
