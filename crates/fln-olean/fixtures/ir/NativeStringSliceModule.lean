module

prelude
public import Init.Data.String.Slice
public meta import Init.System.IO

public section

-- Keep the native comparator first class after both byte ranges have been
-- captured. Its two proof parameters must survive in the boxed closure.
@[noinline] def useMemcmpProofs {lhs rhs : String} {lstart rstart len : String.Pos.Raw}
    (f : (h1 : len.offsetBy lstart ≤ lhs.rawEndPos) →
      (h2 : len.offsetBy rstart ≤ rhs.rawEndPos) → Bool)
    (h1 : len.offsetBy lstart ≤ lhs.rawEndPos)
    (h2 : len.offsetBy rstart ≤ rhs.rawEndPos) : Nat :=
  (if f h1 h2 then 1 else 0) + (if f h1 h2 then 2 else 0)

@[noinline] def stringRangeCompare (lhs rhs : String) (lstart rstart len : Nat) : Nat :=
  let a : String.Pos.Raw := ⟨lstart⟩
  let b : String.Pos.Raw := ⟨rstart⟩
  let n : String.Pos.Raw := ⟨len⟩
  if h1 : n.offsetBy a ≤ lhs.rawEndPos then
    if h2 : n.offsetBy b ≤ rhs.rawEndPos then
      useMemcmpProofs (String.Slice.Pattern.Internal.memcmpStr lhs rhs a b n) h1 h2
    else 7
  else 7

-- Exercise the actual imported Init implementation, whose equality branch
-- calls memcmpStr with both erased bounds proofs.
@[noinline] def stringSliceEqual (lhs rhs : String) : Nat :=
  if String.Slice.beq lhs.toSlice rhs.toSlice then 1 else 0
