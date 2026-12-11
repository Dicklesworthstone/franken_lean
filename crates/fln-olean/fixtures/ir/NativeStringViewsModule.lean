module

prelude
public import Init.Data.String.Slice
public meta import Init.System.IO

public section

-- These noinline consumers keep every reviewed native operation first class.
-- Several consumers call the same captured view with different arguments.
@[noinline, nospecialize] def useRawString (f : Substring.Raw → String) (s : Substring.Raw) : Nat :=
  (f s).utf8ByteSize + s.str.utf8ByteSize

@[noinline, nospecialize] def useRawDrop (f : Nat → Substring.Raw) (n : Nat) : Nat :=
  (Substring.Raw.Internal.toString (f n)).utf8ByteSize +
  (Substring.Raw.Internal.toString (f (n + 1))).utf8ByteSize

@[noinline, nospecialize] def useRawChar (f : Substring.Raw → Char) (s : Substring.Raw) : Nat :=
  (f s).toNat + s.str.utf8ByteSize

@[noinline, nospecialize] def useRawExtract (f : String.Pos.Raw → String.Pos.Raw → Substring.Raw)
    (a b : String.Pos.Raw) : Nat :=
  (Substring.Raw.Internal.toString (f a b)).utf8ByteSize

@[noinline, nospecialize] def useRawBool (f : Substring.Raw → Bool) (s : Substring.Raw) : Nat :=
  (if f s then 1 else 0) + s.str.utf8ByteSize

@[noinline, nospecialize] def useRawGet (f : String.Pos.Raw → Char) (p : String.Pos.Raw) : Nat :=
  (f p).toNat + (f ⟨0⟩).toNat

@[noinline, nospecialize] def useRawPrev (f : String.Pos.Raw → String.Pos.Raw) (p : String.Pos.Raw) : Nat :=
  (f p).byteIdx + (f ⟨0⟩).byteIdx

@[noinline, nospecialize] def useSliceHash (f : String.Slice → UInt64) (s : String.Slice) : Nat :=
  (f s).toNat

@[noinline, nospecialize] def useSliceLess (f : (a b : String.Slice) → Decidable (a < b))
    (a b : String.Slice) : Nat :=
  if @decide (a < b) (f a b) then 1 else 0

@[noinline] def substringBoxedToString (s : String) (a b : Nat) : Nat :=
  useRawString Substring.Raw.Internal.toString ⟨s, ⟨a⟩, ⟨b⟩⟩

@[noinline] def substringBoxedDrop (s : String) (a b n : Nat) : Nat :=
  useRawDrop (Substring.Raw.Internal.drop ⟨s, ⟨a⟩, ⟨b⟩⟩) n

@[noinline] def substringBoxedFront (s : String) (a b : Nat) : Nat :=
  useRawChar Substring.Raw.Internal.front ⟨s, ⟨a⟩, ⟨b⟩⟩

@[noinline] def substringBoxedExtract (s : String) (a b first last : Nat) : Nat :=
  useRawExtract (Substring.Raw.Internal.extract ⟨s, ⟨a⟩, ⟨b⟩⟩) ⟨first⟩ ⟨last⟩

@[noinline] def substringBoxedEqual (s t : String) (a b : Nat) : Nat :=
  useRawBool (Substring.Raw.Internal.beq ⟨s, ⟨a⟩, ⟨b⟩⟩) ⟨t, ⟨0⟩, t.rawEndPos⟩

@[noinline] def substringBoxedEmpty (s : String) (a b : Nat) : Nat :=
  useRawBool Substring.Raw.Internal.isEmpty ⟨s, ⟨a⟩, ⟨b⟩⟩

@[noinline] def substringBoxedGet (s : String) (a b p : Nat) : Nat :=
  useRawGet (Substring.Raw.Internal.get ⟨s, ⟨a⟩, ⟨b⟩⟩) ⟨p⟩

@[noinline] def substringBoxedPrev (s : String) (a b p : Nat) : Nat :=
  useRawPrev (Substring.Raw.Internal.prev ⟨s, ⟨a⟩, ⟨b⟩⟩) ⟨p⟩

@[noinline] def sliceBoxedHash (s : String) : Nat :=
  useSliceHash String.Slice.hash s.toSlice

@[noinline] def sliceBoxedLess (s t : String) : Nat :=
  useSliceLess String.Slice.instDecidableLt s.toSlice t.toSlice
