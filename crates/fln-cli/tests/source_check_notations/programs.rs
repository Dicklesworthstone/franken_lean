//! Programs whose output is `Init`'s notations, inferred universes and unnamed locals: every
//! operator, bracket and binder form that `Init`'s `@[app_unexpander]`s and the builtin delaborators
//! print (`xs[i]`, `∅`, `a ∣ b`, `h ▸ x`, `5#8`, `do` blocks, ranges), alone and nested in one
//! another, so that precedences, partial applications and over-applications are covered too.
//!
//! Each expected text is the pinned `lean` v4.36.0's output on its program (2026-12-22).
#![forbid(unsafe_code)]

/// What the program prints, the program, and the pin's output.
pub const PROGRAMS: &[(&str, &str, &str)] = &[
    (
        "the notations of `Init`",
        r##"universe u v
variable (α β γ : Type) (p q : Prop) (a b c : Nat) (f g : Nat → Nat) (xs ys : List Nat) (as : Array Nat) (x y : Bool) (m : Type → Type) [Monad m] [Alternative m] (mx my : m Nat) (k k2 : Nat → m Nat) (i : Fin 3) (v : Vector Nat 3) (w w2 : BitVec 8) (o : Option Nat) (h : a = b) (s : String)
#check α ×' β
#check α ⊕ β
#check α ⊕' β
#check α ⊕ β × γ
#check (α ⊕ β) × γ
#check α → β ⊕ γ
#check α ⊕ (β → γ)
#check HEq a b
#check HEq a x
#check w ||| w2
#check w ^^^ w2
#check w &&& w2
#check w ||| w2 &&& w
#check (w ||| w2) &&& w
#check w <<< 3
#check w >>> 3
#check w <<< 3 <<< 2
#check w <<< (3 <<< 2)
#check a ∣ b
#check a ∣ b + 1
#check 2 * 3 ^ 4
#check (2 ^ 3) ^ 4
#check 2 ^ 3 ^ 4
#check 2 <<< 3 ^ 1
#check f <$> o
#check f <$> g <$> o
#check (f <$> xs, 1)
#check o <&> f
#check mx >>= k
#check mx >>= k >>= k2
#check mx >>= fun z => k z
#check mx >>= fun z => k z >>= k2
#check k =<< mx
#check k >=> k2
#check k <=< k2
#check (k >=> k2) a
#check mx <|> my
#check mx *> my
#check mx <* my
#check fun [Setoid α] (z t : α) => z ≈ t
#check xs ⊆ ys
#check fun [HasSSubset α] (z t : α) => z ⊂ t
#check fun [HasSubset α] (z t : α) => z ⊇ t
#check fun [HasSSubset α] (z t : α) => z ⊃ t
#check fun [Union α] (z t : α) => z ∪ t
#check fun [Inter α] (z t : α) => z ∩ t
#check fun [SDiff α] (z t : α) => z \ t
#check fun [Union α] [Inter α] (z t : α) => (z ∪ t) ∩ z
#check x ^^ y
#check (x ^^ y) && x
#check x && y || x
#check !x && y
#check xs <+: ys
#check xs <:+ ys
#check xs <:+: ys
#check (pure true : m Bool) <&&> pure false
#check (pure true : m Bool) <||> pure false
#check ~~~w
#check ~~~w &&& w
#check ~~~(w &&& w2)
#check fun [Inv α] (z : α) => z⁻¹
#check fun [Inv α] [Mul α] (z t : α) => (z * t)⁻¹ * z⁻¹
#check #[1, 2, 3]
#check (#[] : Array Nat)
#check #[a, b, c, a, b, c, a, b]
#check #[a, b, c, a, b, c, a, b, c]
#check #[#[a], #[]]
#check 5#8
#check (5#8, 1)
#check BitVec.ofNat 8 a
#check BitVec.ofNat a 5
#check w + 1#8
#check 0x1F#8
#check BitVec.ofNatLT a (sorry : a < 2 ^ 8)
#check (∅ : List Nat)
#check fun [EmptyCollection α] => (∅ : α)
#check (h ▸ rfl : b = a)
#check @Eq.rec Nat a (fun z _ => Nat) 1 b h
#check as[0]!
#check as[a]?
#check as[a]?.isSome
#check xs[a]?
#check xs[a]!
#check fun (h : a < as.size) => as[a]
#check fun (h : a < as.size) => as[a] + 1
#check fun (h : a < as.size) => f as[a]
#check v[i]
#check v[i] + v[0]
#check as[a + 1]!
#check (as.map f)[a]!
#check as[as[a]!]!
#check s.length + 1
#check ()
#check ((), 1)
#check fun (_ : Unit) => ()
#check #v[1, 2, 3]
#check (#v[] : Vector Nat 0)
#check fun [NatCast α] => (a : α)
#check (a : Int)
#check (a : Int) + 1
#check -(a : Int)
#check f ∘ g
#check (f ∘ g) a
#check f ∘ g ∘ f
#check (f ∘ g) ∘ f
#check fun (z : Nat) => f z ∣ a
#check fun [SMul Nat α] (z : α) => a • z
#check fun [SMul Nat α] (z : α) => a • b • z
#check a ≠ b ↔ ¬a = b
#check p ∧ q → p ∨ q
#check a ∈ xs
#check a ∉ xs
#check xs ++ ys ++ xs
#check xs ++ (ys ++ xs)
#check a :: xs ++ ys
#check (a :: xs) ++ ys
#check [a, b]
#check a :: b :: xs
#check if a = b then 1 else 2
#check if x then 1 else 2
#check if h : a = b then 1 else 2
#check @HAdd.hAdd Nat Nat Nat _ a
#check @Dvd.dvd Nat _ a
#check @GetElem?.getElem? (Array Nat) Nat Nat _ _ as
#check Sum α
#check @Sum.inl α β
#check (Sum.inl a : Nat ⊕ Nat)
#check bif x then a else b
#check (bif x then a else b) + 1
#check f (bif x then a else b)
#check (⟨1, 2⟩ : Nat ×' Nat)
#check (⟨1, 2, 3⟩ : Nat ×' Nat ×' Nat)
#check ((⟨1, 2⟩, 3) : (Nat ×' Nat) × Nat)
#check (⟨1, 2⟩ : MProd Nat Nat)
#check a...b
#check a...=b
#check a<...b
#check a<...=b
#check a...*
#check a<...*
#check (*...b : Std.Rio Nat)
#check (*...=b : Std.Ric Nat)
#check (*...* : Std.Rii Nat)
#check (a + 1)...(b * 2)
#check (a...b, 1)
#check [:a]
#check [1:a]
#check [1:a:2]
#check [:a:2]
#check ([:a], 1)
#check `foo
#check `foo.bar
#check `foo.bar.baz
#check Lean.Name.anonymous
#check Lean.Name.num `a 3
#check Lean.Name.str .anonymous s
#check do let z ← mx; k z
#check do let z ← mx; let t ← my; pure (z + t)
#check do let _ ← mx; my
#check do let z := 1; k z
#check do let z ← mx; let t := z + 1; k t
#check do let z ← mx; if z = 1 then k z else my
#check (do let z ← mx; k z, 1)
#check fun (q : m Unit) => do q; mx
#check fun (q : m Unit) => do q; q
#check fun (n : m Nat → Nat) => n (do let z ← mx; k z)
#check (do let z ← mx; k z) <|> my
#check mx <|> do let z ← mx; k z
#check mx <|> my <|> mx
#check (mx <|> my) *> mx
#check mx *> my <* mx
#check some a <|> none
#check (· + ·) <$> mx <*> my
#check a :: xs = ys
#check as[a]! + as[b]!
#check as[a]!.succ
#check (as.push a)[b]!
#check { x : Nat // x < a }
#check ∃ x : Nat, x ∣ a
#check ∀ x ∈ xs, x ∣ a
#check fun x : Nat => x ∣ a
#check Σ x : Nat, Fin x
#check (x : Nat) × Fin x
#check (x : Nat) ×' Fin x
#check as.size ∣ xs.length
#check (a ∣ b) = p
#check (a ∣ b) ↔ p
#check ¬a ∣ b
#check ¬(p ∧ q)
#check !(x && y)
#check -(1 : Int) + 2
#check (-1 : Int)
#check 2 ^ a * 3
#check (2 * a) ^ 3
#check a - b - c
#check a - (b - c)
#check a / b * c
#check a % b
#check a ≤ b ∧ b ≤ c
#check a < b ∨ b > c
#check x == y
#check x != y
#check (fun (z : Nat) => z) = f
#check f = fun z => z
#check f ∘ fun z => z
#check (f ∘ fun z => z) ∘ g
#check @Function.comp Nat Nat Nat f
#check @Function.comp Nat
#check @Append.append (List Nat) _
#check @List.cons Nat a
#check @Eq Nat a
#check @And p
#check And
#check Prod
#check @Prod.fst
#check @Bind.bind m _ Nat Nat mx
#check @OrElse.orElse
#check @EmptyCollection.emptyCollection
#check @Insert.insert
#check "a" ++ s
#check s ++ toString a
#check 'a'.toNat
#check (a, b).1
#check (a, b, c).2.1
#check let z := a; z ∣ b
#check have z := a; z + b
#check fun (e : α ⊕ β) => e
#check fun (e : α × β ⊕ γ) => e
#check Option (α ⊕ β)
#check List α ⊕ β
#check α ⊕ β → γ
#check @HEq
#check @Dvd.dvd
set_option pp.notation false in #check a ∣ b
set_option pp.notation false in #check as[a]!
set_option pp.notation false in #check bif x then a else b
set_option pp.explicit true in #check a ∣ b
set_option pp.explicit true in #check a + b
set_option pp.unicode.fun true in #check fun (z : Nat) => z ∣ a
set_option pp.all true in #check a ∣ b
#check mx >>= fun _ => my
#check do let _ ← mx; my
#check do let _ := a; my
#check fun (_ : Nat) => a
#check let _ := a; b
#check have _ := a; b
#check fun (q : m Unit) => do let _ ← q; mx
#check fun (q : m PUnit) => do let _ ← q; mx
#check (fun _ => a : Nat → Nat)
#check do let mut z := 0; z := z + 1; k z
#check fun (n : m Nat → Nat) => n (do let z ← mx; k z) + 1
#check fun (n : m Nat → Nat → Nat) => n (do let z ← mx; k z) a
#check fun (n : m Nat → Nat) => 1 + n (do let z ← mx; k z)
#check fun (n : m Nat → Nat) => f (n (do let z ← mx; k z))
"##,
        r##"α ×' β : Type
α ⊕ β : Type
α ⊕' β : Type
α ⊕ β × γ : Type
(α ⊕ β) × γ : Type
α → β ⊕ γ : Type
α ⊕ (β → γ) : Type
a ≍ b : Prop
a ≍ x : Prop
w ||| w2 : BitVec 8
w ^^^ w2 : BitVec 8
w &&& w2 : BitVec 8
w ||| w2 &&& w : BitVec 8
(w ||| w2) &&& w : BitVec 8
w <<< 3 : BitVec 8
w >>> 3 : BitVec 8
w <<< 3 <<< 2 : BitVec 8
w <<< (3 <<< 2) : BitVec 8
a ∣ b : Prop
a ∣ b + 1 : Prop
2 * 3 ^ 4 : Nat
(2 ^ 3) ^ 4 : Nat
2 ^ 3 ^ 4 : Nat
2 <<< 3 ^ 1 : Nat
f <$> o : Option Nat
f <$> g <$> o : Option Nat
(f <$> xs, 1) : List Nat × Nat
o <&> f : Option Nat
mx >>= k : m Nat
mx >>= k >>= k2 : m Nat
do
  let z ← mx
  k z : m Nat
mx >>= fun z => k z >>= k2 : m Nat
k =<< mx : m Nat
k >=> k2 : Nat → m Nat
k <=< k2 : Nat → m Nat
(k >=> k2) a : m Nat
mx <|> my : m Nat
mx *> my : m Nat
mx <* my : m Nat
fun [Setoid α] z t => z ≈ t : [Setoid α] → α → α → Prop
xs ⊆ ys : Prop
fun [HasSSubset α] z t => z ⊂ t : [HasSSubset α] → α → α → Prop
fun [HasSubset α] z t => z ⊇ t : [HasSubset α] → α → α → Prop
fun [HasSSubset α] z t => z ⊃ t : [HasSSubset α] → α → α → Prop
fun [Union α] z t => z ∪ t : [Union α] → α → α → α
fun [Inter α] z t => z ∩ t : [Inter α] → α → α → α
fun [SDiff α] z t => z \ t : [SDiff α] → α → α → α
fun [Union α] [Inter α] z t => (z ∪ t) ∩ z : [Union α] → [Inter α] → α → α → α
x ^^ y : Bool
(x ^^ y) && x : Bool
x && y || x : Bool
!x && y : Bool
xs <+: ys : Prop
xs <:+ ys : Prop
xs <:+: ys : Prop
pure true <&&> pure false : m Bool
pure true <||> pure false : m Bool
~~~w : BitVec 8
~~~w &&& w : BitVec 8
~~~(w &&& w2) : BitVec 8
fun [Inv α] z => z⁻¹ : [Inv α] → α → α
fun [Inv α] [Mul α] z t => (z * t)⁻¹ * z⁻¹ : [Inv α] → [Mul α] → α → α → α
#[1, 2, 3] : Array Nat
#[] : Array Nat
#[a, b, c, a, b, c, a, b] : Array Nat
#[a, b, c, a, b, c, a, b, c] : Array Nat
#[#[a], #[]] : Array (Array Nat)
5#8 : BitVec 8
(5#8, 1) : BitVec 8 × Nat
BitVec.ofNat 8 a : BitVec 8
5#a : BitVec a
w + 1#8 : BitVec 8
31#8 : BitVec 8
a#'⋯ : BitVec 8
∅ : List Nat
fun [EmptyCollection α] => ∅ : [EmptyCollection α] → α
h ▸ rfl : b = a
h ▸ 1 : Nat
Notations.lean:80:26: warning: Variable name `z` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _z

Note: This linter can be disabled with `set_option linter.unusedVariables false`
as[0]! : Nat
as[a]? : Option Nat
as[a]?.isSome : Bool
xs[a]? : Option Nat
xs[a]! : Nat
fun h => as[a] : a < as.size → Nat
fun h => as[a] + 1 : a < as.size → Nat
fun h => f as[a] : a < as.size → Nat
v[i] : Nat
v[i] + v[0] : Nat
as[a + 1]! : Nat
(Array.map f as)[a]! : Nat
as[as[a]!]! : Nat
s.length + 1 : Nat
() : Unit
((), 1) : Unit × Nat
fun x => () : Unit → Unit
#v[1, 2, 3] : Vector Nat 3
#v[] : Vector Nat 0
fun [NatCast α] => ↑a : [NatCast α] → α
↑a : Int
↑a + 1 : Int
-↑a : Int
f ∘ g : Nat → Nat
(f ∘ g) a : Nat
f ∘ g ∘ f : Nat → Nat
(f ∘ g) ∘ f : Nat → Nat
fun z => f z ∣ a : Nat → Prop
fun [SMul Nat α] z => a • z : [SMul Nat α] → α → α
fun [SMul Nat α] z => a • b • z : [SMul Nat α] → α → α
a ≠ b ↔ ¬a = b : Prop
p ∧ q → p ∨ q : Prop
a ∈ xs : Prop
¬a ∈ xs : Prop
xs ++ ys ++ xs : List Nat
xs ++ (ys ++ xs) : List Nat
a :: xs ++ ys : List Nat
a :: xs ++ ys : List Nat
[a, b] : List Nat
a :: b :: xs : List Nat
if a = b then 1 else 2 : Nat
if x = true then 1 else 2 : Nat
if h : a = b then 1 else 2 : Nat
Notations.lean:123:10: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
HAdd.hAdd a : Nat → Nat
Dvd.dvd a : Nat → Prop
getElem? as : Nat → Option Nat
Sum α : Type u_1 → Type u_1
Sum.inl : α → α ⊕ β
Sum.inl a : Nat ⊕ Nat
bif x then a else b : Nat
(bif x then a else b) + 1 : Nat
f (bif x then a else b) : Nat
⟨1, 2⟩ : Nat ×' Nat
⟨1, 2, 3⟩ : Nat ×' Nat ×' Nat
(⟨1, 2⟩, 3) : (Nat ×' Nat) × Nat
⟨1, 2⟩ : MProd Nat Nat
a...b : Std.Rco Nat
a...=b : Std.Rcc Nat
a<...b : Std.Roo Nat
a<...=b : Std.Roc Nat
a...* : Std.Rci Nat
a<...* : Std.Roi Nat
*...b : Std.Rio Nat
*...=b : Std.Ric Nat
*...* : Std.Rii Nat
a + 1...b * 2 : Std.Rco Nat
(a...b, 1) : Std.Rco Nat × Nat
[:a] : Std.Legacy.Range
[1:a] : Std.Legacy.Range
[1:a:2] : Std.Legacy.Range
[:a:2] : Std.Legacy.Range
([:a], 1) : Std.Legacy.Range × Nat
`foo : Lean.Name
`foo.bar : Lean.Name
`foo.bar.baz : Lean.Name
Lean.Name.anonymous : Lean.Name
`a.3 : Lean.Name
Lean.Name.anonymous.str s : Lean.Name
do
  let z ← mx
  k z : m Nat
do
  let z ← mx
  let t ← my
  pure (z + t) : m Nat
do
  let _ ← mx
  my : m Nat
let z := 1;
k z : m Nat
do
  let z ← mx
  let t : Nat := z + 1
  k t : m Nat
do
  let z ← mx
  if z = 1 then k z else my : m Nat
(do
  let z ← mx
  k z, 1) : m Nat × Nat
fun q => do
  q
  mx : m Unit → m Nat
fun q => do
  q
  q : m Unit → m Unit
fun n =>
  n do
    let z ← mx
    k z : (m Nat → Nat) → Nat
(do
    let z ← mx
    k z) <|>
  my : m Nat
mx <|> do
  let z ← mx
  k z : m Nat
mx <|> my <|> mx : m Nat
(mx <|> my) *> mx : m Nat
mx *> my <* mx : m Nat
some a <|> none : Option Nat
(fun x1 x2 => x1 + x2) <$> mx <*> my : m Nat
a :: xs = ys : Prop
as[a]! + as[b]! : Nat
as[a]!.succ : Nat
(as.push a)[b]! : Nat
{ x // x < a } : Type
∃ x, x ∣ a : Prop
∀ (x : Nat), x ∈ xs → x ∣ a : Prop
fun x => x ∣ a : Nat → Prop
(x : Nat) × Fin x : Type
(x : Nat) × Fin x : Type
(x : Nat) ×' Fin x : Type
as.size ∣ xs.length : Prop
(a ∣ b) = p : Prop
a ∣ b ↔ p : Prop
¬a ∣ b : Prop
¬(p ∧ q) : Prop
!(x && y) : Bool
-1 + 2 : Int
-1 : Int
2 ^ a * 3 : Nat
(2 * a) ^ 3 : Nat
a - b - c : Nat
a - (b - c) : Nat
a / b * c : Nat
a % b : Nat
a ≤ b ∧ b ≤ c : Prop
a < b ∨ b > c : Prop
x == y : Bool
x != y : Bool
(fun z => z) = f : Prop
f = fun z => z : Prop
f ∘ fun z => z : Nat → Nat
(f ∘ fun z => z) ∘ g : Nat → Nat
Function.comp f : (Nat → Nat) → Nat → Nat
@Function.comp Nat : {β : Sort u_1} → {δ : Sort u_2} → (β → δ) → (Nat → β) → Nat → δ
Append.append : List Nat → List Nat → List Nat
List.cons a : List Nat → List Nat
Eq a : Nat → Prop
And p : Prop → Prop
And (a b : Prop) : Prop
Prod.{u, v} (α : Type u) (β : Type v) : Type (max u v)
@Prod.fst : {α : Type u_1} → {β : Type u_2} → α × β → α
bind mx : (Nat → m Nat) → m Nat
@OrElse.orElse : {α : Type u_1} → [self : OrElse α] → α → (Unit → α) → α
@EmptyCollection.emptyCollection : {α : Type u_1} → [self : EmptyCollection α] → α
@insert : {α : outParam (Type u_1)} → {γ : Type u_2} → [self : Insert α γ] → α → γ → γ
"a" ++ s : String
s ++ toString a : String
'a'.toNat : Nat
(a, b).fst : Nat
(a, b, c).snd.fst : Nat
let z := a;
z ∣ b : Prop
have z := a;
z + b : Nat
fun e => e : α ⊕ β → α ⊕ β
fun e => e : α × β ⊕ γ → α × β ⊕ γ
Option (α ⊕ β) : Type
List α ⊕ β : Type
α ⊕ β → γ : Type
@HEq : {α : Sort u_1} → α → {β : Sort u_1} → β → Prop
@Dvd.dvd : {α : Type u_1} → [self : Dvd α] → α → α → Prop
Dvd.dvd a b : Prop
getElem! as a : Nat
cond x a b : Nat
@Dvd.dvd Nat Nat.instDvd a b : Prop
@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a b : Nat
fun z ↦ z ∣ a : Nat → Prop
@Dvd.dvd.{0} Nat Nat.instDvd a b : Prop
do
  let _ ← mx
  my : m Nat
do
  let _ ← mx
  my : m Nat
let x := a;
my : m Nat
fun x => a : Nat → Nat
let x := a;
b : Nat
have x := a;
b : Nat
fun q => do
  q
  mx : m Unit → m Nat
fun q => do
  q
  mx : m PUnit → m Nat
fun x => a : Nat → Nat
let z := 0;
let z := z + 1;
k z : m Nat
fun n =>
  (n do
      let z ← mx
      k z) +
    1 : (m Nat → Nat) → Nat
fun n =>
  n
    (do
      let z ← mx
      k z)
    a : (m Nat → Nat → Nat) → Nat
fun n =>
  1 +
    n do
      let z ← mx
      k z : (m Nat → Nat) → Nat
fun n =>
  f
    (n do
      let z ← mx
      k z) : (m Nat → Nat) → Nat
"##,
    ),
    (
        "the universe of an arrow's type",
        r##"universe u v w
def X1 (α : Type u) (β : Sort v) := (x : α) → (y : β) → α
def X2 (α : Type u) (β : Sort v) := α → β
def X3 (α : Sort u) (β : Prop) := α → β
def X4 (α : Type u) (β : Type v) := α → β → α × β
def X5 (α : Type u) (β : Type v) := (α → β) × (β → α)
def X6 := fun (α : Type u) (β : Sort v) => (x : α) → (y : β) → α
def X7 (α : Type u) (β : Sort v) := let T := (x : α) → (y : β) → α; T
structure X8 (α : Type u) (β : Sort v) where
  f : (x : α) → (y : β) → α
abbrev X9 (α : Type) (f : α → Type) := (x : α) → f x
def X10 (α : Sort (max u v)) (β : Sort w) := α → β → α
#check @X1
#check @X2
#check @X3
#check @X4
#check @X5
#check @X6
#check @X7
#check @X8
#check @X9
#check @X10
#check fun (α : Type u) (β : Sort v) => (x : α) → (y : β) → α
#check fun (α : Type u) (β : Sort v) => id ((x : α) → (y : β) → α)
#check fun (α : Type u) (β : Sort v) => (α → β → α, 1)
#check fun (α : Type u) (β : Type v) => (α × β, 1)
example (α : Type u) (β : Sort v) : True := by
  have h := (α → β → α)
  let k := (α → β → α, α → β)
  trace_state
  trivial
"##,
        r##"Notations.lean:12:0: warning: `X10`: universes `u`, `v` only occur together. This usually means there is a `max` expression in the type where none of these universes appear on their own.

Note: This linter can be disabled with `set_option linter.checkUnivs false`
X1 : Type u_1 → Sort u_2 → Sort (max (u_1 + 1) u_2)
X2 : Type u_1 → Sort u_2 → Sort (imax (u_1 + 1) u_2)
X3 : Sort u_1 → Prop → Prop
X4 : Type u_1 → Type u_2 → Type (max u_1 u_2)
X5 : Type u_1 → Type u_2 → Type (max u_1 u_2)
X6 : Type u_1 → Sort u_2 → Sort (max (u_1 + 1) u_2)
X7 : Type u_1 → Sort u_2 → Sort (max (u_1 + 1) u_2)
X8 : Type u_1 → Sort u_2 → Sort (max (u_1 + 1) u_2)
X9 : (α : Type) → (α → Type) → Type
X10 : Sort (max u_1 u_2) → Sort u_3 → Sort (imax (max u_1 u_2) u_3 (max u_1 u_2))
fun α β => α → β → α : Type u → Sort v → Sort (max (u + 1) v)
fun α β => id (α → β → α) : Type u → Sort v → Sort (max (u + 1) v)
fun α β => (α → β → α, 1) : Type u → Sort v → Sort (max (u + 1) v) × Nat
fun α β => (α × β, 1) : Type u → Type v → Type (max u v) × Nat
α : Type u
β : Sort v
h : Sort (max (u + 1) v)
k : Sort (max (u + 1) v) × Sort (imax (u + 1) v) := (α → β → α, α → β)
⊢ True
"##,
    ),
    (
        "written and inferred sorts",
        r##"universe u v
def T (α : Type u) (β : Type v) : Type (max u v) := α × β
#check @T
#check T
inductive E4 (α : Type u) (β : Type v) : Type (max u v) where | mk (x : α) (y : β)
#check @E4
#print E4
inductive I4 (α : Type u) (β : Type v) : Type _ where | mk (x : α) (y : β)
#check @I4
#check I4
#print I4
inductive K10 (p : Sort (max u v)) : Type (max u v) where | mk (x : p)
set_option pp.universes true
#check @K10
#check @T
#check @E4
#check @I4
#check @Prod
"##,
        r##"T : Type u_1 → Type u_2 → Type (max u_1 u_2)
T.{u, v} (α : Type u) (β : Type v) : Type (max u v)
E4 : Type u_1 → Type u_2 → Type (max u_1 u_2)
inductive E4.{u, v} : Type u → Type v → Type (max u v)
number of parameters: 2
constructors:
E4.mk : {α : Type u} → {β : Type v} → α → β → E4 α β
I4 : Type u_1 → Type u_2 → Type (max u_1 u_2)
I4.{u, v} (α : Type u) (β : Type v) : Type (max u v)
inductive I4.{u, v} : Type u → Type v → Type (max u v)
number of parameters: 2
constructors:
I4.mk : {α : Type u} → {β : Type v} → α → β → I4 α β
Notations.lean:12:0: warning: `K10`: universes `u`, `v` only occur together. This usually means there is a `max` expression in the type where none of these universes appear on their own.

Note: This linter can be disabled with `set_option linter.checkUnivs false`
Notations.lean:12:0: warning: `K10.mk`: universes `u`, `v` only occur together. This usually means there is a `max` expression in the type where none of these universes appear on their own.

Note: This linter can be disabled with `set_option linter.checkUnivs false`
K10.{u_1, u_2} : Sort (max u_1 u_2) → Type (max u_1 u_2)
T.{u_1, u_2} : Type u_1 → Type u_2 → Type (max u_1 u_2)
E4.{u_1, u_2} : Type u_1 → Type u_2 → Type (max u_1 u_2)
I4.{u_1, u_2} : Type u_1 → Type u_2 → Type (max u_1 u_2)
Prod.{u_1, u_2} : Type u_1 → Type u_2 → Type (max u_1 u_2)
"##,
    ),
    (
        "a constant's universes at the final levels",
        r##"universe v
variable (α : Type)
#check Sum α
#check Sum.{0,v} α
#check Sum.{0} α
#check Prod α
#check (Sum α : Type v → _)
def g := Sum.{0,v} α
#check g
#check @Sum.{0,v}
def h : Type → Type v → Type v := Sum.{0,v}
example : True := by
  have h := Sum.{0,v} α
  have k := @Sum.{0,v}
  trace_state
  trivial
"##,
        r##"Sum α : Type u_1 → Type u_1
Sum α : Type v → Type v
Sum α : Type u_1 → Type u_1
Prod α : Type u_1 → Type u_1
Sum α : Type v → Type v
g.{v} (α : Type) (β : Type v) : Type v
Sum : Type → Type v → Type v
α : Type
h : Type v → Type v
k : Type → Type v → Type v
⊢ True
"##,
    ),
    (
        "`let _` and `have _`",
        r##"theorem t1 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  have _ := hp
  constructor
  · assumption
  · have _ : q := hq
    assumption
theorem t2 (n : Nat) (h : 0 < n) : n ≠ 0 := by
  have _ := h
  trace_state
  omega
theorem t3 (n : Nat) (h : 0 < n) : n ≠ 0 := by
  let _ := n
  trace_state
  omega
theorem t4 (n : Nat) (h : 0 < n) : n ≠ 0 := by
  have _ : 0 < n := by exact h
  omega
theorem t5 (n : Nat) (h : 0 < n) : 0 < n :=
  have _ := h
  h
theorem t6 (n : Nat) (h : 0 < n) : 0 < n :=
  have _ : 0 < n := h
  by assumption
theorem t7 (n : Nat) (h : 0 < n) : 0 < n := by
  replace _ := h
  assumption
theorem t8 (n : Nat) (h : ∃ m, n = m + 1) : 0 < n := by
  have ⟨_, _⟩ := h
  omega
theorem t9 (n : Nat) (h : ∃ m, n = m + 1) : 0 < n := by
  obtain ⟨_, _⟩ := h
  trace_state
  omega
def d1 (n : Nat) : Nat := let _ := n; let _ : Nat := 3; n
#print d1
def d2 (α : Type) (f : α → α → Bool) (a : α) : Bool :=
  let _ : BEq α := ⟨f⟩
  a == a
#print d2
def d3 (α : Type) (f : α → α → Bool) (a : α) : Bool :=
  letI _ : BEq α := ⟨f⟩
  a == a
#print d3
def d4 (α : Type) (f : α → α → Bool) (a : α) : Bool :=
  have _ : BEq α := ⟨f⟩
  a == a
#print d4
def d5 : IO Unit := do
  let _ ← pure 1
  let _ := 2
  let _ : Nat ← pure 3
  let _ : Nat := 4
  have _ := 5
  IO.println "x"
#print d5
#eval d5
def d6 : Option Nat := do
  let (a, _) ← some (1, 2)
  let _ ← some a
  return a
#eval d6
instance (priority := low) d7 {α : Type} [Ord α] : LT α := let _ := @ltOfOrd α; inferInstance
example (n : Nat) (h : 0 < n) : 0 < n := by
  have := h
  have _ (k : Nat) : k = k := rfl
  assumption
example (n : Nat) (h : 0 < n) : 0 < n := by
  have' _ := h
  assumption
"##,
        r##"n : Nat
h x✝ : 0 < n
⊢ n ≠ 0
n : Nat
h : 0 < n
x✝ : Nat := n
⊢ n ≠ 0
n w✝ : Nat
h✝ : n = w✝ + 1
⊢ 0 < n
def d1 : Nat → Nat :=
fun n =>
  have x := n;
  have x := 3;
  n
def d2 : (α : Type) → (α → α → Bool) → α → Bool :=
fun α f a =>
  have x := { beq := f };
  a == a
def d3 : (α : Type) → (α → α → Bool) → α → Bool :=
fun α f a => a == a
def d4 : (α : Type) → (α → α → Bool) → α → Bool :=
fun α f a =>
  have x := { beq := f };
  a == a
def d5 : IO Unit :=
do
  let _ ← pure 1
  have x : Nat := 2
  let _ ← pure 3
  have x : Nat := 4
  have x : Nat := 5
  IO.println "x"
x
some 1
"##,
    ),
];
