//! The pin's pretty-printer options (`set_option pp.… in`), through the installed drop-in
//! `lean`. The options are the ones the pin's delaborator reads (`getPP*`, vendored
//! `Lean/PrettyPrinter/Delaborator/Options.lean`), with the defaults `pp.all` gives them, and
//! each holds only in its command's scope. An option combination the printer does not
//! reproduce is refused, typed, rather than printed another way.
//!
//! Earlier examples record Lean v4.32.0. The one-line, Unicode, universal binder and raw
//! examples use v4.36.0. Each program is compared with the pinned binary when present.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

/// `pp.explicit`, `pp.universes`, `pp.notation`, `pp.coercions`, `pp.natLit`,
/// `pp.numericTypes`, `pp.proofs` and `pp.beta`, each in a `set_option … in` scope.
const EXPLICIT: &str = r##"prelude
import Init.Core
set_option linter.unusedVariables false
variable (n k : Nat) (p q : Prop)
set_option pp.explicit true in
#check n + k
set_option pp.explicit true in
#check (2 : Nat)
set_option pp.explicit true in
#check fun (x : Nat) => x + 1
set_option pp.explicit true in
#check p ∧ ¬q
set_option pp.explicit true in
#check Nat.succ n
set_option pp.explicit true in
#check @id
set_option pp.universes true in
#check n = k
set_option pp.universes true in
#check p ↔ q
set_option pp.universes true in
#check Nat.succ n
set_option pp.universes true in
#check (2 : Nat)
set_option pp.universes true in
#check @Nat.rec
set_option pp.universes true in
set_option pp.explicit true in
#check Nat.succ n
set_option pp.notation false in
#check n + k
set_option pp.notation false in
#check p ∧ ¬q
set_option pp.notation false in
#check ∀ x : Nat, x = x
set_option pp.notation false in
#check (2 : Nat)
set_option pp.coercions false in
#check (2 : Nat) + n
set_option pp.natLit true in
#check nat_lit 2
set_option pp.natLit true in
#check 2
set_option pp.numericTypes true in
#check 2 + 1 = 3
set_option pp.proofs true in
#check (⟨Nat.le_refl 0, Nat.le_refl 1⟩ : 0 ≤ 0 ∧ 1 ≤ 1)
#check (⟨Nat.le_refl 0, Nat.le_refl 1⟩ : 0 ≤ 0 ∧ 1 ≤ 1)
set_option pp.proofs false in
#check (⟨Nat.le_refl 0, Nat.le_refl 1⟩ : 0 ≤ 0 ∧ 1 ≤ 1)
set_option pp.beta true in
#check (fun x => x) Nat
"##;

/// The pinned `lean` v4.32.0's output for [`EXPLICIT`] (2026-10-25).
const EXPLICIT_EXPECTED: &str = r##"@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n k : Nat
@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)) : Nat
fun x =>
  @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) : Nat → Nat
And p (Not q) : Prop
n.succ : Nat
@id : {α : Sort u_1} → α → α
Eq.{1} n k : Prop
p ↔ q : Prop
n.succ : Nat
2 : Nat
@Nat.rec.{u_1} : {motive : Nat → Sort u_1} →
  motive Nat.zero → ((n : Nat) → motive n → motive n.succ) → (t : Nat) → motive t
n.succ : Nat
HAdd.hAdd n k : Nat
And p (Not q) : Prop
∀ (x : Nat), Eq x x : Prop
2 : Nat
OfNat.ofNat 2 + n : Nat
nat_lit 2 : Nat
2 : Nat
(2 : Nat) + (1 : Nat) = (3 : Nat) : Prop
⟨Nat.le_refl 0, Nat.le_refl 1⟩ : 0 ≤ 0 ∧ 1 ≤ 1
⟨Nat.le_refl 0, Nat.le_refl 1⟩ : 0 ≤ 0 ∧ 1 ≤ 1
⋯ : 0 ≤ 0 ∧ 1 ≤ 1
Nat : Type
"##;

/// `pp.all` and the options it implies (`pp.funBinderTypes`, `pp.letVarTypes`,
/// `pp.piBinderNames`, `pp.fullNames`, `pp.structureInstanceTypes`, …), each one alone, and
/// `pp.foralls`, over terms, signatures, structure instances and `#print`.
const ALL: &str = r##"prelude
import Init.Core
set_option linter.unusedVariables false
variable (n k : Nat)
set_option pp.all true in
#check n + k
set_option pp.all true in
#check fun {α : Type} [inst : Inhabited α] (x : α) => (default : α)
set_option pp.all true in
#check ∀ {α : Type} (x y : α), x = y
set_option pp.all true in
#check (n : Nat) → Fin n → Nat
set_option pp.all true in
#check let x := 1; x + x
set_option pp.all true in
#check "abc"
set_option pp.all true in
#check 'a'
set_option pp.all true in
#check Nat.succ
set_option pp.all true in
#check @Nat.rec
set_option pp.funBinderTypes true in
#check fun {α : Type} (x y : α) => x
set_option pp.funBinderTypes true in
#check fun (a b : Nat) (c : Nat) => a + b + c
set_option pp.letVarTypes true in
#check let x := 1; x + x
set_option pp.piBinderNames true in
#check @Nat.rec
set_option pp.piBinderNames true in
#check Nat → Type
set_option pp.piBinderNames true in
set_option pp.piBinderNames.hygienic true in
#check Nat → Type
set_option pp.foralls false in
#check ∀ (i : Nat), i = i
set_option pp.foralls false in
#check (i : Nat) → True
structure Foo where
  x : Nat
  b : Bool
set_option pp.all true in
#check { x := 10, b := true : Foo }
set_option pp.all true in
set_option pp.universes false in
set_option pp.explicit false in
set_option pp.structureInstances true in
#check { x := 10, b := true : Foo }
set_option pp.fieldNotation false in
#check fun (f : Foo) => f.x
class A (α : Type) where
  one : α
class B (α : Type) extends A α where
  two : α
class C (α : Type) extends A α where
  three : α
class D (α : Type) extends B α, C α
set_option pp.all true in
#print D.toB
set_option pp.all true in
#print D.toC
set_option pp.all true in
def foo [D α] : A α := inferInstance
set_option pp.all true in
#print foo
"##;

/// The pinned `lean` v4.32.0's output for [`ALL`] (2026-10-25).
const ALL_EXPECTED: &str = r##"@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n k : Nat
fun {α : Type} [inst : Inhabited.{1} α] (x : α) =>
  @Inhabited.default.{1} α inst : {α : Type} → [inst : Inhabited.{1} α] → (x : α) → α
∀ {α : Type} (x y : α), @Eq.{1} α x y : Prop
(n : Nat) → Fin n → Nat : Type
let x : Nat := @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1));
@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) x x : Nat
"abc" : String
'a' : Char
Nat.succ (n : Nat) : Nat
@Nat.rec.{u_1} : {motive : (t : Nat) → Sort u_1} →
  (zero : motive Nat.zero) → (succ : (n : Nat) → (n_ih : motive n) → motive (Nat.succ n)) → (t : Nat) → motive t
fun {α : Type} (x y : α) => x : {α : Type} → α → α → α
fun (a b c : Nat) => a + b + c : Nat → Nat → Nat → Nat
let x : Nat := 1;
x + x : Nat
@Nat.rec : {motive : (t : Nat) → Sort u_1} →
  (zero : motive Nat.zero) → (succ : (n : Nat) → (n_ih : motive n) → motive n.succ) → (t : Nat) → motive t
Nat → Type : Type 1
(a : Nat) → Type : Type 1
(i : Nat) → i = i : Prop
Nat → True : Prop
Foo.mk (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) Bool.true : Foo
{ x := OfNat.ofNat 10, b := Bool.true : Foo } : Foo
fun f => Foo.x f : Foo → Nat
@[instance_reducible] def D.toB : {α : Type} → [self : D α] → B α :=
fun (α : Type) [self : D α] => self.1
@[instance_reducible] def D.toC : {α : Type} → [self : D α] → C α :=
fun (α : Type) (self : D α) => @C.mk α (@B.toA α (@D.toB α self)) (@D.three α self)
All.lean:64:0: warning: Definition `foo` of class type is semireducible. Most type class instances should be instance-reducible, so consider marking this
definition with `@[instance_reducible]`. If it is intentionally semireducible, this warning can be disabled with `set_option warn.classDefReducibility false`.
def foo : {α : Type} → [D α] → A α :=
fun {α : Type} [inst : D α] => @inferInstance.{1} (A α) (@C.toA α (@D.toC α inst))
"##;

/// Instance arguments in explicit mode under `pp.instances` and `pp.instanceTypes`, with
/// `pp.all` on for the file (the upstream `PPInstances` test, reduced).
const INSTANCES: &str = r##"prelude
import Init.Core
set_option linter.unusedVariables false
class Semiring (α : Type) where add : α → α → α
class Ring (α : Type) where add : α → α → α
class AddCommMonoid (α : Type) where
class Module (α β : Type) [Semiring α] [AddCommMonoid β] where
class SemiNormedGroup (α : Type) where
instance SemiNormedGroup.toAddCommMonoid [SemiNormedGroup α] : AddCommMonoid α := {}
instance Ring.toSemiring [instR : Ring α] : Semiring α := { add := instR.add }
opaque R : Type := Unit
opaque foo (a b : R) : R := a
instance R.Ring : Ring R := { add := foo }
variable {E : Type} [instSNG : SemiNormedGroup E]
set_option pp.all true
set_option pp.instances false in
set_option pp.instanceTypes false in
#check Module R E
set_option pp.instances false in
set_option pp.instanceTypes true in
#check Module R E
set_option pp.instances true in
set_option pp.instanceTypes true in
#check Module R E
"##;

/// The pinned `lean` v4.32.0's output for [`INSTANCES`] (2026-10-25).
const INSTANCES_EXPECTED: &str = r##"@Module R E _ _ : Type
@Module R E (_ : Semiring R) (_ : AddCommMonoid E) : Type
@Module R E (@Ring.toSemiring R (R.Ring : Ring R) : Semiring R)
  (@SemiNormedGroup.toAddCommMonoid E (instSNG : SemiNormedGroup E) : AddCommMonoid E) : Type
"##;

/// Coercions, negative numerals, `∃` and subtypes under `pp.coercions`,
/// `pp.coercions.types`, `pp.universes`, `pp.notation`, `pp.explicit`, `pp.numericTypes` and
/// `pp.funBinderTypes`.
const COERCIONS: &str = r##"prelude
import Init.Data.Int.Basic
import Init.NotationExtra
set_option linter.unusedVariables false
variable (n k : Nat) (i : Int)
set_option pp.all true in
#check (n + k : Int)
set_option pp.coercions false in
#check (n : Int) + 1
set_option pp.coercions.types true in
#check (n : Int) + 1
set_option pp.coercions false in
#check (-2 : Int)
set_option pp.universes true in
#check (-2 : Int)
set_option pp.universes true in
#check -i
set_option pp.notation false in
#check -i
set_option pp.explicit true in
#check (n : Int)
set_option pp.coercions false in
set_option pp.explicit true in
#check (1 : Int) + 3 ^ 2
set_option pp.numericTypes true in
#check (-2 : Int)
set_option pp.all true in
#check (n : Int) = i
set_option pp.funBinderTypes true in
#check ∃ x, x = n
#check ∃ x y : Nat, x = y
set_option pp.funBinderTypes true in
#check ∃ x y : Nat, x = y
set_option pp.funBinderTypes true in
#check { x : Nat // x < 10 }
#check { x : Nat // x < 10 }
set_option pp.notation false in
#check { x : Nat // x < 10 }
"##;

/// The pinned `lean` v4.32.0's output for [`COERCIONS`] (2026-10-25).
const COERCIONS_EXPECTED: &str = r##"@HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd) (@Nat.cast.{0} Int instNatCastInt n)
  (@Nat.cast.{0} Int instNatCastInt k) : Int
n.cast + OfNat.ofNat 1 : Int
(↑n : Int) + 1 : Int
-OfNat.ofNat 2 : Int
-2 : Int
Neg.neg.{0} i : Int
Neg.neg i : Int
@Nat.cast Int instNatCastInt n : Int
@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
  (@HPow.hPow Int Nat Int (@instHPow Int Nat (@instPowNat Int Int.instNatPow))
    (@OfNat.ofNat Int (nat_lit 3) (@instOfNat (nat_lit 3)))
    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) : Int
(-2 : Int) : Int
@Eq.{1} Int (@Nat.cast.{0} Int instNatCastInt n) i : Prop
∃ (x : Nat), x = n : Prop
∃ x y, x = y : Prop
∃ (x : Nat), ∃ (y : Nat), x = y : Prop
{ x : Nat // x < 10 } : Type
{ x // x < 10 } : Type
Subtype fun x => LT.lt x 10 : Type
"##;

/// A private name under `pp.privateNames`: the pin prints its internal form,
/// `_private.Refused.0.secret`, which this door does not reproduce.
const PRIVATE_NAMES: &str = "prelude
import Init.Core
private def secret : Nat := 42
set_option pp.privateNames true in
#check @secret
";

/// `pp.analyze` switched on: the pin's analyzer is not implemented here.
const ANALYZE: &str = "prelude
import Init.Core
set_option pp.analyze true in
#check Nat.succ
";

/// The same minimal raw query that used to stop at the option.
const RAW: &str = "prelude
import Init.Core
set_option pp.raw true in
#check Nat.succ
";

/// `fun` with instance binders, binder types hidden (`delabLamAux`, vendored
/// `PrettyPrinter/Delaborator/Builtins.lean:948-1006`): an instance binder is never grouped and
/// prints `[T]`, or `[x : T]` when it is dependent and its name is printed in the body. `#print`
/// refused such a value as a capability gap.
const INSTANCE_FUN_BINDERS: &str = "prelude
import Init.Tactics
def d : ∀ {α : Type} [Inhabited α], α := fun {α} [Inhabited α] => default
#print d
def m : ∀ {α : Type} [Inhabited α] [Inhabited α], α := fun {α} [Inhabited α] [Inhabited α] => default
#print m
set_option linter.unusedVariables false in
@[reducible] def k : ∀ {α : Type} [i : Inhabited α], Inhabited α := fun {α} [i : Inhabited α] => i
#print k
";

/// The pinned `lean` v4.32.0's output for [`INSTANCE_FUN_BINDERS`] (2026-10-29).
const INSTANCE_FUN_BINDERS_EXPECTED: &str = "def d : {α : Type} → [Inhabited α] → α :=
fun {α} [Inhabited α] => default
def m : {α : Type} → [Inhabited α] → [Inhabited α] → α :=
fun {α} [Inhabited α] [Inhabited α] => default
@[reducible] def k : {α : Type} → [i : Inhabited α] → Inhabited α :=
fun {α} [i : Inhabited α] => i
";

fn pinned_lib() -> Option<PathBuf> {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| {
                PathBuf::from(home)
                    .join(".elan/toolchains")
                    .join(format!("leanprover--lean4---{}", fln::OLEAN_PIN_TAG))
                    .join("lib/lean")
            })
        })
        .filter(|lib| lib.join("Init/Core.olean").is_file())
        .map(|lib| std::path::absolute(lib).expect("resolve the Reference library"));
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference library is required"
    );
    if lib.is_none() {
        eprintln!("SKIP: pinned Reference lib/lean absent");
    }
    lib
}

fn workspace() -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "fln-check-pp-options-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

/// The pinned `lean`'s stdout and exit code on `root/name.lean`, when the binary is present.
fn pinned(lib: &Path, root: &Path, name: &str) -> Option<(i32, String)> {
    let lean = lib
        .parent()
        .and_then(Path::parent)
        .expect("toolchain root")
        .join("bin/lean");
    if !lean.is_file() {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference binary is required at {}",
            lean.display()
        );
        return None;
    }
    let output = Command::new(lean)
        .arg(format!("{name}.lean"))
        .current_dir(root)
        .env("LEAN_PATH", lib)
        .output()
        .expect("run the pinned lean");
    Some((
        output.status.code().expect("normal pinned exit"),
        String::from_utf8(output.stdout).unwrap(),
    ))
}

/// The installed `lean` on `program`, written to `root/name.lean`: its exit code, stdout and
/// stderr. Every program of one test shares `root`'s import records.
fn ours(lib: &Path, root: &Path, name: &str, program: &str) -> (Option<i32>, String, String) {
    std::fs::write(root.join(format!("{name}.lean")), program).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(format!("{name}.lean"))
        .current_dir(root)
        .env("LEAN_PATH", lib)
        .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
        .output()
        .expect("run the installed lean");
    (
        output.status.code(),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// `program` prints `expected`, as the pinned binary does when it is present.
fn prints_as_the_pin(name: &str, program: &str, expected: &str) {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    let (code, stdout, stderr) = ours(&lib, &root, name, program);
    assert_eq!(code, Some(0), "stderr: {stderr}");
    assert_eq!(stdout, expected);
    if let Some((code, stdout)) = pinned(&lib, &root, name) {
        assert_eq!((code, stdout.as_str()), (0, expected), "the pin moved");
    }
}

#[test]
fn explicit_universes_notation_coercions_and_literals_print_as_the_pin() {
    prints_as_the_pin("Explicit", EXPLICIT, EXPLICIT_EXPECTED);
}

#[test]
fn nested_structural_recursion_keeps_auxiliaries_and_parameter_order() {
    prints_as_the_pin(
        "NestedArgs",
        "prelude
import Init.Data.Repr
import Init.Data.List.Basic
inductive Nested where
  | leaf : Nat → Nested
  | children : List Nested → Nested
def Nested.walk (tree : Nested) : Nat := match tree with
  | .leaf n => n
  | .children .nil => 0
  | .children (.cons t _) => Nested.walk t
termination_by structural tree
def Nested.count (offset : Nat) (tree : Nested) (acc : Nat) : Nat := match tree with
  | .leaf n => n + acc + offset
  | .children .nil => acc
  | .children (.cons t _) => Nested.count offset t (acc + 1)
termination_by structural tree
#print Nested.walk
set_option pp.fieldNotation false in
#print Nested.count
#print Nested.count
",
        "def Nested.walk : Nested → Nat :=
fun tree => tree.brecOn Nested.walk._f fun t f => PUnit.unit
def Nested.count : Nat → Nested → Nat → Nat :=
fun offset tree acc => Nested.brecOn tree (Nested.count._f offset) (fun t f => PUnit.unit) acc
def Nested.count : Nat → Nested → Nat → Nat :=
fun offset tree acc => tree.brecOn (Nested.count._f offset) (fun t f => PUnit.unit) acc
",
    );
}

#[test]
fn structural_functional_signatures_distinguish_equations_and_named_parameters() {
    prints_as_the_pin(
        "FunctionalSignatures",
        "prelude
import Init.Data.Repr
import Init.Data.List.Basic
def myAdd : Nat → Nat → Nat
  | 0, m => m
  | n+1, m => (myAdd n m).succ
#check myAdd._f
#print sig myAdd._f
set_option pp.motives.pi false in
#print sig myAdd._f
#check @myAdd._f
def addNames (x y : Nat) : Nat := match x with
  | 0 => y
  | n+1 => (addNames n y).succ
#check addNames._f
#print sig addNames._f
#check addNames._f (x := 0) (y := 4)
",
        "myAdd._f (x✝ : Nat) (f : Nat.below (motive := fun x => Nat → Nat) x✝) : Nat → Nat
@[reducible] def myAdd._f : (x : Nat) → Nat.below (motive := fun x => Nat → Nat) x → Nat → Nat
@[reducible] def myAdd._f : (x : Nat) → Nat.below x → Nat → Nat
myAdd._f : (x : Nat) → Nat.below (motive := fun x => Nat → Nat) x → Nat → Nat
addNames._f (y x : Nat) (f : Nat.below x) : Nat
@[reducible] def addNames._f : Nat → (x : Nat) → Nat.below x → Nat
addNames._f 4 0 : Nat.below 0 → Nat
",
    );
}

#[test]
fn structure_options_scope_parent_fields_defaults_and_generalized_methods() {
    prints_as_the_pin(
        "Fields",
        "prelude
import Init.Core
structure Base where
  x : Nat
structure Child extends Base where
  y : Nat
structure Boxed where
  toBase : Base
#check ({ x := 1, y := 2 } : Child)
set_option pp.structureInstances.flatten false in
#check ({ x := 1, y := 2 } : Child)
#check ({ x := 1, y := 2 } : Child)
#check ({ toBase := { x := 1 } } : Boxed)
structure Defaulted where
  x : Nat := 3
#check ({ x := 3 } : Defaulted)
set_option pp.structureInstances.defaults true in
#check ({ x := 3 } : Defaulted)
set_option pp.structureInstances.defaults true in
#check ({ x := 1 + 2 } : Defaulted)
#check ({ x := 3 } : Defaulted)
def Base.read (b : Base) : Nat := b.x
variable (b : Base) (c : Child)
#check Base.read b
section
set_option pp.fieldNotation.generalized false
#check Base.read b
#check Base.x b
#check Child.toBase c
#check Base.x (Child.toBase c)
set_option pp.fieldNotation false in
#check Base.x b
end
#check Base.read b
",
        "{ x := 1, y := 2 } : Child
{ toBase := { x := 1 }, y := 2 } : Child
{ x := 1, y := 2 } : Child
{ toBase := { x := 1 } } : Boxed
{ } : Defaulted
{ x := 3 } : Defaulted
{ x := 1 + 2 } : Defaulted
{ } : Defaulted
b.read : Nat
Base.read b : Nat
b.x : Nat
c.toBase : Base
c.x : Nat
Base.x b : Nat
b.read : Nat
",
    );
}

#[test]
fn a_default_valued_pattern_keeps_its_constraint_and_restores_rhs_options() {
    prints_as_the_pin(
        "Pattern",
        "prelude
import Init.Core
structure Switch where
  on : Bool := true
def classify (s : Switch) : Switch := match s with
  | ⟨true⟩ => ⟨true⟩
  | ⟨false⟩ => ⟨false⟩
#print classify
set_option pp.structureInstances.defaults true in
#print classify
",
        "def classify : Switch → Switch :=
fun s =>
  match s with
  | { on := true } => { }
  | { on := false } => { on := false }
def classify : Switch → Switch :=
fun s =>
  match s with
  | { on := true } => { on := true }
  | { on := false } => { on := false }
",
    );
}

#[test]
fn motive_options_distinguish_local_dependencies_and_restore_defaults() {
    prints_as_the_pin(
        "Motives",
        "prelude
import Init.Data.Repr
import Init.Data.List.Basic
set_option linter.unusedVariables false
def choose (b : Bool) : Nat := match b with
  | true => 0
  | false => 1
set_option pp.motives.all true in
#print choose
#print choose
axiom useM {motive : Nat → Type} (n : Nat) : motive n
#check useM (motive := fun i => Fin (i + 1)) 0
set_option pp.motives.nonConst true in
#check useM (motive := fun i => Fin (i + 1)) 0
set_option pp.motives.nonConst true in
#check fun k : Nat => useM (motive := fun _ => Fin (k + 1)) 0
set_option pp.motives.nonConst true in
#check fun k : Nat => useM (motive := fun i => Fin (i + k)) 0
axiom fixed {motive : Nat → Type} (n : Nat) : (fun i => Fin (i + 1)) n
#check fixed (motive := fun i => Fin (i + 1)) 0
def acc : List Nat → Nat → Nat
  | [], n => n
  | x :: xs, n => acc xs (x + n)
set_option pp.motives.pi false in
#print acc
#print acc
noncomputable def fact (n : Nat) : Nat :=
  Nat.recOn n 1 (fun n acc => (n+1)*acc)
set_option pp.motives.all false
#print fact
set_option pp.motives.all true
#print fact
",
        "def choose : Bool → Nat :=
fun b =>
  match (motive := Bool → Nat) b with
  | true => 0
  | false => 1
def choose : Bool → Nat :=
fun b =>
  match b with
  | true => 0
  | false => 1
useM 0 : Fin (0 + 1)
useM (motive := fun i => Fin (i + 1)) 0 : Fin (0 + 1)
fun k => useM 0 : (k : Nat) → Fin (k + 1)
fun k => useM (motive := fun i => Fin (i + k)) 0 : (k : Nat) → Fin (0 + k)
fixed 0 : (fun i => Fin (i + 1)) 0
def acc : List Nat → Nat → Nat :=
fun x x_1 => List.brecOn x acc._f x_1
def acc : List Nat → Nat → Nat :=
fun x x_1 => List.brecOn (motive := fun x => Nat → Nat) x acc._f x_1
def fact : Nat → Nat :=
fun n => Nat.recOn n 1 fun n acc => (n + 1) * acc
def fact : Nat → Nat :=
fun n => Nat.recOn (motive := fun x => Nat) n 1 fun n acc => (n + 1) * acc
",
    );
}

#[test]
fn match_motives_use_pi_binders_and_combine_the_three_switches() {
    prints_as_the_pin(
        "MatchMotives",
        "prelude
import Init.Data.Repr
import Init.Data.List.Basic
axiom R : Bool → Type
axiom t : R true
axiom f : R false
noncomputable def pick (b : Bool) : R b := match b with
  | true => t
  | false => f
set_option pp.motives.nonConst true in
#print pick
#print pick
def mk (b : Bool) : Nat → Nat := match b with
  | true => fun n => n
  | false => fun m => m+1
#print mk
set_option pp.motives.pi false in
#print mk
set_option pp.motives.pi false in
set_option pp.motives.all true in
#print mk
",
        "def pick : (b : Bool) → R b :=
fun b =>
  match (motive := (b : Bool) → R b) b with
  | true => t
  | false => f
def pick : (b : Bool) → R b :=
fun b =>
  match b with
  | true => t
  | false => f
def mk : Bool → Nat → Nat :=
fun b =>
  match (motive := Bool → Nat → Nat) b with
  | true => fun n => n
  | false => fun m => m + 1
def mk : Bool → Nat → Nat :=
fun b =>
  match b with
  | true => fun n => n
  | false => fun m => m + 1
def mk : Bool → Nat → Nat :=
fun b =>
  match (motive := Bool → Nat → Nat) b with
  | true => fun n => n
  | false => fun m => m + 1
",
    );
}

#[test]
fn shadowing_distinguishes_a_single_fun_from_nested_functions() {
    prints_as_the_pin(
        "Shadowing",
        "prelude
import Init.Data.Repr
import Init.Data.List.Basic
set_option linter.unusedVariables false
#check fun (x x : Nat) => x
#check fun (x : Nat) => id fun (x : Nat) => x
#check fun (x x_1 x : Nat) => x
set_option pp.funBinderTypes true in
#check fun (x x : Nat) => x
set_option pp.safeShadowing false in
#check fun (x : Nat) => id fun (x : Nat) => x
#check fun (x : Nat) => id fun (x : Nat) => x
set_option pp.safeShadowing false
#check fun (x : Nat) => id fun (x : Nat) => x
#check fun (x x : Nat) => x
set_option pp.safeShadowing true in
#check fun (x : Nat) => id fun (x : Nat) => x
",
        "fun x x_1 => x_1 : Nat → Nat → Nat
fun x => id fun x => x : Nat → Nat → Nat
fun x x_1 x_2 => x_2 : Nat → Nat → Nat → Nat
fun (x x_1 : Nat) => x_1 : Nat → Nat → Nat
fun x => id fun x_1 => x_1 : Nat → Nat → Nat
fun x => id fun x => x : Nat → Nat → Nat
fun x => id fun x_1 => x_1 : Nat → Nat → Nat
fun x x_1 => x_1 : Nat → Nat → Nat
fun x => id fun x => x : Nat → Nat → Nat
",
    );
}

#[test]
fn upstream_safe_shadowing_guards_check_queries_and_match_bodies() {
    // Keep the upstream #guard_msgs assertions intact. Import only the
    // pieces used by this file for the per-change CLI comparison.
    prints_as_the_pin(
        "SafeShadowing",
        concat!(
            "prelude\nimport Init.Data.Repr\nimport Init.Data.List.Basic\n",
            include_str!("../../../vendor/lean4-src/tests/elab/safeShadowing.lean"),
        ),
        "",
    );
}

#[test]
fn mistyped_options_report_the_value_and_recover_at_the_next_command() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    let source = r#"prelude
set_option format.width false in
#check Type
set_option pp.oneline 1 in
#check Type
set_option pp.mvars "yes" in
#check Prop
set_option maxRecDepth true
#check Type
set_option pp.unicode "a\"b\\c\nd"
#check Type
"#;
    let (code, stdout, stderr) = ours(&lib, &root, "BadTypes", source);
    assert_eq!(code, Some(1), "{stdout}{stderr}");
    assert!(stderr.is_empty(), "{stderr}");
    assert_eq!(stdout.matches("set_option value type mismatch").count(), 5);
    assert_eq!(stdout.matches("Type : Type 1\n").count(), 4);
    assert!(stdout.contains("Prop : Type\n"));
    assert!(stdout.contains(r#""a\"b\\c\nd""#));
    if let Some(expected) = pinned(&lib, &root, "BadTypes") {
        assert_eq!((1, stdout), expected);
    }
}

#[test]
fn membership_reverses_operands_and_preserves_nested_precedence() {
    prints_as_the_pin(
        "Membership",
        "prelude
import Init.NotationExtra
import Init.Data.List.Basic
variable (a b : Nat) (xs : List Nat) (ps : List Prop)
#check a ∈ xs
#check a ∉ [b]
#check Membership.mem xs a
#check (a = b) ∈ ps
#check (a ∈ xs) = (b ∈ xs)
#check (a ∈ xs) ∈ ps
#check a ∈ xs ++ [b] ∧ b ∈ [a]
set_option pp.unicode false in
#check a ∈ [b] → b ∈ xs
set_option pp.notation false in
#check a ∈ xs
set_option pp.explicit true in
#check a ∈ xs
set_option format.width 8 in
set_option pp.oneline true in
#check a ∈ [a, b, a, b]
",
        "a ∈ xs : Prop
¬a ∈ [b] : Prop
a ∈ xs : Prop
a = b ∈ ps : Prop
(a ∈ xs) = (b ∈ xs) : Prop
(a ∈ xs) ∈ ps : Prop
a ∈ xs ++ [b] ∧ b ∈ [a] : Prop
a ∈ [b] -> b ∈ xs : Prop
Membership.mem xs a : Prop
@Membership.mem Nat (List Nat) (@List.instMembership Nat) xs a : Prop
a ∈ [...] : Prop
",
    );
}

#[test]
fn anonymous_query_holes_keep_their_types_when_names_are_hidden() {
    prints_as_the_pin(
        "Holes",
        "prelude
#check _
set_option pp.mvars false in
#check _
set_option pp.mvars.anonymous false in
#check (_ : Prop)
set_option pp.mvars false in
set_option pp.mvars.anonymous true in
#check fun x => x
set_option pp.mvars.anonymous false in
#check fun x => x
set_option pp.mvars.levels false in
#check fun x => x
#check fun x => x
#check _
",
        "?m.2 : ?m.1
?_ : ?_
?_ : Prop
fun x => x : ?_ → ?_
fun x => x : ?_ → ?_
fun x => x : ?m.1 → ?m.1
fun x => x : ?m.1 → ?m.1
?m.2 : ?m.1
",
    );
}

#[test]
fn raw_signatures_and_expressions_keep_declared_and_inferred_universes_distinct() {
    prints_as_the_pin("Raw", RAW, "Nat.succ : Nat -> Nat\n");
    prints_as_the_pin(
        "RawSignature",
        concat!(
            "prelude\nimport Init.Core\n",
            include_str!("../../../vendor/lean4-src/tests/elab/6090.lean"),
            "\n#check Nat.succ\n",
        ),
        "Nat.succ (n : Nat) : Nat\n",
    );
}

#[test]
fn imported_definition_headers_keep_checked_attributes_in_both_printers() {
    prints_as_the_pin(
        "ImportedHeaders",
        "prelude
import Init.NotationExtra
#print id
#print sig Nat.add
#print sig Lean.expandExplicitBinders
set_option pp.raw true
#print id
#print sig Nat.add
#print sig Lean.expandExplicitBinders
",
        "@[implicit_reducible] def id.{u} : {α : Sort u} → α → α :=
fun {α} a => a
@[instance_reducible] protected def Nat.add : Nat → Nat → Nat
meta def Lean.expandExplicitBinders : Lean.Name → Lean.Syntax → Lean.Syntax → Lean.MacroM Lean.Syntax
@[implicit_reducible] def id.{u} : forall {α : Sort.{u}}, α -> α :=
fun {α : Sort.{u}} (a : α) => a
@[instance_reducible] protected def Nat.add : ([mdata borrowed:1 Nat]) -> ([mdata borrowed:1 Nat]) -> Nat
meta def Lean.expandExplicitBinders : Lean.Name -> Lean.Syntax -> Lean.Syntax -> (Lean.MacroM Lean.Syntax)
",
    );
}

#[test]
fn raw_terms_bypass_notation_and_width_without_changing_the_next_query() {
    prints_as_the_pin(
        "RawTerms",
        "prelude
import Init.Core
set_option linter.unusedVariables false
section
set_option pp.raw true
set_option pp.raw.maxDepth 1
set_option pp.oneline true
set_option format.width 4
universe u v w
#check Sort (max u v w)
#check (α : Sort u) → (β : Sort v) → Sort w
#check Nat.add
#check fun (Nat : Nat) => _root_.Nat.zero
#check (n : Nat) → n = n
#check fun x : Nat => let y := x; y
#check fun x : Nat => have y := x; y
#check (fun x : Nat => x) 2
#check fun ⦃x : Nat⦄ => x
#check (Nat → Nat) → Nat
#check @List.map
end
#check Nat.succ
",
        "Sort.{max u v w} : Type.{max u v w}
Sort.{u} -> Sort.{v} -> Sort.{w} : Sort.{max (max (succ u) (succ v)) (succ w)}
Nat.add : ([mdata borrowed:1 Nat]) -> ([mdata borrowed:1 Nat]) -> Nat
fun (Nat_1 : Nat) => Nat.zero : Nat -> Nat
forall (n : Nat), Eq.{1} Nat n n : Prop
fun (x : Nat) => let y : Nat := x; y : Nat -> Nat
fun (x : Nat) => have y : Nat := x; y : Nat -> Nat
(fun (x : Nat) => x) (OfNat.ofNat.{0} Nat 2 (instOfNatNat 2)) : Nat
fun {{x : Nat}} => x : forall {{x : Nat}}, Nat
(Nat -> Nat) -> Nat : Type
List.map.{u_1, u_2} : forall {α : Type.{u_1}} {β : Type.{u_2}}, (α -> β) -> (List.{u_1} α) -> (List.{u_2} β)
Nat.succ (n : Nat) : Nat
",
    );
}

#[test]
fn upstream_oneline_guards_keep_whole_tokens_at_the_width_boundary() {
    prints_as_the_pin(
        "Oneline",
        concat!(
            "prelude\nimport Init.NotationExtra\nimport Init.Data.List.Basic\n",
            include_str!("../../../vendor/lean4-src/tests/elab/ppOneline.lean"),
        ),
        "",
    );
}

#[test]
fn print_checks_let_dependence_without_changing_proofs_or_queries() {
    prints_as_the_pin(
        "Print",
        "prelude
import Init.Data.List.Basic
set_option linter.unusedVariables false
set_option linter.defProp false
def exampleName (xx yy : Nat) : Nat := let z := xx + yy; z + 1
#print exampleName
def keep (a : Nat) : Nat := let x := a; x
#print keep
def boxed (a : Nat) : Nat := let x := a; let y := x + 1; x + y
#print boxed
def witnessed (n : Nat) : n = n := let h := Eq.refl n; h
#print witnessed
#check let x := 2; x
#print boxed
",
        "def exampleName : Nat → Nat → Nat :=
fun xx yy =>
  have z := xx + yy;
  z + 1
def keep : Nat → Nat :=
fun a =>
  have x := a;
  x
def boxed : Nat → Nat :=
fun a =>
  have x := a;
  have y := x + 1;
  x + y
def witnessed : ∀ (n : Nat), n = n :=
fun n =>
  let h := Eq.refl n;
  h
let x := 2;
x : Nat
def boxed : Nat → Nat :=
fun a =>
  have x := a;
  have y := x + 1;
  x + y
",
    );
}

#[test]
fn one_line_applies_to_each_formatted_component_and_restores_width() {
    prints_as_the_pin(
        "Messages",
        "prelude
import Init.Data.List.Basic
set_option linter.unusedVariables false
set_option format.width 9 in
#check fun x1 x2 x3 : Nat => x1 + x2 + x3
set_option pp.oneline true
set_option format.width 9 in
#check Nat.add_comm
set_option format.width 10 in
#check @id
def exampleName (xx yy : Nat) : Nat := let z := xx + yy; z + 1
set_option format.width 10 in
#print exampleName
set_option format.width 0 in
#check fun (x : Nat) => x
set_option format.width 7 in
#check let x := 1; x + x
set_option format.width 8 in
#check let x := 1; x + x
set_option format.width 10 in
#check let x := 1; x + x
set_option format.width 11 in
#check let x := 1; x + x
set_option pp.letVarTypes true in
set_option format.width 7 in
#check let x := 1; x + x
set_option pp.letVarTypes true in
set_option format.width 14 in
#check let x := 1; x + x
set_option format.width 11 in
#check have abc := 1; abc
#check let x := 1; x + x
set_option pp.oneline false in
#check let x := 1; x + x
set_option format.width 9 in
#check fun x1 x2 x3 : Nat => x1 + x2 + x3
#check fun x1 x2 x3 : Nat => x1 + x2 + x3
set_option format.width 9 in
example (x : Nat) (h : x + 1234567 = x) : x + 1234567 = x := by
  trace_state
  exact h
",
        "fun x1 x2 x3 => x1 + x2 + x3 : Nat → Nat → Nat → Nat
Nat.add_comm [...]
@id : {α : [...]
def exampleName : Nat → [...] :=
fun xx [...]
fun [...] : Nat → [...]
let [...] : Nat
let x := [...] : Nat
let x := [...] : Nat
let x := 1; [...] : Nat
let x : [...] : Nat
let x : Nat := [...] : Nat
have abc := [...] : Nat
let x := 1; [...] : Nat
let x := 1;
x + x : Nat
fun x1 x2 [...] : Nat → [...]
fun x1 x2 x3 => x1 + x2 + x3 : Nat → Nat → Nat → Nat
x : Nat
h : x + [...]
⊢ x + [...]
",
    );
}

#[test]
fn explicit_forall_groups_and_unicode_syntax_respect_their_options() {
    prints_as_the_pin(
        "PrettyBinders",
        r#"prelude
import Init.NotationExtra
import Init.Data.List.Basic
set_option linter.unusedVariables false
#check ∀ n : Nat, n = n
set_option pp.piBinderTypes false
#check ∀ (n m : Nat), n = m
#check ∀ (n : Nat) (b : Bool), n = n ∧ b = b
#check ∀ {n : Nat} (m : Nat), n = m
#check ∀ (n : Nat) {m : Nat}, n = m
#check ∀ ⦃x : Nat⦄ (y : Nat), x = y
#check ∀ [Inhabited Nat] (y : Nat), y = y
#check ∀ (x : Nat), x = x → x = x
#check (x : Nat) → Fin x
#check Nat.add_comm
set_option pp.foralls false in
#check ∀ (n : Nat), n = n
set_option pp.unicode.fun true
#check fun x : Nat => x
set_option pp.funBinderTypes true in
#check fun x y : Nat => x + y
set_option pp.unicode false
#check fun x : Nat => x
#check fun (p q : Prop) => (p → q) ∧ (p ∨ ¬q)
#check fun (p q : Prop) => p ↔ q
#check ∀ (x : Nat), x ≤ x ∧ x ≥ x ∧ x ≠ 0
#check ∃ (x : Nat), x > 0
#check fun (s : String) => "a ∨ b → c"
#check ∀ ⦃x : Nat⦄ (y : Nat), x = y
#check fun ⦃x : Nat⦄ => x
#check (n : Nat) → Fin n
#check (⟨Nat.le_refl 0, Nat.le_refl 1⟩ : 0 ≤ 0 ∧ 1 ≤ 1)
"#,
        r#"∀ (n : Nat), n = n : Prop
∀ n m, n = m : Prop
∀ n, ∀ b, n = n ∧ b = b : Prop
∀ {n : Nat} m, n = m : Prop
∀ n, ∀ {m : Nat}, n = m : Prop
∀ ⦃x : Nat⦄ y, x = y : Prop
∀ [Inhabited Nat] y, y = y : Prop
∀ x, x = x → x = x : Prop
(x : Nat) → Fin x : Type
Nat.add_comm (n m : Nat) : n + m = m + n
(n : Nat) → n = n : Prop
fun x ↦ x : Nat → Nat
fun (x y : Nat) ↦ x + y : Nat → Nat → Nat
fun x => x : Nat -> Nat
fun p q => (p -> q) /\ (p \/ ¬q) : Prop -> Prop -> Prop
fun p q => p ↔ q : Prop -> Prop -> Prop
forall x, x <= x /\ x >= x /\ x ≠ 0 : Prop
∃ x, x > 0 : Prop
fun s => "a ∨ b → c" : String -> String
forall ⦃x : Nat⦄ y, x = y : Prop
fun ⦃x⦄ => x : ⦃x : Nat⦄ -> Nat
(n : Nat) -> Fin n : Type
⟨Nat.le_refl 0, Nat.le_refl 1⟩ : 0 <= 0 /\ 1 <= 1
"#,
    );
}

#[test]
fn query_names_include_unused_section_variables_without_shifting_references() {
    prints_as_the_pin(
        "SectionNames",
        "prelude
import Init.Data.Repr
import Init.Data.List.Basic
set_option linter.unusedVariables false
#check fun {x : Nat} (x : Nat) => x
#check let x := 1; fun (x x : Nat) => x
set_option pp.safeShadowing false in
#check let x := 1; fun (x x : Nat) => x
variable {α : Type}
#check fun {α} (a : α) => a
set_option pp.safeShadowing false
#check fun {α} (a : α) => a
variable (x x_1 : Nat)
#check fun (x : Nat) => x
#check fun (x : Nat) => x + x_1
#check let a := x; let a := a; a + 2
def myId (x : Nat) := x
#print myId
set_option pp.safeShadowing true in
#check fun (x : Nat) => x
",
        "fun {x} x_1 => x_1 : {x : Nat} → Nat → Nat
let x := 1;
fun x x_1 => x_1 : Nat → Nat → Nat
let x := 1;
fun x_1 x_2 => x_2 : Nat → Nat → Nat
fun {α} a => a : {α : Sort u_1} → α → α
fun {α_1} a => a : {α_1 : Sort u_1} → α_1 → α_1
fun x_2 => x_2 : Nat → Nat
fun x_2 => x_2 + x_1 : Nat → Nat
let a := x;
let a_1 := a;
a_1 + 2 : Nat
def myId : Nat → Nat :=
fun x => x
fun x => x : Nat → Nat
",
    );
}

#[test]
fn pp_all_its_implied_options_and_print_commands_print_as_the_pin() {
    prints_as_the_pin("All", ALL, ALL_EXPECTED);
}

#[test]
fn instance_arguments_under_pp_instances_and_instance_types_print_as_the_pin() {
    prints_as_the_pin("Instances", INSTANCES, INSTANCES_EXPECTED);
}

#[test]
fn coercions_numerals_exists_and_subtypes_print_as_the_pin() {
    prints_as_the_pin("Coercions", COERCIONS, COERCIONS_EXPECTED);
}

/// Each program is refused, naming `what`, where the pin prints it. The pin accepts each one,
/// so the refusal is a capability stop (exit 5), not a verdict on the program.
#[test]
fn an_option_this_door_does_not_reproduce_is_refused() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    for (name, program, what) in [
        (
            "Refused",
            PRIVATE_NAMES,
            "a private name under `pp.privateNames`",
        ),
        ("Analyze", ANALYZE, "only the pin's default is admitted"),
        (
            "RawModule",
            "module\nprelude\npublic import Init.Core\n#print id\n",
            "an imported definition's module exposure",
        ),
        (
            "RawHole",
            "prelude\nset_option pp.raw true in\n#check _\n",
            "a raw identifier local to the elaborator",
        ),
    ] {
        let (code, stdout, stderr) = ours(&lib, &root, name, program);
        assert_eq!(code, Some(5), "{name}: stdout: {stdout}\nstderr: {stderr}");
        assert!(stdout.is_empty(), "{name}: stdout: {stdout}");
        assert!(stderr.contains(what), "{name}: stderr: {stderr}");
        if let Some((code, _)) = pinned(&lib, &root, name) {
            assert_eq!(code, 0, "{name}: the pin prints this program");
        }
    }
}

#[test]
fn instance_fun_binders_print_as_the_pin() {
    prints_as_the_pin(
        "InstanceFunBinders",
        INSTANCE_FUN_BINDERS,
        INSTANCE_FUN_BINDERS_EXPECTED,
    );
}
