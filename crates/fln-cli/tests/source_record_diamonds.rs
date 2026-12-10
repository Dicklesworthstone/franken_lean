//! Structures and classes whose parents share fields (diamonds), through the installed drop-in
//! `lean`, over `prelude` + `import Init.Core`. The pin copies a parent whose fields overlap the
//! ones already present (`withStruct`, vendored `Lean/Elab/Structure.lean:640-835`): each of its
//! fields is reused at its type or becomes a constructor field, a parent of the copied parent
//! that overlaps nothing becomes a subobject, and the copied parent's projection `D.toC` is a
//! definition over the fields (`mkCoercionToCopiedParent`), an instance between classes. A
//! copied field keeps its parent's default. Before this, such a declaration was refused
//! ("duplicate record field").
//!
//! The programs were run through the pinned `lean` v4.32.0 with the same header first
//! (2026-10-21), and are compared with the pinned binary's output again when that is present.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

/// A diamond through a common ancestor, a class diamond whose copied parent is an instance,
/// parents that share nothing (two subobjects), and a parametric copied parent's projection,
/// whose value keeps the parameter's own binder (`fun α self`, `mkLambdaFVars params`) while its
/// type makes it implicit.
const DIAMOND: &str = r#"prelude
import Init.Core
structure A where
  x : Nat
  y : Nat
structure B extends A where
  z : Nat
structure C extends A where
  w : Nat
set_option structureDiamondWarning false
structure D extends B, C where
  a : Nat
#check D.mk
#check @D.toC
def d : D := { x := 1, y := 2, z := 3, w := 4, a := 5 }
example : d.w = 4 := rfl
example : d.x = 1 := rfl
example : d.toC.w = 4 := rfl
example : d.toC.x = 1 := rfl
example : d.toC = { x := 1, y := 2, w := 4 } := rfl
class P (α : Type) where
  one : α
class Q (α : Type) extends P α where
  add : α → α → α
class R (α : Type) extends P α where
  mul : α → α → α
class S (α : Type) extends Q α, R α
#check @S.toR
instance : S Nat where
  one := 1
  add := Nat.add
  mul := Nat.mul
example : R.mul (α := Nat) 2 3 = 6 := rfl
example : P.one (α := Nat) = 1 := rfl
structure E where
  v : Nat
structure F extends A, E
#check F.mk
structure PA (α : Type) where
  a : α
structure PB (α : Type) extends PA α where
  b : α
structure PC (α : Type) extends PA α where
  c : α
structure PD (α : Type) extends PB α, PC α where
  d : α
#print PD.toPC
"#;

/// The pin's output for [`DIAMOND`].
const DIAMOND_EXPECTED: &str = "D.mk (toB : B) (w a : Nat) : D
D.toC : D → C
@S.toR : {α : Type} → [self : S α] → R α
F.mk (toA : A) (toE : E) : F
@[reducible] def PD.toPC : {α : Type} → PD α → PC α :=
fun α self => { toPA := self.toPA, c := self.c }
";

/// A copied parent whose own parent overlaps nothing, which becomes a subobject of the record
/// (`toE`), and a copied field's default (`w := 7`).
const NESTED: &str = r#"prelude
import Init.Core
structure A where
  x : Nat
structure B extends A where
  z : Nat
structure E where
  e : Nat
structure H extends E where
  x : Nat
  h : Nat
set_option structureDiamondWarning false
structure G extends B, H
#check G.mk
#check @G.toH
def g : G := { x := 1, z := 2, e := 3, h := 4 }
example : g.toH.e = 3 := rfl
example : g.e = 3 := rfl
example : g.toE.e = 3 := rfl
structure C extends A where
  w : Nat := 7
structure D extends B, C
def d : D := { x := 1, z := 3 }
example : d.w = 7 := rfl
"#;

/// The pin's output for [`NESTED`].
const NESTED_EXPECTED: &str = "G.mk (toB : B) (toE : E) (h : Nat) : G
G.toH : G → H
";

/// A field both parents declare keeps the earlier parent's default, as at the pin.
const EARLIER_DEFAULT: &str = r#"prelude
import Init.Core
structure B where
  x : Nat := 1
structure C where
  x : Nat := 2
  y : Nat
set_option structureDiamondWarning false in
structure D extends B, C
def d : D := { y := 0 }
example : d.x = 1 := rfl
"#;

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
        .filter(|lib| lib.join("Init/Core.olean").is_file());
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
        "fln-record-diamonds-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

/// The pinned `lean`'s stdout and exit code on `entry`, when the binary is present.
fn pinned(lib: &Path, entry: &Path) -> Option<(i32, String)> {
    let lean = lib.parent()?.parent()?.join("bin/lean");
    if !lean.is_file() {
        return None;
    }
    let output = Command::new(lean)
        .arg(entry)
        .env("LEAN_PATH", lib)
        .output()
        .expect("run the pinned lean");
    Some((
        output.status.code().expect("normal pinned exit"),
        String::from_utf8(output.stdout).unwrap(),
    ))
}

/// The installed `lean` on `program`: its exit code, stdout and stderr.
fn ours(lib: &Path, root: &Path, program: &str) -> (Option<i32>, String, String) {
    let entry = root.join("Diamonds.lean");
    std::fs::write(&entry, program).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&entry)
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

#[test]
fn diamonds_copy_the_overlapping_parent_as_at_the_pin() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    for (program, expected) in [
        (DIAMOND, DIAMOND_EXPECTED),
        (NESTED, NESTED_EXPECTED),
        (EARLIER_DEFAULT, ""),
    ] {
        let (code, stdout, stderr) = ours(&lib, &root, program);
        assert_eq!(code, Some(0), "{program}\nstderr: {stderr}");
        assert_eq!(stdout, expected, "{program}");
        if let Some((code, stdout)) = pinned(&lib, &root.join("Diamonds.lean")) {
            assert_eq!((code, stdout.as_str()), (0, expected), "the pin moved");
        }
    }
}

/// A shared field at two different types remains a rigid mismatch.
#[test]
fn diamonds_refuse_a_mismatched_field() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    let (program, refusal) = (
        r#"prelude
import Init.Core
structure Bar (α : Type) where
  a : α
  b : Nat → α
structure Baz (α : Type) where
  a : α → α
  c : Bool → α
set_option structureDiamondWarning false in
structure Foo (α : Type) extends Bar α, Baz α
"#,
        "Field type mismatch",
    );
    // An elaboration refusal is a message on stdout, as at the pin.
    let (code, stdout, stderr) = ours(&lib, &root, program);
    assert_eq!(
        code,
        Some(1),
        "{program}\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        stdout.contains(&format!(": error: {refusal}")),
        "{program}\nstdout: {stdout}"
    );
    assert!(stderr.is_empty(), "{program}\nstderr: {stderr}");
}

#[test]
fn diamonds_take_the_only_default_from_a_copied_parent() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    let program = r#"prelude
import Init.Core
structure B where
  x : Nat
structure C where
  x : Nat := 2
  y : Nat
set_option structureDiamondWarning false in
structure D extends B, C
def d : D := { y := 0 }
example : d.x = 2 := rfl
"#;
    let (code, stdout, stderr) = ours(&lib, &root, program);
    assert_eq!((code, stdout.as_str()), (Some(0), ""), "{stderr}");
    if let Some((code, stdout)) = pinned(&lib, &root.join("Diamonds.lean")) {
        assert_eq!((code, stdout.as_str()), (0, ""), "the pin moved");
    }
}

/// `{}` is a `choice` between the empty structure instance and `∅` at the pin: with an
/// `EmptyCollection` instance in scope both elaborate, and the pin reports the term ambiguous;
/// before the instance exists only the structure instance does (`elab_fail/emptyc.lean`).
#[test]
fn empty_braces_are_ambiguous_where_an_empty_collection_exists() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    let accepted = "prelude\nimport Init.Core\nstructure A where\n  x : Nat := 0\ndef foo : A := {}\n#check foo\n";
    let (code, stdout, stderr) = ours(&lib, &root, accepted);
    assert_eq!(
        (code, stdout.as_str()),
        (Some(0), "foo : A\n"),
        "stderr: {stderr}"
    );
    if let Some((code, stdout)) = pinned(&lib, &root.join("Diamonds.lean")) {
        assert_eq!((code, stdout.as_str()), (0, "foo : A\n"), "the pin moved");
    }
    let ambiguous = "prelude\nimport Init.Core\nstructure A where\n  x : Nat := 0\ndef foo : A := {}\ninstance : EmptyCollection A := ⟨{ x := 10 }⟩\ndef boo : A := {}\n";
    let (code, stdout, stderr) = ours(&lib, &root, ambiguous);
    assert_eq!(code, Some(1), "stdout: {stdout}\nstderr: {stderr}");
    assert!(stdout.contains(": error: Ambiguous term"), "{stdout}");
    assert!(stderr.is_empty(), "{stderr}");
    if let Some((code, _)) = pinned(&lib, &root.join("Diamonds.lean")) {
        assert_eq!(code, 1, "the pin moved");
    }
}

/// Upstream `elab/diamond8.lean`: direct `extends` naming an ancestor already promoted
/// (`One R` inside `MonoidWithZero R`) reuses the existing parent without duplicating
/// constructor fields, `#print Semiring` matches the pin byte-for-byte, and `mul_one := by simp`
/// matches `Nat.mul_one` across the `Mul`/`One` instance diamond.
#[test]
fn diamond8_reuses_ancestor_parent_prints_structure_and_simplifies_instance_diamond() {
    let Some(lib) = pinned_lib() else { return };
    if !lib.join("Init/Data/Zero.olean").is_file()
        || !lib.join("Init/Data/Nat/Basic.olean").is_file()
        || !lib.join("Init/SimpLemmas.olean").is_file()
    {
        return;
    }
    let root = workspace();
    let program = r#"prelude
import Init.Data.Zero
import Init.Data.Nat.Basic
import Init.SimpLemmas
class Monoid (M : Type u) extends Mul M, One M where
  mul_one (m : M) : m * 1 = m

class AddCommMonoid (A : Type u) extends Add A, Zero A

class MonoidWithZero (M₀ : Type u) extends Monoid M₀, Zero M₀

class Semiring (R : Type u) extends AddCommMonoid R, MonoidWithZero R, One R

#print Semiring

def oneViaMonoid {M} [Monoid M] : M := 1
example {R} [Semiring R] : (1 : R) = oneViaMonoid := rfl

example : Semiring Nat where
  mul_one := by simp
  zero := 0
  one := 1
"#;
    // A plain literal: a `\` continuation would strip the pin's two-space indents.
    let expected = "class Semiring.{u} (R : Type u) : Type u
number of parameters: 1
parents:
  Semiring.toAddCommMonoid : AddCommMonoid R
  Semiring.toMonoidWithZero : MonoidWithZero R
  Semiring.toOne : One R
fields:
  Add.add : R → R → R
  Zero.zero : R
  Mul.mul : R → R → R
  One.one : R
  Monoid.mul_one : ∀ (m : R), m * 1 = m
constructor:
  Semiring.mk.{u} {R : Type u} [toAddCommMonoid : AddCommMonoid R] [toMonoid : Monoid R] : Semiring R
field notation resolution order:
  Semiring, AddCommMonoid, MonoidWithZero, Add, Monoid, Zero, Mul, One
";
    let (code, stdout, stderr) = ours(&lib, &root, program);
    assert_eq!(code, Some(0), "stderr: {stderr}");
    assert_eq!(stdout, expected);
    if let Some((code, stdout)) = pinned(&lib, &root.join("Diamonds.lean")) {
        assert_eq!((code, stdout.as_str()), (0, expected), "the pin moved");
    }
}

/// Upstream `elab/auxParentProj.lean` and `elab/1951.lean`: `rw` and `simp` resolve
/// stuck class metavariables through auxiliary copied-parent coercions and compare
/// class-projection instance receivers at `Instances` transparency.
#[test]
fn rw_and_simp_resolve_auxiliary_copied_parent_coercions() {
    let Some(lib) = pinned_lib() else { return };
    if !lib.join("Init/Data/Zero.olean").is_file()
        || !lib.join("Init/Data/Int/Basic.olean").is_file()
        || !lib.join("Init/SimpLemmas.olean").is_file()
    {
        return;
    }
    let root = workspace();
    let aux_parent = r#"prelude
import Init.Data.Zero
import Init.Data.Int.Basic
class AddZero' (M : Type u_2) extends Zero M, Add M where

class AddMonoid' (M : Type u) extends Add M, AddZero' M where

instance : AddZero' Int where
instance : AddMonoid' Int where

theorem sub_nonneg' {α : Type u} [AddMonoid' α] [Sub α] [LE α] {a b : α} :
  0 ≤ a - b ↔ b ≤ a := sorry

example (a b : Int) : 0 ≤ a - b ↔ b ≤ a := by rw [sub_nonneg']
"#;
    let (code, stdout, stderr) = ours(&lib, &root, aux_parent);
    assert_eq!(code, Some(0), "stderr: {stderr}");
    if let Some((pin_code, pin_stdout)) = pinned(&lib, &root.join("Diamonds.lean")) {
        assert_eq!((code, stdout), (Some(pin_code), pin_stdout));
    }

    let issue_1951 = r#"prelude
import Init.Data.Zero
import Init.SimpLemmas
class FunLike (F : Type _) (A : outParam (Type _)) (B : outParam (A → Type _)) where toFun : F → ∀ a, B a
instance [FunLike F A B] : CoeFun F fun _ => ∀ a, B a where coe := FunLike.toFun
class OneHomClass (F) (A B : outParam _) [One A] [One B] extends FunLike F A fun _ => B where
  map_one (f : F) : f 1 = 1
class MulHomClass (F) (A B : outParam _) [Mul A] [Mul B] extends FunLike F A fun _ => B
class Monoid (M) extends Mul M, One M
class MonoidHomClass (F) (A B : outParam _) [Monoid A] [Monoid B] extends MulHomClass F A B, OneHomClass F A B

theorem map_one [Monoid A] [Monoid B] [OneHomClass F A B] (f : F) : f 1 = 1 := OneHomClass.map_one f
example [Monoid M] [Monoid N] [MonoidHomClass F M N] (f : F) : f 1 = 1 := by
  simp only [map_one]
"#;
    let (code, stdout, stderr) = ours(&lib, &root, issue_1951);
    assert_eq!((code, stdout.as_str()), (Some(0), ""), "stderr: {stderr}");
    if let Some((pin_code, pin_stdout)) = pinned(&lib, &root.join("Diamonds.lean")) {
        assert_eq!((pin_code, pin_stdout.as_str()), (0, ""), "the pin moved");
    }
}

/// Polymorphic/instance update sources (`{ Synonym.zero with }`, `{ pi.instSMul with }`)
/// instantiate leading implicit and instance binders, and `maxSynthPendingDepth` is honored.
#[test]
fn polymorphic_update_sources_and_max_synth_pending_depth_match_pin() {
    let Some(lib) = pinned_lib() else { return };
    let root = workspace();
    let program = r#"prelude
import Init.Core
class AddCommGroup (α : Type) extends Zero α where
class Ring (α : Type) extends Zero α, AddCommGroup α
class Module (R : Type) (M : Type) [Zero R] [Zero M] where
instance (R : Type) [Zero R] : Module R R := ⟨⟩
structure Submodule (R : Type) (M : Type) [Zero R] [Zero M] [Module R M] : Type where
class HasQuotient (A : outParam <| Type) (B : Type) where
  quotient' : B → Type
instance Submodule.hasQuotient {R : Type} {M : Type} [Ring R] [AddCommGroup M]
  [Module R M] : HasQuotient M (Submodule R M) := ⟨fun _ => M⟩
def Synonym (M : Type) [Zero M] := M
instance Synonym.zero {G : Type} [Zero G] : Zero (Synonym G) := ⟨(Zero.zero : G)⟩
instance Synonym.addCommGroup {G : Type} [AddCommGroup G] : AddCommGroup (Synonym G) :=
  { Synonym.zero with }
instance Synonym.module (M : Type) {R : Type} [Zero R] [Zero M] [Module R M] :
    Module R (Synonym M) := { }
variable (R : Type) [Ring R]
set_option maxSynthPendingDepth 2 in
#synth HasQuotient (Synonym (Synonym R)) (Submodule R (Synonym (Synonym R)))
#synth HasQuotient (Synonym (Synonym R)) (Submodule R (Synonym (Synonym R)))
"#;
    let (code, stdout, stderr) = ours(&lib, &root, program);
    assert_eq!(
        (code, stdout.as_str()),
        (Some(0), "Submodule.hasQuotient\nSubmodule.hasQuotient\n"),
        "stderr: {stderr}"
    );
    if let Some((pin_code, pin_stdout)) = pinned(&lib, &root.join("Diamonds.lean")) {
        assert_eq!(
            (pin_code, pin_stdout.as_str()),
            (0, "Submodule.hasQuotient\nSubmodule.hasQuotient\n"),
            "the pin moved"
        );
    }
}

/// Inherited default override referencing a newly declared field whose type mentions
/// a parent field via its generated projection function (upstream `tests/elab/3150.lean`).
#[test]
fn inherited_default_override_after_projection_fn_reduction_matches_pin() {
    let Some(lib) = pinned_lib() else { return };
    if !lib.join("Init/Data/Zero.olean").is_file() {
        return;
    }
    let root = workspace();
    let program = r#"prelude
import Init.Core
import Init.Data.Zero
variable (R A : Type) [One R] [One A]

class OneHom where
  toFun : R → A
  map_one : toFun One.one = One.one

structure Subone where
  mem : R → Prop
  one_mem : mem One.one

structure Subalgebra [OneHom R A] : Type extends Subone A where
  algebraMap_mem : ∀ r : R, mem (OneHom.toFun r)
  one_mem := OneHom.map_one (R := R) (A := A) ▸ algebraMap_mem One.one

example [OneHom R A] : Subalgebra R A where
  mem _ := True
  algebraMap_mem _ := True.intro
"#;
    let (code, stdout, stderr) = ours(&lib, &root, program);
    assert_eq!((code, stdout.as_str()), (Some(0), ""), "stderr: {stderr}");
    if let Some((pin_code, pin_stdout)) = pinned(&lib, &root.join("Diamonds.lean")) {
        assert_eq!((pin_code, pin_stdout.as_str()), (0, ""), "the pin moved");
    }
}
