//! `trace.Meta.Tactic.simp.rewrite` and `trace.Meta.Tactic.simp.discharge`
//! (vendored `Lean/Meta/Tactic/Simp.lean:28-29`, `Rewrite.lean:33-38, 149-151`,
//! `Main.lean:241`, `Lean/Message.lean:386-405`; bead `fln-trace-options-cz38`).
//!
//! Every positive program runs through BOTH our drop-in `lean` and pinned `lean` v4.32.0
//! in the same test, comparing exit codes and stdout byte-for-byte. Unmodeled simp calls
//! with tracing enabled are checked for honest fail-closed capability refusal (exit 5).
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

const HEADER: &str = "\
prelude
import Init.Core
import Init.SimpLemmas
import Init.Tactics
import Init.BinderNameHint
";

fn pinned_toolchain() -> Option<PathBuf> {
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
        .filter(|lib| lib.join("Init/Tactics.olean").is_file());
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
        "fln-simp-traces-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

fn run_both(lib: &Path, root: &Path, name: &str, header: &str, program: &str) -> (String, String) {
    let entry = format!("{name}.lean");
    std::fs::write(root.join(&entry), format!("{header}{program}")).unwrap();
    let run = |binary: &Path| {
        let output = Command::new(binary)
            .arg("-j1")
            .arg(&entry)
            .current_dir(root)
            .env("LEAN_PATH", lib)
            .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
            .output()
            .expect("run lean");
        assert_eq!(
            output.status.code(),
            Some(0),
            "{name}: {}\nstdout:\n{}\nstderr:\n{}",
            binary.display(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).expect("UTF-8 output")
    };
    let pinned = lib
        .parent()
        .and_then(Path::parent)
        .map(|toolchain| toolchain.join("bin/lean"))
        .filter(|lean| lean.is_file())
        .expect("pinned lean binary beside lib/lean");
    let ours = run(Path::new(env!("CARGO_BIN_EXE_lean")));
    let theirs = run(&pinned);
    (ours, theirs)
}

#[test]
fn simp_rewrite_and_discharge_traces_match_the_pin_byte_for_byte() {
    let Some(lib) = pinned_toolchain() else {
        return;
    };
    let root = workspace();

    // 1. Upstream `tests/elab/simpCacheTest.lean` (verbatim bodies).
    let simp_cache_test = "\
axiom testSorry : α
opaque a : Nat
opaque b : Nat
opaque c : Nat
opaque f : Nat → Nat
opaque P : Nat → Prop
theorem ab : a = b := testSorry
theorem bc : b = c := testSorry
theorem ba : b = a := testSorry
theorem fafb : f a = f b := testSorry

set_option trace.Meta.Tactic.simp.rewrite true

/--
trace: [Meta.Tactic.simp.rewrite] bc:1000:
      b
    ==>
      c
[Meta.Tactic.simp.rewrite] h:1000:
      P c
    ==>
      True
[Meta.Tactic.simp.rewrite] ab:1000:
      a
    ==>
      b
[Meta.Tactic.simp.rewrite] h:1000:
      P c
    ==>
      True
[Meta.Tactic.simp.rewrite] and_self:1000:
      True ∧ True
    ==>
      True
-/
#guard_msgs in
example (h : P c) : P b ∧ P a := by simp [ab, bc, h]

/--
trace: [Meta.Tactic.simp.rewrite] ab:1000:
      a
    ==>
      b
[Meta.Tactic.simp.rewrite] bc:1000:
      b
    ==>
      c
[Meta.Tactic.simp.rewrite] h:1000:
      P c
    ==>
      True
[Meta.Tactic.simp.rewrite] h:1000:
      P c
    ==>
      True
[Meta.Tactic.simp.rewrite] and_self:1000:
      True ∧ True
    ==>
      True
-/
#guard_msgs in
example (h : P c) : P a ∧ P b := by simp [ab, bc, h]
";
    let (ours, pinned) = run_both(&lib, &root, "simpCacheTest", HEADER, simp_cache_test);
    assert_eq!(ours, pinned, "simpCacheTest mismatch");
    assert_eq!(ours, "", "simpCacheTest #guard_msgs must be silent");

    // 2. Upstream `tests/elab/790.lean` (class diamond + simp rewrite trace).
    let elab_790 = "\
class Vec (X : Type) extends Add X, Inhabited X

class Vec' (X : Type) extends Vec X

def differential {X Y : Type} [Vec X] [Vec Y] (f : X → Y) (x dx : X) : Y := f dx

@[simp]
theorem differential_of_linear {X Y : Type} [Vec X] [Vec Y] (f : X → Y) (x dx : X)
        : differential f x dx = f dx := by simp[differential]

example {X Y : Type} [Vec X] [Vec Y] (f : X → Y) (x dx : X)
        : differential f x dx = f dx := by simp

instance : Vec Nat := ⟨⟩
instance : Vec' Nat := ⟨⟩

set_option trace.Meta.Tactic.simp.rewrite true
/--
trace: [Meta.Tactic.simp.rewrite] differential_of_linear:1000:
      differential f x dx
    ==>
      f dx
[Meta.Tactic.simp.rewrite] eq_self:1000:
      f dx = f dx
    ==>
      True
-/
#guard_msgs in
example {Y : Type} [Vec Y] (f : Nat → Y) (x dx : Nat)
        : @differential _ _ Vec'.toVec _ f x dx = f dx :=
  by simp
";
    let (ours, pinned) = run_both(&lib, &root, "elab_790", HEADER, elab_790);
    assert_eq!(ours, pinned, "790.lean mismatch");

    // 3. Upstream `tests/elab/1815.lean` (perm rejected + accepted perm rewrite).
    let elab_1815 = "\
variable {α : Type _} [Mul α] [Inhabited α]

abbrev Left (a : α) : α := a * default
abbrev Right (a : α): α := default * a

theorem mul_comm (a b : α) : a * b = b * a := sorry

set_option trace.Meta.Tactic.simp.rewrite true
/--
trace: [Meta.Tactic.simp.rewrite] mul_comm:1000:perm, perm rejected Left a ==> default * a
[Meta.Tactic.simp.rewrite] mul_comm:1000:perm:
      Right a
    ==>
      a * default
[Meta.Tactic.simp.rewrite] mul_comm:1000:perm, perm rejected a * default ==> default * a
[Meta.Tactic.simp.rewrite] eq_self:1000:
      Left a = a * default
    ==>
      True
-/
#guard_msgs in
example (a : α) : Left a = Right a := by
  simp [mul_comm]
";
    let (ours, pinned) = run_both(&lib, &root, "elab_1815", HEADER, elab_1815);
    assert_eq!(ours, pinned, "1815.lean mismatch");

    // 4. Upstream `tests/elab/3257.lean` (autoParam discharge + nested rewrite trace; header
    //    `autoParam` syntax produces the identical `autoParam T bar._auto_1` type at the pin).
    let elab_3257 = "\
structure T : Prop
structure U : Prop

theorem foo : T → U := λ _ => {}
theorem bar (_ : T := by trivial) : U := {}

example : U := by
  fail_if_success simp
  sorry

example : U := by
  simp [foo, T.mk]

/--
trace: [Meta.Tactic.simp.discharge] ✅️ bar discharge ✅️
      autoParam T bar._auto_1
  [Meta.Tactic.simp.rewrite] T.mk:1000:
        T
      ==>
        True
[Meta.Tactic.simp.rewrite] bar:1000:
      U
    ==>
      True
-/
#guard_msgs in
example : U := by
  set_option trace.Meta.Tactic.simp.discharge true in
  set_option trace.Meta.Tactic.simp.rewrite true in
  simp [bar, T.mk]
";
    let (ours, pinned) = run_both(&lib, &root, "elab_3257", HEADER, elab_3257);
    assert_eq!(ours, pinned, "3257.lean mismatch");

    // 5. Upstream `tests/elab/binderNameHintSimp.lean` (pre theorem + unfold + dsimp).
    let binder_hint = "\
set_option linter.unusedSimpArgs false

def x : Nat := 0
def y : Nat := 0
def z : Nat := 0

set_option trace.Meta.Tactic.simp.rewrite true

/--
trace: [Meta.Tactic.simp.rewrite] ↓ binderNameHint.eq_1:1000:
      binderNameHint x y z
    ==>
      z
[Meta.Tactic.simp.rewrite] unfold z, z ==> 0
[Meta.Tactic.simp.rewrite] eq_self:1000:
      0 = 0
    ==>
      True
-/
#guard_msgs in
example : binderNameHint x y z = 0 := by
  simp [x, y, z]

/--
trace: [Meta.Tactic.simp.rewrite] ↓ binderNameHint.eq_1:1000:
      binderNameHint x y z
    ==>
      z
[Meta.Tactic.simp.rewrite] unfold z, z ==> 0
-/
#guard_msgs in
example : binderNameHint x y z = 0 := by
  dsimp [x, y, z]
";
    let (ours, pinned) = run_both(&lib, &root, "binderNameHintSimp", HEADER, binder_hint);
    assert_eq!(ours, pinned, "binderNameHintSimp mismatch");
    assert_eq!(ours, "", "binderNameHintSimp #guard_msgs must be silent");

    // 6. Upstream `tests/elab/973.lean` + raw stdout interactions (flat vs nested discharge,
    //    reversed rules, multiple simp calls + trace_state, maxDischargeDepth, and non-simp
    //    declarations under file-scope trace options).
    let interactions = "\
section
universe u
variable {α : Sort u} {p : α → Prop}

@[simp]
theorem Subtype.coe_mk (x : α) (h : p x) : (Subtype.mk x h).val = x :=
  rfl

example (x : Nat) (h : x > 0) : (Subtype.mk x h).val = x := by
  simp
end

set_option trace.Meta.Tactic.simp.discharge true in
example : True := by simp

opaque P : Nat → Prop
opaque Q : Nat → Prop
opaque f : Nat → Nat
theorem fp (h : P x) : f x = x := sorry
theorem fq (h : Q x) : f x = x := sorry
def g (x : Nat) : Nat := x

-- rewrite=true, discharge=false: child rewrite inside discharge prints flat
set_option trace.Meta.Tactic.simp.rewrite true in
example (h : P 0) : f 0 = 0 := by simp [fq, fp, h]

-- discharge=true, rewrite=false: failed and succeeded discharge nodes
set_option trace.Meta.Tactic.simp.discharge true in
example (h : P 0) : f 0 = 0 := by simp [fq, fp, h]

-- both=true: child rewrite indented under discharge node
set_option trace.Meta.Tactic.simp.discharge true in
set_option trace.Meta.Tactic.simp.rewrite true in
example (h : P 0) : f 0 = 0 := by simp [fq, fp, h]

-- reversed local hypothesis and unfold with argument
set_option trace.Meta.Tactic.simp.rewrite true in
example (a b : Nat) (h : a = b) : g b = a := by simp [← h, g]

-- multiple simp calls interleaved with trace_state inside #guard_msgs
opaque a : Nat
opaque b : Nat
opaque c : Nat
theorem ab : a = b := sorry
theorem bc : b = c := sorry

/--
trace: [Meta.Tactic.simp.rewrite] ab:1000:
      a
    ==>
      b
---
trace: ⊢ b = c
---
trace: [Meta.Tactic.simp.rewrite] bc:1000:
      b
    ==>
      c
[Meta.Tactic.simp.rewrite] eq_self:1000:
      c = c
    ==>
      True
-/
#guard_msgs in
set_option trace.Meta.Tactic.simp.rewrite true in
example : a = c := by
  simp [ab]
  trace_state
  simp [bc]

-- maxDischargeDepth under try simp
opaque R : Nat → Prop
theorem r1 (h : R (x + 1)) : R x := sorry
set_option trace.Meta.Tactic.simp.discharge true in
example : R 0 := by
  try simp [r1]
  sorry

-- file-scope trace option must not disturb plain structures/defs without simp
set_option trace.Meta.Tactic.simp.rewrite true
structure Box where
  val : Nat
def plainDef (n : Nat) : Nat := n
";
    let (ours, pinned) = run_both(&lib, &root, "interactions", HEADER, interactions);
    assert_eq!(ours, pinned, "interactions mismatch");
    assert!(ours.contains("[Meta.Tactic.simp.discharge] ✅️ fq discharge ❌️"));
    assert!(ours.contains("[Meta.Tactic.simp.discharge] ✅️ r1 discharge ❌️ max depth"));
    assert!(ours.contains("[Meta.Tactic.simp.rewrite] ← h:1000:"));
    assert!(ours.contains("[Meta.Tactic.simp.rewrite] unfold g, g b ==> b"));

    // 7. Fail-closed control: an unmodeled simp call (`ite`) with tracing enabled must refuse
    //    with capability exit 5 rather than silently emitting empty trace output.
    let unmodeled = root.join("unmodeled_trace.lean");
    std::fs::write(
        &unmodeled,
        format!(
            "{HEADER}\
set_option trace.Meta.Tactic.simp.rewrite true in
example : (if True then 1 else 2) = 1 := by simp
"
        ),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg("-j1")
        .arg(&unmodeled)
        .current_dir(&root)
        .env("LEAN_PATH", &lib)
        .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
        .output()
        .expect("run lean on unmodeled trace");
    assert_eq!(
        output.status.code(),
        Some(5),
        "unmodeled simp trace must refuse with capability exit 5\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
