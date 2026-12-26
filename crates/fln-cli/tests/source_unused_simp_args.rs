//! `linter.unusedSimpArgs` (vendored `src/Lean/Linter/UnusedSimpArgs.lean`,
//! `src/Lean/Elab/Tactic/Simp.lean:675-818`, `src/Lean/Util/Diff.lean`,
//! `src/Lean/Meta/Hint.lean`; bead `fln-unused-simp-args-linter-fdk7`).
//!
//! Every program runs through BOTH our drop-in `lean` and the pinned `lean` v4.32.0
//! in the same test, comparing exit codes and stdout byte-for-byte.
#![forbid(unsafe_code)]
use fln_core::scratch::ScratchRoot;
use std::path::{Path, PathBuf};
use std::process::Command;

const HEADER: &str = "\
prelude
import Init.Tactics
import Init.Data.Nat.Basic
import Init.PropLemmas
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
        .filter(|lib| lib.join("Init/Data/Nat/Basic.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "the pinned Reference library is required"
    );
    if lib.is_none() {
        eprintln!("SKIP: pinned Reference lib/lean absent");
    }
    lib
}

fn workspace() -> ScratchRoot {
    ScratchRoot::suite("unused-simp-args").unwrap()
}

fn outputs_under(
    lib: &Path,
    root: &Path,
    name: &str,
    header: &str,
    program: &str,
) -> (String, String) {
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

/// One workspace so the `Init` import closure is admitted once into `FLN_IMPORT_REUSE_DIR`
/// and reused across every pin-differential case.
#[test]
fn unused_simp_args_matches_the_pin_byte_for_byte() {
    let Some(lib) = pinned_toolchain() else {
        return;
    };
    let root = workspace();

    // 1. Upstream `tests/elab/968.lean`, `tests/elab/simpRwBug.lean`, and `tests/elab/12559.lean`.
    let upstream_cases = "\
-- 968.lean (including `(have x := p; x)` zeta-have reduction)
example (p q r : Prop) : (p ∧ q ∧ r)
                       = (r ∧ p ∧ q) :=
by simp only [and_comm, and_left_comm, and_assoc]

example (p q r : Prop) : ((have x := p; x) ∧ (have x := q; x) ∧ (have x := r; x))
                       = ((have x := r; x) ∧ (have x := p; x) ∧ (have x := q; x)) :=
by simp only [and_comm, and_left_comm, and_assoc]

-- simpRwBug.lean
section
open Nat
theorem add_assoc (m n k : Nat) : m + n + k = m + (n + k) :=
  Nat.recOn (motive := fun k => m + n + k = m + (n + k)) k rfl (fun k ih => by simp [Nat.add_assoc, ih]; done)
end

-- 12559.lean (`#guard_msgs` + `simp [False]` + `linter.all false`)
section
set_option linter.unusedSimpArgs true

/--
warning: This simp argument is unused:
  False

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
-/
#guard_msgs in
example : True := by simp [False]
end

section
set_option linter.all false in
example : True := by simp [False]
end
";
    let (ours, pinned) = outputs_under(&lib, &root, "upstream_cases", HEADER, upstream_cases);
    assert_eq!(ours, pinned, "upstream_cases mismatch");
    assert_eq!(ours.matches("This simp argument is unused:").count(), 3);

    // 2. Arrows (`←` / `<-`), locations, `-foo`, `*`, def/`let` unfolding, `<;>` OR-merging,
    //    command/tactic/all option scoping, linter order, `sorry`, and macro exclusion.
    let shapes_and_control = "\
def dbl (x : Nat) : Nat := x + x

theorem t_inv_ascii (a b : Nat) (h : a = b) : a = b := by
  simp [<- Nat.add_comm, h]

theorem t_inv_unicode (a b : Nat) (h : a = b) : a = b := by
  simp [← Nat.add_comm, h]

theorem t_rem_ascii (a b : Nat) (h : b = a) : a = b := by
  simp [Nat.add_comm, <- h]

theorem t_erase_and_shared_prefix (a : Nat) : a + 0 = a := by
  simp [-Nat.add_zero, Nat.add_comm, Nat.add_zero]

theorem t_location_only (p : Prop) (h : True ∧ p) : p := by
  simp only [Nat.add_comm, true_and] at h
  exact h

theorem t_location_turnstile (a : Nat) (h : a = a) : a = a := by
  simp [Nat.add_comm] at h |-

theorem t_star_not_warned (a b : Nat) (h : a = b) : a = b := by
  simp [*, Nat.add_comm]

theorem t_defn_used_and_unused (x : Nat) : dbl x = x + x := by
  simp [dbl, Nat.add_comm]

theorem t_let_used_and_unused (x : Nat) :
    let y := x + 0
    y = x := by
  intro y
  simp [y, Nat.add_comm]

theorem or_merge_all_used (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> simp [hp, hq]

theorem or_merge_one_unused (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> simp [hp, hq, Nat.add_comm]

set_option linter.unusedSimpArgs false in
theorem opt_cmd_off (a : Nat) : a + 0 = a := by
  simp [Nat.add_comm]

theorem opt_tactic_off (a : Nat) : a + 0 = a := by
  set_option linter.unusedSimpArgs false in
  simp [Nat.add_comm]

section
set_option linter.all false
theorem opt_all_off (a : Nat) : a + 0 = a := by
  simp [Nat.add_comm]
set_option linter.unusedSimpArgs true
theorem opt_all_off_explicit_on (a : Nat) : a + 0 = a := by
  simp [Nat.add_comm]
end

theorem order_unused_var_before_unused_simp (a unused_var : Nat) : a + 0 = a := by
  simp [Nat.add_comm]

theorem sorry_still_lints_unused_simp (a : Nat) (p : Prop) : a + 0 = a ∧ p :=
  And.intro (by simp [Nat.add_comm]) sorry

macro \"my_simp\" : tactic => `(tactic| simp [Nat.add_comm])
theorem from_macro (a : Nat) : a + 0 = a := by
  my_simp
";
    let (ours, pinned) = outputs_under(
        &lib,
        &root,
        "shapes_and_control",
        HEADER,
        shapes_and_control,
    );
    assert_eq!(ours, pinned, "shapes_and_control mismatch");
    assert_eq!(ours.matches("This simp argument is unused:").count(), 13);
    assert_eq!(
        ours.matches("Simp arguments with `←` have the additional effect")
            .count(),
        2
    );
    assert!(ours.contains("Variable name `unused_var` is not explicitly referenced."));
    assert!(ours.contains("declaration uses `sorry`"));

    // 3. Module file public theorem (body elaborates in private_scope).
    let mod_program = "\
public theorem pub_unused (a : Nat) : a + 0 = a := by
  simp [Nat.add_comm]
";
    let (ours, pinned) = outputs_under(
        &lib,
        &root,
        "module_pub",
        "module\nprelude\npublic import Init.Data.Nat.Basic\n",
        mod_program,
    );
    assert_eq!(ours, pinned, "module public theorem mismatch");
    assert_eq!(ours.matches("This simp argument is unused:").count(), 1);

    // 4. Unfolding a recursive definition: the lemma beside it is unused, as the pin says.
    let recursive = "\
def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n

theorem unfolds_rec : countdown 0 = 0 := by
  simp [countdown, Nat.add_comm]
";
    let (ours, pinned) = outputs_under(&lib, &root, "recursive", HEADER, recursive);
    assert_eq!(ours, pinned, "recursive unfolding mismatch");
    assert_eq!(ours.matches("This simp argument is unused:").count(), 1);

    // 5. A goal the lint does not follow (a `match` split by `cases`): it says nothing, where
    //    the pin warns. A missing warning, never an invented one.
    let unmodeled = "\
theorem unmodeled_match (b : Bool) (p q : Prop) (hp : p) (hq : q) :
    match b with | true => p | false => q := by
  cases b <;> simp [hp, hq, Nat.add_comm]
";
    let (ours, pinned) = outputs_under(&lib, &root, "unmodeled_match", HEADER, unmodeled);
    assert!(
        ours.is_empty(),
        "a goal the lint does not follow must stay silent rather than invent a warning:\n{ours}"
    );
    assert_eq!(pinned.matches("This simp argument is unused:").count(), 1);
}

/// A call whose default set the source has not changed takes its rules from a table that all such
/// calls share; a `[local simp]` rule makes every call build its own list again. The rule here
/// says nothing about any goal, so both ways have to give the pin's warnings.
#[test]
fn a_shared_default_set_gives_the_warnings_of_one_built_for_the_call() {
    let Some(lib) = pinned_toolchain() else {
        return;
    };
    let root = workspace();
    let program = "\
inductive Unrelated : Prop where
  | intro : Unrelated
theorem unrelated : Unrelated := .intro
MARK
def double (n : Nat) : Nat := n + n
@[simp] theorem double_zero : double 0 = 0 := rfl
theorem erases (a : Nat) (h : a = 3) : a + 0 = 3 := by
  simp [-Nat.add_eq, h, Nat.mul_comm]
theorem erases_needed (a b : Nat) (h : a + 0 = b) : a + 0 = b := by
  simp [-Nat.add_zero, h, Nat.add_comm]
theorem names_default (a b : Nat) (h : a = b) : a + 0 = b := by
  simp [Nat.add_zero, h]
theorem names_own (a : Nat) : double 0 + a = a := by
  simp [double_zero, double]
theorem unfolds (a : Nat) : double a = a + a := by
  simp [double, double_zero, Nat.add_assoc]
theorem with_star (a b : Nat) (h : a = b) (k : b = 2) : a + 0 = 2 := by
  simp [*, Nat.mul_comm]
theorem props (p q : Prop) (hp : p) : (p ∧ True) ∨ q := by
  simp [hp, and_comm, or_comm]
theorem conditional (p q : Prop) (hq : q) : p → q := by
  simp [hq, imp_self]
theorem reversed (a b c : Nat) (h : a = b) : b + c = a + c := by
  simp [← h, Nat.mul_comm]
theorem again (a : Nat) (h : a = 3) : a + 0 = 3 := by
  simp [h, Nat.mul_comm]
theorem erases_own (a : Nat) : double 0 + a = a := by
  simp [-double_zero, double, Nat.mul_comm]
";
    let shared = program.replace("MARK", "-- the default set as it is");
    let own = program.replace("MARK", "attribute [local simp] unrelated");
    let (ours_shared, pinned) = outputs_under(&lib, &root, "default_set", HEADER, &shared);
    assert_eq!(ours_shared, pinned, "with the shared default set");
    let (ours_own, pinned) = outputs_under(&lib, &root, "changed_set", HEADER, &own);
    assert_eq!(ours_own, pinned, "with a default set of the call's own");
    assert_eq!(
        ours_shared.replace("default_set.lean", "changed_set.lean"),
        ours_own
    );
    assert!(ours_shared.matches("This simp argument is unused:").count() >= 10);
}
