//! Per-declaration `declaration uses \`sorry\`` warnings (vendored `Lean/AddDecl.lean`,
//! `Lean/Elab/PreDefinition/Main.lean:331-337`, `Lean/Elab/PreDefinition/WF/Main.lean:82-94`,
//! `Lean/Elab/PreDefinition/Structural/Main.lean`; bead `fln-sorry-warning-per-declaration-zzlc`).
//!
//! Every program runs through BOTH our drop-in `lean` and the pinned `lean` v4.32.0
//! in the same test, comparing exit codes and stdout byte-for-byte.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

const HEADER: &str = "\
prelude
import Init.WF
import Init.Data.Nat.Basic
import Init.Data.Nat.Lemmas
import Init.Tactics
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
        .filter(|lib| lib.join("Init/Data/Nat/Lemmas.olean").is_file());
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
        "fln-sorry-warnings-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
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

#[test]
fn per_declaration_sorry_warnings_match_the_pin_byte_for_byte() {
    let Some(lib) = pinned_toolchain() else {
        return;
    };
    let root = workspace();

    // 1. Bead cases (`k`, `k2`, `k3`), doc-comment WF (`kdoc`), Prop-valued WF (`pred`),
    //    Prop-typed WF def (`prop_wf`), explicit `termination_by` WF (`kwf`), plain / theorem /
    //    example / partial / non-recursive match / structure with two sorry defaults, `warn.sorry false`,
    //    and mutual blocks (non-recursive, structural, WF).
    let shapes = "\
def plain (n : Nat) : Nat := sorry
theorem thm (n : Nat) : n = n := sorry
example (n : Nat) : Nat := sorry

def k (n : Nat) : Nat := if h : n = 0 then 0 else k (n - 1)
decreasing_by sorry

/-- doc -/
def kdoc (n : Nat) : Nat := if h : n = 0 then 0 else kdoc (n - 1)
decreasing_by sorry

def pred (n : Nat) : Prop := if h : n = 0 then True else pred (n - 1)
decreasing_by sorry

def prop_wf (n : Nat) : n = n := if h : n = 0 then rfl else
  let _h := prop_wf (n - 1)
  rfl
decreasing_by sorry

def kwf (n : Nat) : Nat := if h : n = 0 then sorry else kwf (n - 1)
termination_by n

def k2 (n : Nat) : Nat := if h : n = 0 then sorry else k2 (n - 1)

def k3 : Nat → Nat
  | 0 => sorry
  | n+1 => k3 n

partial def p1 (n : Nat) : Nat := sorry

def match_nonrec : Nat → Nat
  | 0 => sorry
  | n+1 => n

structure TwoDefaults where
  x : Nat := sorry
  y : Nat := sorry

theorem struct_thm : (n : Nat) → n = n
  | 0 => sorry
  | n+1 =>
    let _h := struct_thm n
    rfl

set_option warn.sorry false in
def silenced : Nat → Nat
  | 0 => sorry
  | n+1 => silenced n

mutual
def nonrec1 : Nat := sorry
def nonrec2 : Nat := sorry
end

mutual
def m1 : Nat → Nat
  | 0 => sorry
  | n+1 => m2 n
def m2 : Nat → Nat
  | 0 => 0
  | n+1 => m1 n
end

mutual
def w1 (n : Nat) : Nat := if n = 0 then 0 else w2 (n - 1)
termination_by n
decreasing_by sorry
def w2 (n : Nat) : Nat := if n = 0 then 0 else w1 (n - 1)
termination_by n
decreasing_by sorry
end

noncomputable def nc_struct : Nat → Nat
  | 0 => sorry
  | n+1 => nc_struct n

noncomputable def nc_wf (n : Nat) : Nat := if h : n = 0 then sorry else nc_wf (n - 1)
termination_by n

noncomputable def nc_wf_dec (n : Nat) : Nat := if h : n = 0 then 0 else nc_wf_dec (n - 1)
decreasing_by sorry

noncomputable def manual_wf (n : Nat) : Nat :=
  WellFounded.fix (C := fun _ => Nat) Nat.lt_wfRel.wf (fun _ _ => sorry) n

mutual
def wa (n : Nat) : Nat := if h : n = 0 then 0 else wb (n - 1)
termination_by n
def wb (n : Nat) : Nat := if h : n = 0 then sorry else wa (n - 1)
termination_by n
end

mutual
def s1 : Nat := 0
def x.s1 : Nat := sorry
end
";
    let (ours, pinned) = outputs_under(&lib, &root, "sorry_shapes", HEADER, shapes);
    assert_eq!(ours, pinned, "sorry_shapes mismatch");
    assert_eq!(ours.matches("declaration uses `sorry`").count(), 43);

    // 2. Upstream `tests/elab/1237.lean` (`dec_subtree`: 3 warnings at `dec_subtree`).
    let elab_1237 = "\
inductive Tree (α : Type) : Type where
| leaf : Tree α
| node (t : Tree α) (f : Tree α) : Tree α

inductive Subtree : Tree α → Tree α → Prop where
| left_head  (t f : Tree α) : Subtree t (Tree.node t f)
| right_head (t f : Tree α) : Subtree f (Tree.node t f)

def dec_subtree (n m : Tree α) : Decidable (Subtree n m) :=
  match n, m with
  | .leaf, .node t f =>
    let ht := dec_subtree .leaf t
    let hf := dec_subtree .leaf f
    match ht, hf with
    | .isFalse ht, .isFalse hf => .isFalse (fun h =>
      match h with
      | .left_head _ _ => sorry
      | _ => sorry
    )
    | _, _ => sorry
  | _, _ => sorry
";
    let (ours, pinned) = outputs_under(&lib, &root, "elab_1237", HEADER, elab_1237);
    assert_eq!(ours, pinned, "1237.lean mismatch");
    assert_eq!(ours.matches("declaration uses `sorry`").count(), 3);
}
