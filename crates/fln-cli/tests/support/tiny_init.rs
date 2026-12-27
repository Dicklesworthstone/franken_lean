//! A small `Init`, built by the installed `lake`, for tests whose documents have no `prelude`.
//!
//! Such a file imports `Init`, as at the pin. The real library is large and absent from most CI
//! machines, and these tests are about the commands and the editor, not about `Init`. This one
//! has `Nat` and its literals, `Bool`, `String`, `Eq` and `And`, and `PUnit`, without which an
//! inductive type gets no `casesOn`. The pinned `lean` accepts it, but for a linter's warning.
#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

const INIT: &str = r#"prelude
universe u v
set_option genCtorIdx false
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit
inductive True : Prop where
  | intro : True
inductive False : Prop
def Not (a : Prop) : Prop := a → False
structure And (a b : Prop) : Prop where
  intro ::
  left : a
  right : b
inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a
@[match_pattern] def rfl {α : Sort u} {a : α} : Eq a a := Eq.refl a
inductive Bool : Type where
  | false : Bool
  | true : Bool
export Bool (false true)
inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat
class OfNat (α : Type u) (_ : Nat) where
  ofNat : α
@[default_instance 100]
instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n
inductive List (α : Type u) where
  | nil : List α
  | cons (head : α) (tail : List α) : List α
structure Char where
  val : Nat
structure String where
  data : List Char
"#;

/// Variables for a command that should find this `Init` and keep its own import records.
/// Set `LEAN_PATH` after these to add other libraries.
pub fn environment() -> [(&'static str, PathBuf); 2] {
    let package = package();
    [
        ("LEAN_PATH", package.join(".lake/build/lib/lean")),
        ("FLN_IMPORT_REUSE_DIR", package.join("records")),
    ]
}

/// Built once for each test process, inside cargo's target directory.
fn package() -> &'static Path {
    static PACKAGE: OnceLock<PathBuf> = OnceLock::new();
    PACKAGE.get_or_init(|| {
        let package = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("fln-tiny-init-{}", std::process::id()));
        std::fs::create_dir_all(&package).unwrap();
        std::fs::write(
            package.join("lakefile.toml"),
            "name = \"tiny\"\n[[lean_lib]]\nname = \"Init\"\n",
        )
        .unwrap();
        std::fs::write(package.join("Init.lean"), INIT).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_lake"))
            .arg("--dir")
            .arg(&package)
            .args(["build", "+Init:olean"])
            .env("LEAN_PATH", package.join("no-imports"))
            .env("FLN_IMPORT_REUSE_DIR", package.join("records"))
            .output()
            .unwrap();
        assert!(output.status.success(), "build the small Init: {output:?}");
        package
    })
}
