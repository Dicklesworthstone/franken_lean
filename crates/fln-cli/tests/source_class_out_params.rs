//! A class parameter that is neither an `outParam` nor instance-implicit may not mention an earlier
//! `outParam`: the pin's `checkOutParam` (vendored `src/Lean/Class.lean`), which `addClass` runs on
//! every new class. Through the installed drop-in `lean`, over `prelude` + `import Init.Core`.
//! The same programs run through the pinned binary when it is present. The refused ones
//! exercise the pin's `tests/elab_fail/classBadOutParam.lean` in both structure-class syntaxes,
//! the class-inductive syntax, and a parameter typed by an earlier `outParam`.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

const HEADER: &str = "prelude\nimport Init.Core\n";

const ACCEPTED: &[(&str, &str)] = &[
    (
        "both_out_paren",
        "class C2 (x : outParam Nat) (y : outParam { n : Nat // n > x }) (α : Type) :=\n(val : α)\n",
    ),
    (
        "both_out_where",
        "class C2 (x : outParam Nat) (y : outParam { n : Nat // n > x }) (α : Type) where\n  val : α\n",
    ),
    (
        "instance_implicit",
        "class D (α : Type) (β : outParam Type) [Inhabited β] where\n  f : α → β\n",
    ),
    (
        "unrelated",
        "class E (x : outParam Nat) (α : Type) where\n  val : α\n",
    ),
    (
        "typed_by_out",
        "class G (β : outParam Type) (b : outParam β) where\n  val : Nat\n",
    ),
    (
        "structure",
        "structure S (x : outParam Nat) (y : { n : Nat // n > x }) where\n  val : Nat\n",
    ),
    (
        "class_inductive_witness",
        "universe u\nclass inductive NativeWitness (α : Sort u) : Prop where\n  | intro (value : α) : NativeWitness α\nexample {α : Sort u} [NativeWitness α] : NativeWitness α := inferInstance\ninstance : NativeWitness Nat := .intro 7\nexample : NativeWitness Nat := inferInstance\n",
    ),
    (
        "class_inductive_decision",
        "class inductive NativeDecision (p : Prop) : Type where\n  | no (proof : Not p) : NativeDecision p\n  | yes (proof : p) : NativeDecision p\ninstance : NativeDecision True := .yes True.intro\nexample : NativeDecision True := inferInstance\nnoncomputable def decisionValue {p : Prop} [answer : NativeDecision p] : Bool :=\n  match answer with\n  | .no _ => false\n  | .yes _ => true\n",
    ),
    (
        "class_inductive_out",
        "class inductive NativeOutput (α : Type) (β : outParam Type) where\n  | mk (value : β) : NativeOutput α β\ninstance : NativeOutput Nat Bool := .mk true\nexample : NativeOutput Nat Bool := inferInstance\n",
    ),
    (
        "class_inductive_typed_by_out",
        "class inductive NativeIndexedOutput (β : outParam Type) (b : outParam β) where\n  | mk : NativeIndexedOutput β b\n",
    ),
];

/// The class name's column on line 3, where the pin reports the refusal, and the program.
const REFUSED: &[(&str, usize, &str)] = &[
    (
        "dependent_paren",
        6,
        "class C1 (x : outParam Nat) (y : { n : Nat // n > x }) (α : Type) :=\n(val : α)\n",
    ),
    (
        "dependent_where",
        6,
        "class C1 (x : outParam Nat) (y : { n : Nat // n > x }) (α : Type) where\n  val : α\n",
    ),
    (
        "typed_by_regular",
        6,
        "class F (β : outParam Type) (b : β) where\n  val : Nat\n",
    ),
    (
        "class_inductive_dependent_regular",
        16,
        "class inductive NativeInvalidOutput (β : outParam Type) (b : β) where\n  | mk : NativeInvalidOutput β b\n",
    ),
];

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
        "fln-class-out-params-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

type Run = (i32, String, String);

/// The drop-in `lean` on `HEADER` + `program`, and the pinned binary when present: each exit code,
/// stdout and stderr.
fn run(lib: &Path, root: &Path, name: &str, program: &str) -> (Run, Option<Run>) {
    let entry = root.join(format!("{name}.lean"));
    std::fs::write(&entry, format!("{HEADER}{program}")).unwrap();
    let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&entry)
        .current_dir(root)
        .env("LEAN_PATH", lib)
        .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
        .output()
        .expect("run the installed lean");
    let theirs = lib
        .parent()
        .and_then(Path::parent)
        .map(|toolchain| toolchain.join("bin/lean"))
        .filter(|lean| lean.is_file())
        .map(|pinned| {
            read(
                Command::new(pinned)
                    .arg(&entry)
                    .env("LEAN_PATH", lib)
                    .output()
                    .expect("run the pinned lean"),
            )
        });
    (read(ours), theirs)
}

fn read(output: std::process::Output) -> Run {
    (
        output.status.code().expect("normal process exit"),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

#[test]
fn a_regular_class_parameter_may_not_depend_on_an_out_parameter() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = workspace();
    for (name, program) in ACCEPTED {
        let ((code, stdout, stderr), pinned) = run(&lib, &root, name, program);
        assert_eq!(code, 0, "{name} is a class at the pin: {stdout}{stderr}");
        if let Some((code, ..)) = pinned {
            assert_eq!(code, 0, "{name}: the pinned lean refuses it");
        }
    }
    for (name, column, program) in REFUSED {
        let ((code, stdout, stderr), pinned) = run(&lib, &root, name, program);
        assert_eq!((code, stderr.as_str()), (1, ""), "{name}: {stdout}");
        let entry = root.join(format!("{name}.lean"));
        assert!(
            stdout.ends_with(&format!(
                "{}:3:{column}: error: invalid class, parameter #2 depends on `outParam`, but it \
                 is not an `outParam`\n",
                entry.display()
            )),
            "{name}: {stdout}"
        );
        if let Some(pinned) = pinned {
            assert_eq!((code, stdout, stderr), pinned, "{name}: the pin differs");
        }
    }
}
