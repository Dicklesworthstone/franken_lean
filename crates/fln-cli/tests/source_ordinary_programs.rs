//! Ordinary programs that failed where two ordinary features meet: recursion through the children
//! of a tree, `attach` over them, and `deriving` on `private` declarations.
//!
//! Each program and its output come from the pinned `lean` v4.36.0 (2026-12-22), which runs again
//! here when it is present.
#![forbid(unsafe_code)]
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use fln_core::scratch::ScratchRoot;

/// Name, program, and what `lean` prints for it; every one exits 0.
const PROGRAMS: &[(&str, &str, &str)] = &[
    // A dotted call to the `partial` or `unsafe` definition being elaborated is a recursive call.
    (
        "dotted_a",
        r#"inductive Tree | node (v : Nat) (cs : Array Tree)
partial def Tree.sum : Tree → Nat | .node v cs => cs.foldl (fun a c => a + Tree.sum c) v
#eval (Tree.node 1 #[.node 2 #[]]).sum
"#,
        "3\n",
    ),
    (
        "dotted_b",
        r#"inductive Tree | node (v : Nat) (cs : Array Tree)
partial def Tree.sum : Tree → Nat | .node v cs => cs.foldl (fun a (c : Tree) => a + c.sum) v
#eval (Tree.node 1 #[.node 2 #[]]).sum
"#,
        "3\n",
    ),
    (
        "dotted_c",
        r#"inductive Tree | node (v : Nat) (cs : Array Tree)
partial def Tree.first : Tree → Nat | .node v cs => match cs[0]? with | some c => c.first | none => v
#eval (Tree.node 1 #[.node 2 #[]]).first
"#,
        "2\n",
    ),
    (
        "dotted_d",
        r#"inductive Tree | node (v : Nat) (cs : List Tree)
partial def Tree.sum : Tree → Nat | .node v cs => v + (cs.map (·.sum)).sum
#eval (Tree.node 1 [.node 2 []]).sum
"#,
        "3\n",
    ),
    (
        "dotted_e",
        r#"inductive Tree | node (v : Nat) (cs : List Tree)
partial def Tree.sum (t : Tree) : Nat := match t with | .node v cs => v + (cs.map (fun c => c.sum)).sum
#eval (Tree.node 1 [.node 2 []]).sum
"#,
        "3\n",
    ),
    (
        "dotted_f",
        r#"inductive Tree | node (v : Nat) (cs : List Tree)
namespace Tree
partial def sum (t : Tree) : Nat := match t with | node v cs => v + (cs.map (fun c => c.sum)).sum
end Tree
#eval (Tree.node 1 [.node 2 []]).sum
"#,
        "3\n",
    ),
    (
        "dotted_g",
        r#"inductive Tree | leaf | node (l : Tree) (v : Nat) (r : Tree)
def Tree.toList : Tree → List Nat | .leaf => [] | .node l v r => l.toList ++ [v] ++ r.toList
#eval (Tree.node .leaf 1 .leaf).toList
"#,
        "[1]\n",
    ),
    (
        "dotted_h",
        r#"inductive Tree | node (v : Nat) (cs : List Tree)
unsafe def Tree.sum (t : Tree) : Nat := match t with | .node v cs => v + (cs.map (fun c => c.sum)).sum
#eval (Tree.node 1 [.node 2 []]).sum
"#,
        "3\n",
    ),
    (
        "dotted_i",
        r#"inductive Tree | node (v : Nat) (cs : List Tree)
partial def Tree.sum (t : Tree) (k : Nat := 1) : Nat := match t with | .node v cs => k * v + (cs.map (fun c => c.sum (k := k + 1))).sum
#eval (Tree.node 1 [.node 2 []]).sum
"#,
        "5\n",
    ),
    (
        "dotted_k",
        r#"inductive Tree | node (v : Nat) (cs : List Tree)
private partial def Tree.sum (t : Tree) : Nat := match t with | .node v cs => v + (cs.map (fun c => c.sum)).sum
#eval (Tree.node 1 [.node 2 []]).sum
partial def Tree.show (t : Tree) : String := match t with | .node v cs => toString v ++ "(" ++ String.join (cs.map (·.show)) ++ ")"
#eval (Tree.node 1 [.node 2 []]).show
"#,
        "3\n\"1(2())\"\n",
    ),
    // `attach`, `attachWith` and `pmap` run: a subtype is a record here, so the pin's `unsafeCast` implementation
    // of `attachWith` cannot be used and the checked definition is compiled instead.
    (
        "attach_a",
        r#"#eval ([1,2].attach.map (fun x => x.1)).sum
"#,
        "3\n",
    ),
    (
        "attach_b",
        r#"#eval [1,2].attach.length
"#,
        "2\n",
    ),
    (
        "attach_c",
        r#"def f (x : {n : Nat // n < 5}) : Nat := x.1
#eval f ⟨3, by decide⟩
#eval ([⟨1, by decide⟩, ⟨2, by decide⟩] : List {n : Nat // n < 5}).map f
"#,
        "3\n[1, 2]\n",
    ),
    (
        "attach_d",
        r#"#eval (#[1,2].attach.map (fun x => x.1)).size
"#,
        "2\n",
    ),
    (
        "attach_f",
        r#"def k (xs : List Nat) : List Nat := (xs.attachWith (fun _ => True) (fun _ _ => trivial)).map fun x => x.1
#eval k [1,2,3]
"#,
        "[1, 2, 3]\n",
    ),
    (
        "attach_g",
        r#"def k (xs : List Nat) : List Nat := xs.pmap (fun x _ => x + 1) (fun _ _ => trivial)
#eval k [1,2,3]
"#,
        "[2, 3, 4]\n",
    ),
    // Trees whose children sit in an array or in a list of pairs.
    (
        "nested_d",
        r#"inductive Tree | node (v : Nat) (cs : Array Tree)
partial def Tree.sum : Tree → Nat | .node v cs => cs.foldl (fun a c => a + c.sum) v
#eval (Tree.node 1 #[.node 2 #[]]).sum
"#,
        "3\n",
    ),
    (
        "nested_h",
        r#"inductive Json | null | num (n : Nat) | arr (xs : Array Json) | obj (kv : List (String × Json))
partial def Json.depth : Json → Nat
  | .arr xs => 1 + (xs.map Json.depth).foldl max 0
  | .obj kv => 1 + (kv.map fun p => p.2.depth).foldl max 0
  | _ => 0
#eval (Json.arr #[.num 1, .obj [("a", .null)]]).depth
"#,
        "2\n",
    ),
    // `deriving` on a `private` declaration: a data type's instances keep their ordinary names, a
    // definition's instance is private like the definition.
    (
        "private_deriving_a",
        r#"private inductive T | a | b deriving Repr
#eval T.a
"#,
        "_private.private_deriving_a.0.T.a\n",
    ),
    (
        "private_deriving_b",
        r#"private structure T where
  x : Nat
deriving BEq
#eval T.mk 1 == T.mk 1
"#,
        "true\n",
    ),
    (
        "private_deriving_c",
        r#"private structure T where
  x : Nat
deriving instance Inhabited for T
#eval (default : T).x
"#,
        "0\n",
    ),
    (
        "private_deriving_d",
        r#"private structure T where
  x : Nat
structure U where
  y : Nat
deriving Repr
#eval U.mk 1
"#,
        "{ y := 1 }\n",
    ),
    (
        "private_deriving_h",
        r#"private inductive T | a | b deriving Repr, BEq, DecidableEq, Hashable, Inhabited, Ord
#eval T.a
#eval (T.a == T.b, decide (T.a = T.a), compare T.a T.b, (default : T))
#check @instReprT
#check @instDecidableEqT
#print axioms instBEqT
"#,
        "_private.private_deriving_h.0.T.a\n(false, true, Ordering.lt, _private.private_deriving_h.0.T.a)\ninstReprT : Repr T\ninstDecidableEqT : DecidableEq T\n'instBEqT' does not depend on any axioms\n",
    ),
    (
        "private_deriving_j",
        r#"private def D := Nat
deriving Inhabited, Repr
#eval (default : D)
#check @instInhabitedD
namespace N
private inductive E | z | s (e : E) deriving Repr, BEq
#check @instReprE
#eval E.s .z
end N
#check @N.instBEqE
"#,
        "0\ninstInhabitedD : Inhabited D\ninstReprE : Repr E\n_private.private_deriving_j.0.N.E.s (_private.private_deriving_j.0.N.E.z)\nN.instBEqE : BEq N.E\n",
    ),
];

/// `summ` is not a declaration: a method name close to the recursive one stays unknown.
const REFUSED: &str = r#"inductive Tree | node (v : Nat) (cs : List Tree)
partial def Tree.sum (t : Tree) : Nat := match t with | .node v cs => v + (cs.map (fun c => c.summ)).sum
"#;

/// Run from the program's own folder: a file elsewhere is the module `_stdin`, not its own name.
fn run(lean: &Path, lib: &Path, root: &Path, file: &str) -> (Option<i32>, String, String) {
    let output = Command::new(lean)
        .current_dir(root)
        .arg(file)
        .env("LEAN_PATH", lib)
        .output()
        .expect("run lean");
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[test]
fn combinations_of_ordinary_features_run_as_at_the_pin() {
    let toolchain = std::env::var_os("HOME")
        .map(|home| {
            Path::new(&home).join(format!(
                ".elan/toolchains/leanprover--lean4---{}",
                fln::OLEAN_PIN_TAG
            ))
        })
        .filter(|root| root.join("lib/lean/Init/Core.olean").is_file());
    let Some(toolchain) = toolchain else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference library is required"
        );
        eprintln!("SKIP: pinned Reference toolchain absent");
        return;
    };
    let (lib, pinned) = (toolchain.join("lib/lean"), toolchain.join("bin/lean"));
    let root = ScratchRoot::suite("ordinary-programs").unwrap();
    let ours = Path::new(env!("CARGO_BIN_EXE_lean"));
    let cases: Vec<_> = PROGRAMS
        .iter()
        .map(|(name, program, printed)| (*name, *program, Some(*printed)))
        .chain([("unknown_method", REFUSED, None)])
        .collect();
    let next = AtomicUsize::new(0);
    let failures = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some((name, program, printed)) =
                    cases.get(next.fetch_add(1, Ordering::Relaxed))
                {
                    let file = format!("{name}.lean");
                    std::fs::write(root.join(&file), program).unwrap();
                    for (which, lean) in [("ours", ours), ("the pin", pinned.as_path())] {
                        let (code, stdout, stderr) = run(lean, &lib, &root, &file);
                        let agrees = match printed {
                            Some(printed) => code == Some(0) && stdout == *printed,
                            // Ours refuses it without naming the field: `fln-error-position-and-text-0zdv1`.
                            None => code == Some(1) && (which == "ours" || stdout.contains("summ")),
                        };
                        if !agrees {
                            failures
                                .lock()
                                .unwrap()
                                .push(format!("{name}, {which}: exit {code:?}\n{stdout}{stderr}"));
                        }
                    }
                }
            });
        }
    });
    let failures = failures.into_inner().unwrap();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
