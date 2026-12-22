//! Termination proofs the pin finds by itself, through our `lean` and the pinned `lean`:
//! measures of parameters that are not `Nat`s, local functions justified by well-founded
//! recursion, `decreasing_trivial`, and the `sizeOf` instance those proofs rest on.
//!
//! Every program was run through the pinned `lean` v4.36.0 (2026-12-22) and is compared with it
//! again when it is present.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use fln_core::scratch::ScratchRoot;

const HEADER: &str = "import Init\n";

/// Accepted, and each statement about a value is checked by evaluating it.
const ACCEPTED: &[(&str, &str)] = &[
    // A proof sees the section variables that the type and body read, and no others.
    (
        "section_hypothesis_read",
        "section\nvariable (m : Nat) (hm : 0 < m)\ndef f (k : Nat) : Nat := if h : k = 0 then 0 else have := hm; f (k - m)\ntermination_by k\ndecreasing_by omega\nend\nexample : f 2 (by decide) 5 = 0 := by native_decide\n",
    ),
    // GuessLex measures every varying parameter; one that is not a `Nat` by its `sizeOf`.
    (
        "list_accumulator",
        "def go (a : Array Nat) (i : Nat) (acc : List Nat) : List Nat :=\n  if h : i < a.size then go a (i + 1) (a[i] :: acc) else acc\nexample : go #[1, 2, 3] 0 [] = [3, 2, 1] := by native_decide\n",
    ),
    (
        "array_accumulator",
        "def go {α : Type u} (a : Array α) (i : Nat) (acc : Array α) : Array α :=\n  if h : i < a.size then go a (i + 1) (acc.push a[i]) else acc\nexample : go #[1, 2] 0 #[] = #[1, 2] := by native_decide\n",
    ),
    (
        "leading_list",
        "def f (xs : List Nat) (n : Nat) (acc : Nat) : Nat :=\n  if _h : n = 0 then acc else f (n :: xs) (n - 1) (acc + n)\nexample : f [] 4 0 = 10 := by simp [f]\n",
    ),
    (
        "no_nat_parameter",
        "def f (xs : Array Nat) : Nat := if _h : 0 < xs.size then 1 + f xs.pop else 0\nexample : f #[1, 2, 3] = 3 := by native_decide\n",
    ),
    (
        "two_lists",
        "def merge (xs ys : List Nat) : List Nat :=\n  match xs, ys with\n  | [], ys => ys\n  | xs, [] => xs\n  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys\nexample : merge [1, 4, 6] [2, 3, 9] = [1, 2, 3, 4, 6, 9] := by native_decide\n",
    ),
    (
        "two_lists_written_measure",
        "def merge (xs ys : List Nat) : List Nat :=\n  match xs, ys with\n  | [], ys => ys\n  | xs, [] => xs\n  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys\ntermination_by (xs, ys)\nexample : merge [2] [1] = [1, 2] := by native_decide\n",
    ),
    (
        "lexicographic_list",
        "def ack (xs : List Nat) (n : Nat) : Nat :=\n  match xs, n with\n  | [], n => n + 1\n  | _ :: xs, 0 => ack xs 1\n  | x :: xs, n + 1 => ack xs (ack (x :: xs) n)\nexample : ack [0, 0] 3 = 9 := by native_decide\n",
    ),
    // A local function justified by well-founded recursion becomes a constant of its own.
    (
        "local_where",
        "def total (a : Array Nat) : Nat := go 0 0\nwhere\n  go (i acc : Nat) : Nat := if h : i < a.size then go (i + 1) (acc + a[i]) else acc\nexample : total #[1, 2, 3] = 6 := by native_decide\nexample : total #[] = 0 := by simp [total, total.go]\n#check (total.go : Array Nat → Nat → Nat → Nat)\n",
    ),
    (
        "local_let_rec",
        "def total (a : Array Nat) : Nat :=\n  let rec go (i : Nat) (acc : List Nat) : Nat :=\n    if h : i < a.size then go (i + 1) (a[i] :: acc) else acc.length\n  go 0 []\nexample : total #[5, 5] = 2 := by native_decide\n",
    ),
    (
        "local_written_measure",
        "def f (n : Nat) : Nat := go n\nwhere\n  go (k : Nat) : Nat := if h : k = 0 then n else go (k / 2)\n  termination_by k\n  decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)\nexample : f 9 = 9 := by native_decide\n",
    ),
    (
        "section_variable",
        "section\nvariable (a : Array Nat)\ndef go (i acc : Nat) : Nat := if h : i < a.size then go (i + 1) (acc + a[i]) else acc\nend\nexample : go #[1, 2, 3] 0 0 = 6 := by native_decide\n",
    ),
    (
        "local_let_rec_written_measure",
        "def f (n : Nat) : Nat :=\n  let rec go (i : Nat) : Nat := if h : i = 0 then 0 else go (i - 1)\n  termination_by i\n  go n\nexample : f 3 = 0 := by native_decide\n",
    ),
    // `decreasing_trivial` and what it knows about members of lists and arrays.
    (
        "decreasing_trivial",
        "def f (n : Nat) (acc : List Nat) : List Nat :=\n  if h : n = 0 then acc else f (n - 1) (n :: acc)\ntermination_by n\ndecreasing_by decreasing_trivial\nexample : f 3 [] = [1, 2, 3] := by native_decide\n",
    ),
    (
        "decreasing_trivial_members",
        "inductive T | mk (cs : Array T)\nexample (cs : Array T) (i : Nat) (h : i < cs.size) : sizeOf cs[i] < 1 + sizeOf cs := by decreasing_trivial\nexample (cs : List T) (c : T) (h : c ∈ cs) : sizeOf c < sizeOf cs := by decreasing_trivial\nexample (cs : List T) (c : T) (h : c ∈ cs) : sizeOf c < 1 + sizeOf cs := by decreasing_trivial\nexample (cs : Array T) (c : T) (h : c ∈ cs) : sizeOf c < sizeOf cs := by decreasing_trivial\nexample (x : Nat) (xs : List Nat) : sizeOf xs < sizeOf (x :: xs) := by decreasing_trivial\n",
    ),
    // `SizeOf (List ?α)` waits for `?α`; it is not answered by `instSizeOfDefault`.
    (
        "size_of_list",
        "example : sizeOf [1, 2] = 6 := rfl\nexample (x : Nat) (xs : List Nat) : sizeOf (x :: xs) = 1 + sizeOf x + sizeOf xs := by rw [List.cons.sizeOf_spec]\nexample (x : Nat) : sizeOf (some x) = 1 + x := by simp\n",
    ),
];

const REFUSED: &[(&str, &str)] = &[
    // A measure that never decreases, in both forms of a local function.
    (
        "local_where_constant_measure",
        "def f (n : Nat) : Nat := go n\nwhere\n  go (i : Nat) : Nat := if h : i = 0 then 0 else go (i - 1)\n  termination_by 5\n",
    ),
    (
        "local_let_rec_constant_measure",
        "def f (n : Nat) : Nat :=\n  let rec go (i : Nat) : Nat := if h : i = 0 then 0 else go (i - 1)\n  termination_by 5\n  go n\n",
    ),
    // The same function without the read: the hypothesis is not a parameter, so out of reach.
    (
        "section_hypothesis_not_read",
        "section\nvariable (m : Nat) (hm : 0 < m)\ndef f (k : Nat) : Nat := if h : k = 0 then 0 else f (k - m)\ntermination_by k\ndecreasing_by omega\nend\n",
    ),
    (
        "local_hypothesis_not_read",
        "def g (m : Nat) (hm : 0 < m) (n : Nat) : Nat := go n\nwhere\n  go (k : Nat) : Nat := if h : k = 0 then 0 else go (k - m)\n  termination_by k\n  decreasing_by omega\n",
    ),
    (
        "section_variable_only_in_the_measure",
        "section\nvariable (m : Nat)\ndef f (k : Nat) : Nat := if h : k = 0 then 0 else f (k - 1)\ntermination_by k + m\nend\n",
    ),
    (
        "section_two_bounds",
        "section\nvariable (s : Array Nat) (lim : Nat)\ndef go (i t : Nat) : Nat := if h : i < s.size ∧ i < lim then go (i + 1) t else t\nend\n",
    ),
    (
        "growing_list_and_nat",
        "def f (xs : List Nat) (n : Nat) : Nat := f (n :: xs) (n + 1)\n",
    ),
    (
        "growing_list",
        "def f (xs : List Nat) (acc : List Nat) : List Nat := f (1 :: xs) acc\n",
    ),
    (
        "pair_with_a_growing_half",
        "def f (p : Nat × Nat) : Nat := if h : p.1 = 0 then p.2 else f (p.1 - 1, p.2 + 1)\n",
    ),
    (
        "tree_worklist",
        "inductive Tree | leaf | node (l : Tree) (v : Nat) (r : Tree)\ndef work (ts : List Tree) (acc : Nat) : Nat :=\n  match ts with\n  | [] => acc\n  | .leaf :: ts => work ts acc\n  | .node l v r :: ts => work (l :: r :: ts) (acc + v)\n",
    ),
    (
        "local_without_a_measure",
        "def f (a : Array Nat) : Nat := go 0\nwhere\n  go (i : Nat) : Nat := if h : i < a.size then go i else i\n",
    ),
    (
        "local_wrong_value",
        "def total (a : Array Nat) : Nat := go 0 0\nwhere\n  go (i acc : Nat) : Nat := if h : i < a.size then go (i + 1) (acc + a[i]) else acc\nexample : total #[1, 2, 3] = 7 := by native_decide\n",
    ),
    // Well-founded recursion does not unfold by definition.
    (
        "local_unfolded_by_rfl",
        "def total (a : Array Nat) : Nat := go 0 0\nwhere\n  go (i acc : Nat) : Nat := if h : i < a.size then go (i + 1) (acc + a[i]) else acc\nexample : total #[] = 0 := rfl\n",
    ),
    (
        "decreasing_trivial_unprovable",
        "example (a b : Nat) : a < b := by decreasing_trivial\n",
    ),
    // `omega` alone cannot see through `sizeOf (1 :: b)`, and `simp +arith` reads no hypothesis.
    (
        "decreasing_trivial_needs_both",
        "example (a b : List Nat) (h : sizeOf a ≤ sizeOf b) : sizeOf a < sizeOf (1 :: b) := by decreasing_trivial\n",
    ),
    (
        "size_of_cons_is_not_zero",
        "example (x : Nat) (xs : List Nat) : sizeOf (x :: xs) = 0 := rfl\n",
    ),
    (
        "size_of_some_is_not_zero",
        "example (x : Nat) : sizeOf (some x) = 0 := rfl\n",
    ),
];

/// The pinned Reference library, when it is installed.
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

/// Our exit code and output, and the pinned binary's exit code when it is present.
fn check(lib: &Path, root: &Path, name: &str, program: &str) -> (i32, String, Option<i32>) {
    let entry = root.join(format!("{name}.lean"));
    std::fs::write(&entry, format!("{HEADER}{program}")).unwrap();
    let ours = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(&entry)
        .env("LEAN_PATH", lib)
        .output()
        .expect("run the installed CLI");
    let pinned = lib
        .parent()
        .and_then(Path::parent)
        .map(|toolchain| toolchain.join("bin/lean"))
        .filter(|lean| lean.is_file())
        .map(|lean| {
            Command::new(lean)
                .arg(&entry)
                .env("LEAN_PATH", lib)
                .output()
                .expect("run the pinned lean")
                .status
                .code()
                .expect("normal pinned exit")
        });
    (
        ours.status.code().expect("normal process exit"),
        String::from_utf8_lossy(&[ours.stdout, ours.stderr].concat()).into_owned(),
        pinned,
    )
}

#[test]
fn inferred_termination_proofs_have_the_pins_verdicts() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let root = ScratchRoot::suite("termination-measures").unwrap();
    let cases: Vec<_> = ACCEPTED
        .iter()
        .map(|case| (case, 0))
        .chain(REFUSED.iter().map(|case| (case, 1)))
        .collect();
    let next = AtomicUsize::new(0);
    let failures = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(((name, program), expected)) =
                    cases.get(next.fetch_add(1, Ordering::Relaxed))
                {
                    let (code, output, pinned) = check(&lib, &root, name, program);
                    // A capability or resource stop is not a verdict on the program.
                    if (code, pinned.unwrap_or(*expected)) != (*expected, *expected) {
                        failures.lock().unwrap().push(format!(
                            "{name}: expected exit {expected}, exit {code} here (pin {pinned:?})\n{output}"
                        ));
                    }
                }
            });
        }
    });
    let failures = failures.into_inner().unwrap();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
