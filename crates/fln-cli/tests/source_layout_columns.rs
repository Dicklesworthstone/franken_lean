//! Layout columns the pin's parser checks, through the installed drop-in `lean` over `prelude` +
//! `import Init.Core` (bead `fln-layout-column-false-accepts-cbfm`). An application argument must
//! start right of the saved position (`Term.argument := checkWsBefore >> checkColGt >> …`,
//! vendored `Lean/Parser/Term.lean:885`). A command saves its own start (`withPosition`,
//! `Lean/Parser/Module.lean:133`), and a bracket clears the saved position (`withoutPosition`).
//!
//! The pin rejects each refused program below: the term ends before the argument, and the next
//! line is no command. This door refuses them. The accepted controls print what the pin prints.
//! Every program was run through the pinned `lean` v4.32.0 with the same header first
//! (2026-10-22), and the pin is consulted again when it is present.
#![forbid(unsafe_code)]
use std::path::{Path, PathBuf};
use std::process::Command;

const HEADER: &str = "prelude\nimport Init.Core\n";

/// Programs the pin rejects: an argument at the command's own column.
const REFUSED: &[&str] = &[
    "def f (n : Nat) : Nat := n\ndef g : Nat := f\n2\n",
    "def f (n m : Nat) : Nat := n\ndef g : Nat := f 1\n2\n",
];

/// Programs the pin accepts, with its output: the argument indented, inside a bracket, and a
/// whole body starting at column 0 after `:=`, which is no argument.
const ACCEPTED: &[(&str, &str)] = &[
    (
        "def f (n : Nat) : Nat := n\ndef g : Nat := f\n  2\n#check g\n",
        "g : Nat\n",
    ),
    (
        "def f (n : Nat) : Nat := n\ndef g : Nat := (f\n2)\n#check g\n",
        "g : Nat\n",
    ),
    ("def g : Nat :=\n2\n#check g\n", "g : Nat\n"),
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
        "fln-layout-columns-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
    ));
    std::fs::create_dir(&path).unwrap();
    path
}

/// The pinned `lean`'s exit code and stdout on `entry`, when the binary is present.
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

/// The installed `lean` on `entry`: its exit code, stdout and stderr.
fn ours(lib: &Path, root: &Path, entry: &Path) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_lean"))
        .arg(entry)
        .env("LEAN_PATH", lib)
        .env("FLN_IMPORT_REUSE_DIR", root.join("records"))
        .output()
        .expect("run lean");
    (
        output.status.code().expect("normal exit"),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

#[test]
fn an_argument_at_the_commands_column_ends_the_term_as_at_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    judge(&lib, &workspace(), REFUSED, ACCEPTED);
}

/// Programs the pin rejects: `by` reads its tactics with `tacticSeqIndentGt` (vendored
/// `Lean/Parser/Term/Basic.lean:90`), so an unbraced first tactic starts right of the saved
/// position, which a match's alternatives save at their first `|`. At or left of that column
/// the pin's tactic sequence is empty: "Missing cases" when the alternatives then end, "unsolved
/// goals" for the last one.
const BY_REFUSED: &[&str] = &[
    "theorem t : (n : Nat) → n + 0 = n\n  | 0 => by\n  rfl\n  | k + 1 => rfl\n",
    "theorem t (n : Nat) : n + 0 = n :=\n  match n with\n  | 0 => by\n  rfl\n  | k + 1 => rfl\n",
    "theorem t : (n : Nat) → n + 0 = n\n  | 0 => by rfl\n  | k + 1 => by\n  rfl\n",
    "theorem t : (n : Nat) → n + 0 = n\n  | 0 => by\n rfl\n  | k + 1 => rfl\n",
];

/// Programs the pin accepts, printing nothing: the tactic indented past the alternatives, braced
/// (`tacticSeqBracketed` checks no column), and inside parentheses, which clear the saved
/// position (`withoutPosition`).
const BY_ACCEPTED: &[(&str, &str)] = &[
    (
        "theorem t : (n : Nat) → n + 0 = n\n  | 0 => by\n    rfl\n  | k + 1 => rfl\n",
        "",
    ),
    (
        "theorem t (n : Nat) : n + 0 = n :=\n  match n with\n  | 0 => by\n   rfl\n  | k + 1 => rfl\n",
        "",
    ),
    (
        "theorem t : (n : Nat) → n + 0 = n\n  | 0 => by {\n  rfl }\n  | k + 1 => rfl\n",
        "",
    ),
    (
        "theorem t : (n : Nat) → n + 0 = n\n  | 0 => (by\n  rfl)\n  | k + 1 => rfl\n",
        "",
    ),
];

#[test]
fn a_tactic_at_the_alternatives_column_leaves_by_empty_as_at_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    judge(&lib, &workspace(), BY_REFUSED, BY_ACCEPTED);
}

/// Programs the pin rejects with "expected '}'": a structure instance's fields are
/// `sepByIndent`, saving the first field's position (vendored `Lean/Parser/Term.lean:353`). A
/// later field starts at or right of it (`checkColGe`), and an argument in a field's value
/// starts right of it (`checkColGt`).
const RECORD_REFUSED: &[&str] = &[
    "structure Q where\n  a : Nat\n  b : Nat\ndef f (n : Nat) : Nat := n\n\
     def q : Q := { a := f\n  2, b := 3 }\ntheorem e : q.a = 2 := rfl\n",
    "structure Q where\n  a : Nat\n  b : Nat\ndef f (n : Nat) : Nat := n\n\
     def q : Q := { a :=\n  f 2, b := 3 }\ntheorem e : q.a = 2 := rfl\n",
    "structure Q where\n  a : Nat\n  b : Nat\ndef q : Q := { a := 1,\n  b := 2 }\n",
    "structure Q where\n  a : Nat\n  b : Nat\ndef q : Q := { a := 1\n  , b := 2 }\n",
    "structure Q where\n  a : Nat\n  b : Nat\ndef q : Q := { a := 1\n  + 1, b := 3 }\n",
    "structure Q where\n  a : Nat\n  b : Nat\ndef f (n : Nat) : Nat := n\n\
     def q : Q := { a := (f\n  2), b := 3 }\n",
    // One field: only the argument rule applies, with no later field to refuse instead.
    "structure Q where\n  a : Nat\ndef f (n : Nat) : Nat := n\n\
     def q : Q := { a := f\n  2 }\ntheorem e : q.a = 2 := rfl\n",
    "structure Q where\n  a : Nat\ndef f (n : Nat) : Nat := n\n\
     def q : Q := { a :=\n  f 2 }\ntheorem e : q.a = 2 := rfl\n",
];

/// Programs the pin accepts, printing nothing: the argument and the later field right of the
/// first field or aligned with it, and a record opened on its own line.
const RECORD_ACCEPTED: &[(&str, &str)] = &[
    (
        "structure Q where\n  a : Nat\n  b : Nat\ndef f (n : Nat) : Nat := n\n\
         def q : Q := { a := f\n                    2, b := 3 }\ntheorem e : q.a = 2 := rfl\n",
        "",
    ),
    (
        "structure Q where\n  a : Nat\n  b : Nat\ndef f (n : Nat) : Nat := n\n\
         def q : Q := { a :=\n                   f 2, b := 3 }\ntheorem e : q.a = 2 := rfl\n",
        "",
    ),
    (
        "structure Q where\n  a : Nat\n  b : Nat\ndef f (n : Nat) : Nat := n\n\
         def q : Q := {\n  a := f\n   2\n  b := 3 }\ntheorem e : q.a = 2 := rfl\n",
        "",
    ),
    (
        "structure Q where\n  a : Nat\n  b : Nat\ndef q : Q := {\n  a := 1,\n  b := 2 }\n",
        "",
    ),
    (
        "structure Q where\n  a : Nat\n  b : Nat\ndef q : Q := { a := 1,\n               b := 2 }\n",
        "",
    ),
    (
        "structure Q where\n  a : Nat\n  b : Nat\ndef q : Q := { a := 1,\n                b := 2 }\n",
        "",
    ),
    (
        "structure Q where\n  a : Nat\n  b : Nat\ndef q : Q :=\n  { a := 1\n    b := 2 }\n",
        "",
    ),
    (
        "structure Q where\n  a : Nat\ndef f (n : Nat) : Nat := n\n\
         def q : Q := { a := f\n                    2 }\ntheorem e : q.a = 2 := rfl\n",
        "",
    ),
    (
        "structure Q where\n  a : Nat\ndef f (n : Nat) : Nat := n\n\
         def q : Q := {\n  a := f\n    2 }\ntheorem e : q.a = 2 := rfl\n",
        "",
    ),
];

#[test]
fn structure_instance_fields_and_arguments_respect_the_first_fields_column() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    judge(&lib, &workspace(), RECORD_REFUSED, RECORD_ACCEPTED);
}

/// `matchAlt` checks a right-hand side against its `|` before any right-hand-side parser runs
/// (`checkColGe`, vendored `Lean/Parser/Term.lean:269`): "expected alternative right-hand-side to
/// start in a column greater than or equal to the corresponding '|'". The first program is the
/// pin's own `tests/elab_fail/matchAltIndent.lean`, and the second is its right-hand side one
/// column left of the `|`. Columns are characters, and `→` is one, so the `|` is at column 29
/// (bead `fln-match-alt-column-false-accept-u3fv`).
const ALTERNATIVE_REFUSED: &[&str] = &[
    "partial def frob : Nat → Nat | i =>\nif i > 10 then frob 5 else frob (i-1)\n",
    "partial def frob : Nat → Nat | i =>\n                            if i > 10 then frob 5 else frob (i-1)\n",
];

/// Programs the pin accepts, printing nothing: the right-hand side at the `|`'s column, and on
/// the `|`'s own line.
const ALTERNATIVE_ACCEPTED: &[(&str, &str)] = &[
    (
        "partial def frob : Nat → Nat | i =>\n                             if i > 10 then frob 5 else frob (i-1)\n",
        "",
    ),
    (
        "partial def frob : Nat → Nat | i => if i > 10 then frob 5 else frob (i-1)\n",
        "",
    ),
];

#[test]
fn a_right_hand_side_left_of_its_pipe_is_refused_as_at_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    judge(
        &lib,
        &workspace(),
        ALTERNATIVE_REFUSED,
        ALTERNATIVE_ACCEPTED,
    );
}

/// Each refused program is rejected by the pin and refused here; each accepted one prints the
/// pin's stdout in both.
#[test]
fn match_rhs_arguments_start_right_of_the_saved_pipe_as_at_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let function = "def f (n m : Nat) : Nat := n + m\n";
    let refused = [
        "def g (n : Nat) : Nat :=\n  match n with\n  | n => f n\n  1\n",
        "def g (n : Nat) : Nat :=\n  match n with\n  | n => f n\n 1\n",
        "def g : Nat → Nat\n  | n => f n\n  1\n",
        "def g (n : Nat) : Nat :=\n  match n with\n  | n => let x := n; f x\n  1\n",
        "def g (n : Nat) : Nat :=\n  match n with\n  | n => match n with\n    | n => f n\n    1\n",
        "def g (n : Nat) : Nat → Nat :=\n  match n with\n  | n => fun (x : Nat) => f n\n  x\n",
    ]
    .map(|body| format!("{function}{body}"));
    let accepted = [
        "def g (n : Nat) : Nat :=\n  match n with\n  | n => f n\n   1\nexample : g 1 = 2 := rfl\n",
        "def g : Nat → Nat\n  | n => f n\n   1\nexample : g 1 = 2 := rfl\n",
        "def g (n : Nat) : Nat :=\n  match n with\n  | n => (f n\n  1)\nexample : g 1 = 2 := rfl\n",
        "def g (n : Nat) : Nat :=\n  match n with\n  | n => n\n  + 1\nexample : g 1 = 2 := rfl\n",
        "def g (n : Nat) : Nat :=\n  match n with\n  | n =>\n  f n 1\nexample : g 1 = 2 := rfl\n",
        "def g (n : Nat) : Nat :=\n  match n with\n  | n => (let x := n; f x\n  1)\nexample : g 1 = 2 := rfl\n",
        "def g (n : Nat) : Nat :=\n  match n with\n  | n => match n with\n    | n => f n\n     1\nexample : g 1 = 2 := rfl\n",
        "def g (n : Nat) : Nat → Nat :=\n  match n with\n  | n => fun (x : Nat) => (f n\n  x)\nexample : g 1 1 = 2 := rfl\n",
        // A pattern function can itself take an application argument outside its alternatives.
        "def g : Nat → Nat := fun\n  | n => f n\n  1\nexample : g 1 = 2 := rfl\n",
    ]
    .map(|body| format!("{function}{body}"));
    let refused = refused.iter().map(String::as_str).collect::<Vec<_>>();
    let accepted = accepted
        .iter()
        .map(|program| (program.as_str(), ""))
        .collect::<Vec<_>>();
    judge(&lib, &workspace(), &refused, &accepted);
}

#[test]
fn typed_lambda_headers_in_layout_checked_branches_match_the_pin() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let accepted = [
        (
            "def g (n : Nat) : Nat → Nat := match n with | n => fun x : Nat => n + x\nexample : g 1 2 = 3 := rfl\n",
            "",
        ),
        (
            "def g (n : Nat) : Nat → Nat := if true then fun x : Nat => n + x else fun x : Nat => n + x\nexample : g 1 2 = 3 := rfl\n",
            "",
        ),
        (
            "def g : Nat → Nat → Nat | n => fun x : Nat => n + x\nexample : g 1 2 = 3 := rfl\n",
            "",
        ),
        (
            "def g (n : Nat) : Nat → Nat := match n with | n => if true then fun x : Nat => n + x else fun x : Nat => n + x\nexample : g 1 2 = 3 := rfl\n",
            "",
        ),
        (
            "def g (n : Nat) : Nat → Nat := (match n with | n => fun x : Nat => n + x : Nat → Nat)\nexample : g 1 2 = 3 := rfl\n",
            "",
        ),
        (
            "def g (n : Nat) : Nat → Nat := match n with | n => fun (x : Nat) => n + x\nexample : g 1 2 = 3 := rfl\n",
            "",
        ),
        (
            "def g (n : Nat) : Nat → Nat := match n with | n => (fun x : Nat => n + x)\nexample : g 1 2 = 3 := rfl\n",
            "",
        ),
    ];
    let refused = [
        "def g (n : Nat) : Nat → Nat := match n with | n => fun x : Nat\n",
        "def g (n : Nat) : Nat := (match n with | n => fun x : Nat => n + x : Nat)\n",
    ];
    judge(&lib, &workspace(), &refused, &accepted);
}

#[test]
fn unary_prefixes_preserve_the_match_alternatives_saved_column() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let prefix = "def f (_n _m : Nat) : Bool := true\n\
                  def g (n : Nat) : Bool :=\n  match n with\n  | n => !f n\n";
    let refused = format!("{prefix}  1\n");
    let accepted = format!("{prefix}   1\nexample : g 1 = false := rfl\n");
    judge(&lib, &workspace(), &[&refused], &[(&accepted, "")]);
}

#[test]
fn saved_columns_count_unicode_scalars_across_crlf_and_record_fields() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    // The inline pipe is scalar column 38, byte column 40. Its first legal argument is 39.
    let prefix = "def f (n m : Nat) : Nat := n + m\r\n\
                  def g (ν : Nat) : Nat := match ν with | ν => f ν\r\n";
    let refused = format!("{prefix}{}1\r\n", " ".repeat(38));
    let accepted = format!(
        "{prefix}{}1\r\nexample : g 1 = 2 := rfl\r\n",
        " ".repeat(39)
    );
    // The first field is scalar column 21, byte column 22. The old byte floor refused 22.
    let record = format!(
        "structure Q where\n  a : Nat\ndef f (n : Nat) : Nat := n\n\
         def q : Q := {{ /-λ-/ a := f\n{}2 }}\nexample : q.a = 2 := rfl\n",
        " ".repeat(22)
    );
    judge(
        &lib,
        &workspace(),
        &[&refused],
        &[(&accepted, ""), (&record, "")],
    );
}

#[test]
fn local_proofs_and_decreasing_clauses_use_their_enclosing_position() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let have = "theorem keep (P : Prop) (p : P) : P :=\n  have h : P := by\n";
    let decreasing = "import Init.WFTactics\nimport Init.Omega\n\
                      def down (n : Nat) : Nat :=\n  if h : n = 0 then 0 else down (n - 1) + 1\n\
                      termination_by n\ndecreasing_by\n";
    judge(
        &lib,
        &workspace(),
        &[
            &format!("{have}  exact p\n  h\n"),
            &format!("{decreasing}omega\n"),
        ],
        &[
            (&format!("{have}   exact p\n  h\n"), ""),
            (&format!("{have}  {{ exact p }}\n  h\n"), ""),
            (&format!("{decreasing} omega\n"), ""),
            (&format!("{decreasing}{{ omega }}\n"), ""),
        ],
    );
}

#[test]
fn where_values_and_command_lists_keep_their_saved_columns() {
    let Some(lib) = pinned_lib() else {
        return;
    };
    let helper = "def f (n : Nat) : Nat := n\ndef g : Nat := helper where\n  helper : Nat := ";
    let variable = "\ndef addBoth : Nat := x + y\n";
    let namespace = "namespace Numbers\ndef three : Nat := 3\nend Numbers\nopen\n";
    let rewrite =
        "theorem rewriteHyp (n m : Nat) (h : n = m) (hn : n = 0) : m = 0 := by\n  rw [h] at\n";
    judge(
        &lib,
        &workspace(),
        &[
            &format!("{helper}f\n  2\n"),
            &format!("variable (x : Nat)\n(y : Nat){variable}"),
            &format!("{namespace}Numbers\nexample : three = 3 := rfl\n"),
            &format!("{rewrite}         hn\n  exact hn\n"),
        ],
        &[
            (&format!("{helper}f\n   2\n"), ""),
            (&format!("{helper}(f\n  2)\n"), ""),
            (&format!("{helper}1\n  + 1\n"), ""),
            (&format!("variable (x : Nat)\n (y : Nat){variable}"), ""),
            (
                &format!("{namespace} Numbers\nexample : three = 3 := rfl\n"),
                "",
            ),
            (&format!("{rewrite}          hn\n  exact hn\n"), ""),
        ],
    );
}

fn judge(lib: &Path, root: &Path, refused: &[&str], accepted: &[(&str, &str)]) {
    for (index, program) in refused.iter().enumerate() {
        let entry = root.join(format!("Refused{index}.lean"));
        std::fs::write(&entry, format!("{HEADER}{program}")).unwrap();
        if let Some((code, _)) = pinned(lib, &entry) {
            assert_eq!(code, 1, "the pin rejects {program}");
        }
        // An elaboration error is positioned on stdout, as the pin prints it. A frontend
        // (parse) refusal is still reported on stderr with an empty stdout, where the pin
        // prints a positioned parse error on stdout: a known difference
        // (fln-lean-door-frontend-refusal-route-2pxy).
        let (code, stdout, stderr) = ours(lib, root, &entry);
        assert_eq!(code, 1, "{program}: {stdout}{stderr}");
        let positioned = stdout.starts_with(&format!("{}:", entry.display()))
            && stdout.contains(": error")
            && stderr.is_empty();
        let frontend = stdout.is_empty() && stderr.contains("frontend refused source");
        assert!(positioned || frontend, "{program}: {stdout}{stderr}");
    }
    for (index, (program, expected)) in accepted.iter().enumerate() {
        let entry = root.join(format!("Accepted{index}.lean"));
        std::fs::write(&entry, format!("{HEADER}{program}")).unwrap();
        if let Some((code, stdout)) = pinned(lib, &entry) {
            assert_eq!((code, stdout.as_str()), (0, *expected), "the pin moved");
        }
        let (code, stdout, stderr) = ours(lib, root, &entry);
        assert_eq!(code, 0, "{program}: {stderr}");
        assert_eq!(stdout, *expected, "{program}: {stderr}");
    }
}
