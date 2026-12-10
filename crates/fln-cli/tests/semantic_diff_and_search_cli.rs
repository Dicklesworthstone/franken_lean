//! Real-binary E2E tests for `fln diff --source`, `fln diff --merge`, and
//! `fln search` (wired to `fln-trace` semantic diff/merge and `fln-hound`
//! Bloodhound search).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(1);

fn temp_dir(label: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "fln_semantic_diff_search_{label}_{}_{}",
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn fln_bin() -> &'static str {
    env!("CARGO_BIN_EXE_fln")
}

fn write_lean(dir: &Path, name: &str, body: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, body).expect("write lean file");
    p
}

#[test]
fn fln_diff_source_distinguishes_proof_only_edits_from_interface_and_def_changes() {
    let dir = temp_dir("diff_source");
    let v1 = write_lean(
        &dir,
        "v1.lean",
        "\
inductive MyBool : Type where
  | ff : MyBool
  | tt : MyBool

inductive MyEq (α : Type) (a : α) : α → Prop where
  | refl : MyEq α a a

def keepDef (x : MyBool) : MyBool := x

theorem sameStmt : MyEq MyBool MyBool.tt MyBool.tt := MyEq.refl
",
    );
    // Change ONLY the proof term of `sameStmt` (using a beta-redex proof of the identical Prop),
    // leaving `keepDef` untouched -> `allChangesProofOnly` MUST be true, and `keepDef` MUST NOT appear!
    let v2_proof_only = write_lean(
        &dir,
        "v2_proof.lean",
        "\
inductive MyBool : Type where
  | ff : MyBool
  | tt : MyBool

inductive MyEq (α : Type) (a : α) : α → Prop where
  | refl : MyEq α a a

def keepDef (x : MyBool) : MyBool := x

theorem sameStmt : MyEq MyBool MyBool.tt MyBool.tt :=
  (fun (p : MyEq MyBool MyBool.tt MyBool.tt) => p) MyEq.refl
",
    );
    // Change `keepDef`'s body + add a new declaration -> `allChangesProofOnly` MUST be false!
    let v3_semantic = write_lean(
        &dir,
        "v3_sem.lean",
        "\
inductive MyBool : Type where
  | ff : MyBool
  | tt : MyBool

inductive MyEq (α : Type) (a : α) : α → Prop where
  | refl : MyEq α a a

def keepDef (x : MyBool) : MyBool := MyBool.tt

def addedDef : MyBool := MyBool.ff

theorem sameStmt : MyEq MyBool MyBool.tt MyBool.tt := MyEq.refl
",
    );

    // 1. Identical file diff -> unchanged: true, allChangesProofOnly: true.
    let same = Command::new(fln_bin())
        .args(["diff", "--source", "--json"])
        .arg(&v1)
        .arg(&v1)
        .output()
        .expect("run fln diff --source");
    assert!(
        same.status.success(),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&same.stdout),
        String::from_utf8_lossy(&same.stderr)
    );
    let same_out = String::from_utf8_lossy(&same.stdout);
    assert!(
        same_out.contains("\"schema\":\"fln.semantic-diff/1\""),
        "{same_out}"
    );
    assert!(same_out.contains("\"unchanged\":true"), "{same_out}");
    assert!(
        same_out.contains("\"allChangesProofOnly\":true"),
        "{same_out}"
    );

    // 2. Proof-only edit -> modified contains ONLY `sameStmt` with `isProofOnly: true`.
    let proof_diff = Command::new(fln_bin())
        .args(["diff", "--source", "--json"])
        .arg(&v1)
        .arg(&v2_proof_only)
        .output()
        .expect("run fln diff --source proof-only");
    assert!(
        proof_diff.status.success(),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&proof_diff.stdout),
        String::from_utf8_lossy(&proof_diff.stderr)
    );
    let proof_out = String::from_utf8_lossy(&proof_diff.stdout);
    assert!(proof_out.contains("\"unchanged\":false"), "{proof_out}");
    assert!(
        proof_out.contains("\"allChangesProofOnly\":true"),
        "{proof_out}"
    );
    assert!(
        proof_out.contains("\"name\":\"sameStmt\",\"isProofOnly\":true"),
        "{proof_out}"
    );
    assert!(
        !proof_out.contains("keepDef"),
        "unchanged declaration must not be marked modified: {proof_out}"
    );

    // 3. Semantic edit (`keepDef` body changed + `addedDef` added) -> allChangesProofOnly: false.
    let sem_diff = Command::new(fln_bin())
        .args(["diff", "--source", "--json"])
        .arg(&v1)
        .arg(&v3_semantic)
        .output()
        .expect("run fln diff --source semantic");
    assert!(sem_diff.status.success());
    let sem_out = String::from_utf8_lossy(&sem_diff.stdout);
    assert!(
        sem_out.contains("\"allChangesProofOnly\":false"),
        "{sem_out}"
    );
    assert!(sem_out.contains("\"added\":[\"addedDef\"]"), "{sem_out}");
    assert!(
        sem_out.contains("\"name\":\"keepDef\",\"isProofOnly\":false"),
        "{sem_out}"
    );
    assert!(sem_out.contains("\"reduction\""), "{sem_out}");
    assert!(sem_out.contains("\"executable\""), "{sem_out}");

    // 4. Malformed / ill-typed file is refused (exit 1), never producing a fake diff.
    let bad = write_lean(&dir, "bad.lean", "def broken : Prop := Type\n");
    let bad_out = Command::new(fln_bin())
        .args(["diff", "--source", "--json"])
        .arg(&v1)
        .arg(&bad)
        .output()
        .expect("run fln diff --source bad");
    assert_eq!(bad_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&bad_out.stdout).contains("\"class\":\"check-rejected\""),
        "{}",
        String::from_utf8_lossy(&bad_out.stdout)
    );

    // 5. Mutual-exclusion usage check for `--source --merge`.
    let diff_conflict = Command::new(fln_bin())
        .args(["diff", "--source", "--merge"])
        .arg(&v1)
        .arg(&v1)
        .output()
        .expect("run fln diff --source --merge");
    assert_eq!(diff_conflict.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&diff_conflict.stderr).contains("mutually exclusive"),
        "{}",
        String::from_utf8_lossy(&diff_conflict.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn fln_diff_merge_allows_commuting_edits_and_blocks_read_after_write_hazard() {
    let dir = temp_dir("diff_merge");
    let base = write_lean(
        &dir,
        "base.lean",
        "\
inductive Bit : Type where
  | z : Bit
  | o : Bit

def a : Bit := Bit.z
def b : Bit := Bit.o
",
    );
    // Independent commuting edits: left changes `a`, right changes `b`.
    let left_ok = write_lean(
        &dir,
        "left_ok.lean",
        "\
inductive Bit : Type where
  | z : Bit
  | o : Bit

def a : Bit := Bit.o
def b : Bit := Bit.o
",
    );
    let right_ok = write_lean(
        &dir,
        "right_ok.lean",
        "\
inductive Bit : Type where
  | z : Bit
  | o : Bit

def a : Bit := Bit.z
def b : Bit := Bit.z
",
    );
    let ok = Command::new(fln_bin())
        .args(["diff", "--merge", "--json"])
        .arg(&base)
        .arg(&left_ok)
        .arg(&right_ok)
        .output()
        .expect("run fln diff --merge ok");
    assert!(
        ok.status.success(),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&ok.stdout),
        String::from_utf8_lossy(&ok.stderr)
    );
    let ok_out = String::from_utf8_lossy(&ok.stdout);
    assert!(
        ok_out.contains("\"schema\":\"fln.semantic-merge/1\""),
        "{ok_out}"
    );
    assert!(ok_out.contains("\"outcome\":\"merged\""), "{ok_out}");

    // Read-after-write hazard: left modifies `a`, right adds `c` that reads `a`.
    let right_hazard = write_lean(
        &dir,
        "right_hazard.lean",
        "\
inductive Bit : Type where
  | z : Bit
  | o : Bit

def a : Bit := Bit.z
def b : Bit := Bit.o
def c : Bit := a
",
    );
    let blocked = Command::new(fln_bin())
        .args(["diff", "--merge", "--json"])
        .arg(&base)
        .arg(&left_ok)
        .arg(&right_hazard)
        .output()
        .expect("run fln diff --merge hazard");
    assert_eq!(blocked.status.code(), Some(1));
    let blocked_out = String::from_utf8_lossy(&blocked.stdout);
    assert!(
        blocked_out.contains("\"outcome\":\"blocked\""),
        "{blocked_out}"
    );
    assert!(
        blocked_out
            .contains("\"kind\":\"read-after-write-hazard\",\"writer\":\"a\",\"reader\":\"c\""),
        "{blocked_out}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn fln_search_indexes_checked_lean_and_supports_text_and_type_pattern_queries() {
    let dir = temp_dir("search");
    let src = write_lean(
        &dir,
        "lib.lean",
        "\
inductive Color : Type where
  | red : Color
  | blue : Color

def flipColor (c : Color) : Color := c

def primaryRed : Color := Color.red
",
    );

    // 1. Lexical `--text` search.
    let text_res = Command::new(fln_bin())
        .args(["search", "--text", "--json", "flipColor"])
        .arg(&src)
        .output()
        .expect("run fln search --text");
    assert!(
        text_res.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&text_res.stderr)
    );
    let text_out = String::from_utf8_lossy(&text_res.stdout);
    assert!(
        text_out.contains("\"schema\":\"fln.search/1\""),
        "{text_out}"
    );
    assert!(text_out.contains("\"mode\":\"text\""), "{text_out}");
    assert!(text_out.contains("\"name\":\"flipColor\""), "{text_out}");
    assert!(text_out.contains("\"sourceKind\":\"lean\""), "{text_out}");
    assert!(text_out.contains("\"staleIndex\":false"), "{text_out}");

    // 2. Loogle-style `--pattern` type-shape search (`Color -> Color`).
    let pat_res = Command::new(fln_bin())
        .args(["search", "--pattern", "--json", "Color -> Color"])
        .arg(&src)
        .output()
        .expect("run fln search --pattern");
    assert!(
        pat_res.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&pat_res.stderr)
    );
    let pat_out = String::from_utf8_lossy(&pat_res.stdout);
    assert!(pat_out.contains("\"mode\":\"pattern\""), "{pat_out}");
    assert!(pat_out.contains("\"name\":\"flipColor\""), "{pat_out}");

    // 3. Human output & `--help`.
    let human = Command::new(fln_bin())
        .args(["search", "primaryRed"])
        .arg(&src)
        .output()
        .expect("run fln search human");
    assert!(human.status.success());
    let human_out = String::from_utf8_lossy(&human.stdout);
    assert!(human_out.contains("primaryRed"), "{human_out}");

    let help = Command::new(fln_bin())
        .args(["search", "--help"])
        .output()
        .expect("run fln search --help");
    assert!(help.status.success());
    assert!(String::from_utf8_lossy(&help.stdout).contains("fln search"));

    // 4. Emit a real checked `.olean` snapshot and search it directly via `fln search`.
    let olean_src = write_lean(
        &dir,
        "olean_lib.lean",
        "\
def flipNat (n : Nat) : Nat := n
def mainVal : Nat := flipNat 7
",
    );
    let olean_path = dir.join("lib.olean");
    let emit = Command::new(fln_bin())
        .arg("run")
        .arg("--emit-olean-snapshot")
        .arg(&olean_path)
        .arg(&olean_src)
        .output()
        .expect("emit olean snapshot");
    assert!(
        emit.status.success(),
        "emit olean failed: stdout={} stderr={}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr)
    );
    let olean_search = Command::new(fln_bin())
        .args(["search", "--pattern", "--json", "Nat -> Nat"])
        .arg(&olean_path)
        .output()
        .expect("run fln search on .olean");
    assert!(
        olean_search.status.success(),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&olean_search.stdout),
        String::from_utf8_lossy(&olean_search.stderr)
    );
    let olean_out = String::from_utf8_lossy(&olean_search.stdout);
    assert!(olean_out.contains("\"name\":\"flipNat\""), "{olean_out}");
    assert!(
        olean_out.contains("\"sourceKind\":\"olean\""),
        "{olean_out}"
    );

    // 5. Existing `fln diff` without `--source`/`--merge` still routes to `.olean` diff!
    let olean_diff = Command::new(fln_bin())
        .args(["diff", "--json"])
        .arg(&olean_path)
        .arg(&olean_path)
        .output()
        .expect("run fln diff on .olean");
    assert!(
        olean_diff.status.success(),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&olean_diff.stdout),
        String::from_utf8_lossy(&olean_diff.stderr)
    );
    assert!(
        String::from_utf8_lossy(&olean_diff.stdout).contains("\"schema\":\"fln.olean-diff/1\""),
        "{}",
        String::from_utf8_lossy(&olean_diff.stdout)
    );

    // 6. Searching for literal query `"help"` is NOT hijacked as `--help`,
    //    and `--text --pattern` rejects mutual exclusion with exit 2.
    let help_query = Command::new(fln_bin())
        .args(["search", "--json", "help"])
        .arg(&src)
        .output()
        .expect("run fln search for literal query help");
    assert!(help_query.status.success());
    assert!(
        String::from_utf8_lossy(&help_query.stdout).contains("\"schema\":\"fln.search/1\""),
        "{}",
        String::from_utf8_lossy(&help_query.stdout)
    );
    let search_conflict = Command::new(fln_bin())
        .args(["search", "--text", "--pattern", "flipColor"])
        .arg(&src)
        .output()
        .expect("run fln search --text --pattern");
    assert_eq!(search_conflict.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&search_conflict.stderr).contains("mutually exclusive"),
        "{}",
        String::from_utf8_lossy(&search_conflict.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}
