//! Installed native query requests use the real proof worker and editor sources.
#![forbid(unsafe_code)]
use std::io::{Cursor, Write};
use std::process::{Command, Stdio};

#[path = "support/tiny_init.rs"]
mod tiny_init;

fn quote(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
fn open(uri: &str, text: &str) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"version\":1,\"text\":{}}}}}}}",
        quote(uri),
        quote(text)
    )
}
fn change(uri: &str, version: i64, text: &str) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":{},\"version\":{version}}},\"contentChanges\":[{{\"text\":{}}}]}}}}",
        quote(uri),
        quote(text)
    )
}
fn query(id: &str, method: &str, uri: &str, line: usize, column: usize) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":{},\"params\":{{\"textDocument\":{{\"uri\":{}}},\"position\":{{\"line\":{line},\"character\":{column}}}}}}}",
        quote(id),
        quote(method),
        quote(uri)
    )
}
fn fln_lsp() -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_fln"));
    command.arg("serve-lsp").envs(tiny_init::environment());
    command
}

fn both_servers() -> [Command; 2] {
    let mut lean = Command::new(env!("CARGO_BIN_EXE_lean"));
    lean.arg("--server").envs(tiny_init::environment());
    [fln_lsp(), lean]
}

fn run(mut server: Command, messages: Vec<String>) -> Vec<String> {
    let mut wire = Vec::new();
    for m in [
        r#"{"jsonrpc":"2.0","id":"init","method":"initialize","params":{}}"#.to_owned(),
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#.to_owned(),
    ]
    .into_iter()
    .chain(messages)
    .chain([
        r#"{"jsonrpc":"2.0","id":"end","method":"shutdown"}"#.to_owned(),
        r#"{"jsonrpc":"2.0","method":"exit"}"#.to_owned(),
    ]) {
        fln_server::transport::write_message(&mut wire, m.as_bytes()).unwrap();
    }
    let mut child = server
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&wire).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut stream = Cursor::new(output.stdout);
    let mut replies = Vec::new();
    while let Some(body) = fln_server::transport::read_message(&mut stream).unwrap() {
        replies.push(String::from_utf8(body).unwrap());
    }
    replies
}
fn reply<'a>(messages: &'a [String], id: &str) -> &'a str {
    let key = format!("\"id\":{}", quote(id));
    let found: Vec<_> = messages.iter().filter(|m| m.contains(&key)).collect();
    assert_eq!(found.len(), 1, "{id}: {messages:#?}");
    found[0]
}
const URI: &str = "file:///tmp/Native%20Goals.lean";

#[test]
fn both_installed_doors_show_real_unfinished_goals_and_local_hover() {
    let unfinished = "theorem pending (P : Prop) (h : P) : P := by";
    let complete = "theorem pending (P : Prop) (h : P) : P := by\n  exact h";
    for server in both_servers() {
        let messages = run(
            server,
            vec![
                open(URI, unfinished),
                query("goal", "$/lean/plainGoal", URI, 0, unfinished.len()),
                change(URI, 2, complete),
                query("done", "$/lean/plainGoal", URI, 1, 999),
                query("hover", "textDocument/hover", URI, 1, 8),
            ],
        );
        assert!(reply(&messages, "init").contains("\"hoverProvider\":true"));
        assert!(
            reply(&messages, "goal").contains("P : Prop\\nh : P\\n⊢ P"),
            "{messages:#?}"
        );
        assert!(
            reply(&messages, "done").contains("\"goals\":[]"),
            "{messages:#?}"
        );
        assert!(
            reply(&messages, "hover").contains("\"value\":\"h : P\""),
            "{messages:#?}"
        );
        let goal_position = messages
            .iter()
            .position(|m| m == reply(&messages, "goal"))
            .unwrap();
        assert!(
            !messages[..goal_position]
                .iter()
                .any(|m| m.contains("$/frankenLean/sourceCheck")),
            "unfinished theorem was reported as checked"
        );
        assert!(
            messages[..goal_position]
                .iter()
                .any(|m| m.contains("publishDiagnostics") && !m.contains("\"diagnostics\":[]"))
        );
    }
}
#[test]
fn plain_goals_at_the_end_of_a_crlf_line_match_lf_after_an_edit() {
    let lf = "-- 😀\ntheorem pending (α : Prop) (h : α) : α := by\n  exact h\n";
    let crlf = lf.replace('\n', "\r\n");
    for server in both_servers() {
        let messages = run(
            server,
            vec![
                open(URI, &crlf),
                query("open", "$/lean/plainGoal", URI, 1, 999),
                query("done", "$/lean/plainGoal", URI, 2, 999),
                change(URI, 2, lf),
                query("after-edit", "$/lean/plainGoal", URI, 1, 999),
            ],
        );
        for id in ["open", "after-edit"] {
            assert!(
                reply(&messages, id).contains("α : Prop\\nh : α\\n⊢ α"),
                "{messages:#?}"
            );
        }
        assert!(
            reply(&messages, "done").contains(r#""goals":[]"#),
            "{messages:#?}"
        );
    }
}

#[test]
fn real_multiple_goals_keep_their_own_context() {
    let source = "theorem pending (P Q : Prop) (h : P) (k : Q) : And P Q := by\n  constructor\n  exact h\n  exact k";
    let messages = run(
        fln_lsp(),
        vec![
            open(URI, source),
            query("split", "$/lean/plainGoal", URI, 2, 2),
        ],
    );
    let answer = reply(&messages, "split");
    assert!(answer.contains("⊢ P"));
    assert!(answer.contains("⊢ Q"));
    assert!(
        answer.contains("\",\""),
        "expected two separate goals: {answer}"
    );
}
#[test]
fn query_lifecycle_never_falls_back_to_stale_or_invalid_text() {
    let source = "theorem pending (P : Prop) : P := by";
    let corrupt = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":{},\"version\":3}},\"contentChanges\":false}}}}",
        quote(URI)
    );
    let close = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didClose\",\"params\":{{\"textDocument\":{{\"uri\":{}}}}}}}",
        quote(URI)
    );
    let messages = run(
        fln_lsp(),
        vec![
            open(URI, source),
            change(URI, 2, "theorem pending : False := by"),
            change(URI, 1, source),
            query("new", "$/lean/plainGoal", URI, 0, 999),
            corrupt,
            query("invalid", "$/lean/plainGoal", URI, 0, 999),
            change(URI, 4, source),
            query("recover", "$/lean/plainGoal", URI, 0, 999),
            close,
            query("closed", "$/lean/plainGoal", URI, 0, 999),
        ],
    );
    assert!(reply(&messages, "new").contains("⊢ False"));
    assert!(reply(&messages, "invalid").contains("\"code\":-32803"));
    assert!(reply(&messages, "recover").contains("⊢ P"));
    assert!(reply(&messages, "closed").contains("\"result\":null"));
}
#[test]
fn unicode_hover_uses_original_utf16_ranges_and_rejects_bad_coordinates() {
    let source =
        "def emoji : String := \"😀\"\r\ntheorem pending (P : Prop) (β : P) : P := by\r\n  exact β";
    let mut duplicate = query("duplicate", "textDocument/hover", URI, 2, 8);
    duplicate = duplicate.replace("\"line\":2", "\"line\":2,\"line\":1");
    let messages = run(
        fln_lsp(),
        vec![
            open(URI, source),
            query("unicode", "textDocument/hover", URI, 2, 8),
            query("split", "textDocument/hover", URI, 0, 24),
            duplicate,
        ],
    );
    assert!(
        reply(&messages, "unicode").contains("β : P"),
        "{messages:#?}"
    );
    assert!(reply(&messages, "unicode").contains("\"start\":{\"line\":2,\"character\":8}"));
    assert!(reply(&messages, "duplicate").contains("\"code\":-32602"));
    assert!(
        reply(&messages, "split").contains("\"code\":-32602"),
        "{messages:#?}"
    );
}
#[test]
fn invalid_prefix_and_earlier_tactic_failures_are_not_successful_queries() {
    let messages = run(
        fln_lsp(),
        vec![
            open(URI, "def bad : Nat := true\ntheorem pending : False := by"),
            query("prefix", "$/lean/plainGoal", URI, 1, 999),
            change(
                URI,
                2,
                "theorem pending : False := by\n  exact True.intro\n  skip",
            ),
            query("tactic", "$/lean/plainGoal", URI, 2, 2),
        ],
    );
    assert!(reply(&messages, "prefix").contains("\"code\":-32803"));
    assert!(reply(&messages, "tactic").contains("\"code\":-32803"));
}
#[test]
fn queries_check_the_current_unsaved_import_closure() {
    let base = "file:///tmp/GoalBase.lean";
    let main = "file:///tmp/GoalMain.lean";
    let source = "import GoalBase\ntheorem pending : Nat := by\n  exact value";
    let messages = run(
        fln_lsp(),
        vec![
            open(base, "def value : Nat := 42"),
            open(main, source),
            query("imported", "textDocument/hover", main, 2, 8),
            change(base, 2, "def value : Bool := true"),
            query("changed", "textDocument/hover", main, 2, 8),
        ],
    );
    assert!(
        reply(&messages, "imported").contains("value : Nat"),
        "{messages:#?}"
    );
    // The old Nat environment must not answer after an accepted Bool edit.
    assert!(!reply(&messages, "changed").contains("value : Nat"));
    assert!(
        reply(&messages, "changed").contains("\"code\":-32803")
            || reply(&messages, "changed").contains("value : Bool")
    );
}

#[test]
fn public_goals_and_hover_use_the_checked_exported_prefix_even_on_cache_hits() {
    let uri = "untitled:PublicModuleGoals.lean";
    let prefix = "module\nprelude\ndef hidden (A : Type) (x : A) : A := x\n@[expose] public def identity (A : Type) (x : A) : A := x\n";
    let pending = format!("{prefix}@[expose] public def use (A : Type) (x : A) : A := by");
    let complete = format!("{pending}\n  exact identity A x");
    let invalid = format!("{pending}\n  exact hidden A x");
    let private =
        format!("{prefix}private def use (A : Type) (x : A) : A := by\n  exact hidden A x");
    for server in both_servers() {
        let messages = run(
            server,
            vec![
                open(uri, &pending),
                query("public-goal", "$/lean/plainGoal", uri, 4, 999),
                query("warm-public-goal", "$/lean/plainGoal", uri, 4, 999),
                change(uri, 2, &complete),
                query("public-hover", "textDocument/hover", uri, 5, 8),
                change(uri, 3, &invalid),
                query("private-leak", "textDocument/hover", uri, 5, 8),
                change(uri, 4, &private),
                query("private-hover", "textDocument/hover", uri, 5, 8),
                change(uri, 5, &complete),
                query("recovered-public-hover", "textDocument/hover", uri, 5, 8),
            ],
        );
        for id in ["public-goal", "warm-public-goal"] {
            assert!(
                reply(&messages, id).contains("A : Type\\nx : A\\n⊢ A"),
                "{messages:#?}"
            );
        }
        for id in ["public-hover", "recovered-public-hover"] {
            let hover = reply(&messages, id);
            assert!(hover.contains("identity :"), "{messages:#?}");
            assert!(!hover.contains("_private"), "{hover}");
        }
        assert!(
            reply(&messages, "private-leak").contains("\"code\":-32803"),
            "{messages:#?}"
        );
        assert!(
            reply(&messages, "private-hover").contains("hidden"),
            "{messages:#?}"
        );
        assert!(
            !reply(&messages, "private-hover").contains("\"code\":-32803"),
            "{messages:#?}"
        );
    }
}

#[test]
fn module_queries_restore_each_worlds_scoped_instance_chronology_on_cache_hits() {
    let base_uri = "file:///tmp/ScopeGoalBase.lean";
    let hidden_uri = "file:///tmp/ScopeGoalHidden.lean";
    let uri = "file:///tmp/ScopeGoalMain.lean";
    let base = "module\nprelude\n@[expose] public section\ninductive Token where\n | first\n | second\n | third\nclass Pick where\n value : Token\ninstance fallback : Pick := Pick.mk Token.first\nnamespace Chosen\ndef dictionary : Pick := Pick.mk Token.second\nattribute [scoped instance] dictionary\nend Chosen";
    let hidden = "module\nprelude\npublic import ScopeGoalBase\n@[expose] public section\ninstance hidden : Pick := Pick.mk Token.third";
    let prefix = "module\nprelude\npublic import ScopeGoalBase\nimport ScopeGoalHidden\nopen scoped Chosen\n@[expose] public section\ndef later : Pick := Pick.mk Token.first\nattribute [instance] later\nend\nprivate def localChoice : Pick := Pick.mk Token.third\nattribute [instance] localChoice\n";
    let public = format!(
        "{prefix}@[expose] public def verified (P : Token -> Prop) (h : P Token.first) : P Pick.value := by\n  exact h"
    );
    let private = format!(
        "{prefix}private def verified (P : Token -> Prop) (h : P Token.third) : P Pick.value := by\n  exact h"
    );
    let invalid = format!(
        "{prefix}@[expose] public def verified (P : Token -> Prop) (h : P Token.third) : P Pick.value := by\n  exact h"
    );
    let body_line = prefix.lines().count() + 1;
    for server in both_servers() {
        let messages = run(
            server,
            vec![
                open(base_uri, base),
                open(hidden_uri, hidden),
                open(uri, &public),
                query("public-scoped", "$/lean/plainGoal", uri, body_line, 999),
                query("warm-scoped", "$/lean/plainGoal", uri, body_line, 999),
                change(uri, 2, &private),
                query("private-scoped", "$/lean/plainGoal", uri, body_line, 999),
                change(uri, 3, &invalid),
                query("wrong-scoped", "$/lean/plainGoal", uri, body_line, 999),
                change(uri, 4, &public),
                query("recovered-scoped", "$/lean/plainGoal", uri, body_line, 999),
            ],
        );
        for id in [
            "public-scoped",
            "warm-scoped",
            "private-scoped",
            "recovered-scoped",
        ] {
            assert!(
                reply(&messages, id).contains("\"goals\":[]"),
                "{id}: {messages:#?}"
            );
        }
        assert!(
            reply(&messages, "wrong-scoped").contains("\"code\":-32803"),
            "{messages:#?}"
        );
    }
}

#[test]
fn mutual_import_goals_use_current_editor_text_and_recover_after_a_bad_group() {
    let data_uri = "file:///tmp/MutualGoalData.lean";
    let main_uri = "file:///tmp/MutualGoalMain.lean";
    let library = "mutual\n  inductive Tree (A : Type) where | node (value : A) (children : Forest A)\n  inductive Forest (A : Type) where | nil | cons (head : Tree A) (tail : Forest A)\nend";
    let source = "import MutualGoalData\ndef pending : Tree Nat := by";
    let branch = "import MutualGoalData\ntheorem pending (t : Tree Nat) (P : Tree Nat -> Prop) (h : P t) : P t := by\n  cases t with\n  | node n xs => exact h";
    let messages = run(
        fln_lsp(),
        vec![
            open(data_uri, library),
            open(main_uri, source),
            query("initial", "$/lean/plainGoal", main_uri, 1, 999),
            change(
                data_uri,
                2,
                "mutual inductive Tree where | mk (f : Forest -> Nat) inductive Forest where | mk (t : Tree) end",
            ),
            query("invalid", "$/lean/plainGoal", main_uri, 1, 999),
            change(data_uri, 3, library),
            query("recovered", "$/lean/plainGoal", main_uri, 1, 999),
            change(main_uri, 2, branch),
            query("field", "$/lean/plainGoal", main_uri, 3, 17),
            query("evidence", "textDocument/hover", main_uri, 3, 23),
        ],
    );
    for id in ["initial", "recovered"] {
        assert!(
            reply(&messages, id).contains("⊢ (Tree Nat)"),
            "{messages:#?}"
        );
    }
    assert!(
        reply(&messages, "invalid").contains("\"code\":-32803"),
        "{messages:#?}"
    );
    assert!(
        reply(&messages, "field").contains("n : Nat"),
        "{messages:#?}"
    );
    assert!(
        reply(&messages, "field").contains("xs : (Forest Nat)"),
        "{messages:#?}"
    );
    assert!(
        reply(&messages, "evidence").contains("h : (P"),
        "{messages:#?}"
    );
}

#[test]
fn public_theorem_queries_use_public_statements_and_private_proofs() {
    let uri = "untitled:PublicTheoremGoals.lean";
    let prefix = "module\nprelude\nprivate theorem hiddenProof (P : Prop) (h : P) : P := h\nprivate def Hidden (P : Prop) : Prop := P\n@[expose] public def Statement (P : Prop) : Prop := P\n";
    let pending = format!("{prefix}public theorem verified (P : Prop) (h : P) : Statement P := by");
    let complete = format!("{pending}\n  exact hiddenProof P h");
    let invalid_header = format!(
        "{prefix}public theorem verified (P : Prop) (h : P) : Hidden P := by\n  exact hiddenProof P h"
    );
    let invalid_proof = format!("{pending}\n  exact absentProof P h");
    let body_line = prefix.lines().count() + 1;
    for server in both_servers() {
        let messages = run(
            server,
            vec![
                open(uri, &pending),
                query("goal", "$/lean/plainGoal", uri, body_line - 1, 999),
                query("warm-goal", "$/lean/plainGoal", uri, body_line - 1, 999),
                change(uri, 2, &complete),
                query("private-hover", "textDocument/hover", uri, body_line, 8),
                query("proved", "$/lean/plainGoal", uri, body_line, 999),
                change(uri, 3, &invalid_header),
                query("hidden-header", "$/lean/plainGoal", uri, body_line, 999),
                change(uri, 4, &invalid_proof),
                query("bad-proof", "$/lean/plainGoal", uri, body_line, 999),
                change(uri, 5, &complete),
                query("recovered", "$/lean/plainGoal", uri, body_line, 999),
            ],
        );
        for id in ["goal", "warm-goal"] {
            assert!(
                reply(&messages, id).contains("P : Prop\\nh : P\\n⊢ (Statement P)"),
                "{messages:#?}"
            );
        }
        assert!(
            reply(&messages, "private-hover").contains("hiddenProof"),
            "{messages:#?}"
        );
        assert!(
            !reply(&messages, "private-hover").contains("\"code\":-32803"),
            "{messages:#?}"
        );
        for id in ["proved", "recovered"] {
            assert!(
                reply(&messages, id).contains("\"goals\":[]"),
                "{messages:#?}"
            );
        }
        for id in ["hidden-header", "bad-proof"] {
            assert!(
                reply(&messages, id).contains("\"code\":-32803"),
                "{messages:#?}"
            );
        }
    }
}
