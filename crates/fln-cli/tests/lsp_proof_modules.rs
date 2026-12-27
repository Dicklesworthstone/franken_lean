//! Installed editor proof checking, source imports, open-buffer authority and reuse.
#![forbid(unsafe_code)]
use fln_server::{json_string as q, transport};
use std::io::{BufReader, Cursor, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "support/tiny_init.rs"]
mod tiny_init;

static NEXT: AtomicUsize = AtomicUsize::new(0);
fn scratch() -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "fln-lsp-proof-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&path).unwrap();
    path
}
fn uri(path: &Path) -> String {
    let path = path.to_str().unwrap().replace('\\', "/");
    let mut result = String::from("file://");
    if !path.starts_with('/') {
        result.push('/');
    }
    for byte in path.bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'/' | b':' | b'-' | b'.' | b'_' | b'~') {
            result.push(char::from(byte));
        } else {
            result.push_str(&format!("%{byte:02X}"));
        }
    }
    result
}
fn notify(method: &str, params: String) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":{},\"params\":{params}}}",
        q(method)
    )
}
fn open(uri: &str, text: &str) -> String {
    notify(
        "textDocument/didOpen",
        format!(
            "{{\"textDocument\":{{\"uri\":{},\"version\":1,\"languageId\":\"lean4\",\"text\":{}}}}}",
            q(uri),
            q(text)
        ),
    )
}
fn change(uri: &str, version: usize, text: &str) -> String {
    notify(
        "textDocument/didChange",
        format!(
            "{{\"textDocument\":{{\"uri\":{},\"version\":{version}}},\"contentChanges\":[{{\"text\":{}}}]}}",
            q(uri),
            q(text)
        ),
    )
}
fn document(method: &str, uri: &str) -> String {
    notify(
        method,
        format!("{{\"textDocument\":{{\"uri\":{}}}}}", q(uri)),
    )
}
fn wait(uri: &str, version: usize, id: usize) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"textDocument/waitForDiagnostics\",\"params\":{{\"uri\":{},\"version\":{version}}}}}",
        q(uri)
    )
}
fn run(binary: &str, args: &[&str], events: &[String]) -> Vec<String> {
    let mut frames = Vec::new();
    for body in [
        r#"{"jsonrpc":"2.0","id":0,"method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
    ]
    .iter()
    .copied()
    .chain(events.iter().map(String::as_str))
    .chain([
        r#"{"jsonrpc":"2.0","id":999,"method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ]) {
        transport::write_message(&mut frames, body.as_bytes()).unwrap();
    }
    let mut child = Command::new(binary)
        .envs(tiny_init::environment())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&frames).unwrap();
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
    let mut reader = BufReader::new(Cursor::new(output.stdout));
    let mut messages = Vec::new();
    while let Some(body) = transport::read_message(&mut reader).unwrap() {
        messages.push(String::from_utf8(body).unwrap());
    }
    assert!(
        !messages
            .iter()
            .any(|m| m.contains("malformed diagnostic callback")
                || m.contains("ambiguous diagnostic callback")),
        "{messages:#?}"
    );
    messages
}
fn fln(events: &[String]) -> Vec<String> {
    run(env!("CARGO_BIN_EXE_fln"), &["serve-lsp"], events)
}
fn successes(messages: &[String]) -> Vec<&str> {
    messages
        .iter()
        .filter(|m| m.contains("$/frankenLean/sourceCheck"))
        .map(String::as_str)
        .collect()
}
fn errors<'a>(messages: &'a [String], uri: &str) -> Vec<&'a str> {
    messages
        .iter()
        .filter(|m| {
            m.contains("publishDiagnostics")
                && m.contains(&q(uri))
                && m.contains("\"diagnostics\":[{")
        })
        .map(String::as_str)
        .collect()
}

#[test]
fn module_prelude_editor_checks_use_an_unseeded_session_and_recover() {
    let uri = "untitled:PrivateModule.lean";
    let seeded = "def answer : Nat := 42";
    // Without `noncomputable` the pin compiles these, and says "Unknown constant `lcAny`".
    let private = "module\nprelude\nnoncomputable def identity.{u} {A : Sort u} (x : A) : A := x\nnoncomputable def use.{u} {A : Sort u} (x : A) : A := identity x";
    let messages = fln(&[
        open(uri, seeded),
        wait(uri, 1, 31),
        change(uri, 2, "module\nprelude\ndef seedLeak : Nat := 42"),
        wait(uri, 2, 32),
        change(uri, 3, private),
        wait(uri, 3, 33),
        change(uri, 4, seeded),
        wait(uri, 4, 34),
    ]);
    let successful = successes(&messages);
    assert_eq!(successful.len(), 3, "{messages:#?}");
    assert!(successful[1].contains("\"commands\":2"), "{messages:#?}");
    assert!(
        successful[2].contains("\"reusedModules\":1"),
        "{messages:#?}"
    );
    assert_eq!(errors(&messages, uri).len(), 1, "{messages:#?}");
}

#[test]
fn both_installed_server_doors_check_proofs_records_and_registered_simp() {
    let source = "namespace Library\n@[simp] def wrap (n : Nat) : Nat := n\ntheorem checked (n : Nat) : wrap n = n := by simp\nend Library\nstructure Box where\n  value : Nat\ndef boxed : Box := { value := 7 }\ntheorem field : boxed.value = 7 := by rfl";
    for (binary, args) in [
        (env!("CARGO_BIN_EXE_fln"), &["serve-lsp"][..]),
        (env!("CARGO_BIN_EXE_lean"), &["--server"][..]),
    ] {
        let messages = run(binary, args, &[open("untitled:NativeProof.lean", source)]);
        let success = successes(&messages);
        assert_eq!(success.len(), 1, "{messages:#?}");
        // The checked declarations include `Library.wrap.eq_1`, generated by
        // the simp attribute, in addition to the two source-written theorems.
        assert!(success[0].contains("\"theorems\":3"), "{messages:#?}");
        // An open file is run as `lean` runs it.
        assert!(success[0].contains("\"executed\":true"));
        assert!(errors(&messages, "untitled:NativeProof.lean").is_empty());
    }
}

#[test]
fn an_unsaved_entry_checks_disk_imports_and_textless_save_reuses_the_graph() {
    let root = scratch();
    std::fs::write(
        root.join("Lib.lean"),
        "@[simp] def wrap (n : Nat) : Nat := n",
    )
    .unwrap();
    let entry = uri(&root.join("Unsaved Main.lean"));
    let messages = fln(&[
        open(
            &entry,
            "import Lib\ntheorem use (n : Nat) : wrap n = n := by simp",
        ),
        document("textDocument/didSave", &entry),
    ]);
    let success = successes(&messages);
    assert_eq!(success.len(), 2, "{messages:#?}");
    assert!(success[0].contains("\"elaboratedModules\":2"));
    assert!(success[1].contains("\"reusedModules\":2"));
    assert!(success[1].contains("\"replayedDeclarations\":0"));
    assert!(errors(&messages, &entry).is_empty());
    assert!(!root.join("Unsaved Main.lean").exists());
}

#[test]
fn open_imports_override_disk_and_closed_imports_return_to_disk_without_stale_hits() {
    let root = scratch();
    std::fs::write(root.join("Lib.lean"), "def value := 0").unwrap();
    let lib = uri(&root.join("Lib.lean"));
    let entry = uri(&root.join("Main.lean"));
    let messages = fln(&[
        open(&lib, "def value := 7"),
        wait(&lib, 1, 21),
        open(&entry, "import Lib\ntheorem use : value = 7 := by rfl"),
        wait(&entry, 1, 22),
        change(&lib, 2, "def value := 9"),
        wait(&lib, 2, 23),
        document("textDocument/didSave", &entry),
        change(&entry, 2, "import Lib\ntheorem use : value = 9 := by rfl"),
        wait(&entry, 2, 24),
        document("textDocument/didClose", &lib),
        document("textDocument/didSave", &entry),
        change(&entry, 3, "import Lib\ntheorem use : value = 0 := by rfl"),
    ]);
    assert_eq!(successes(&messages).len(), 5, "{messages:#?}");
    assert_eq!(errors(&messages, &entry).len(), 4, "{messages:#?}");
    assert_eq!(
        std::fs::read_to_string(root.join("Lib.lean")).unwrap(),
        "def value := 0"
    );
}

#[test]
fn invalidated_open_imports_block_disk_fallback_and_diagnostic_waits_then_recover() {
    let root = scratch();
    std::fs::write(root.join("Lib.lean"), "def value := 7").unwrap();
    let lib = uri(&root.join("Lib.lean"));
    let entry = uri(&root.join("Main.lean"));
    let rejected = notify(
        "textDocument/didChange",
        format!(
            "{{\"textDocument\":{{\"uri\":{},\"version\":2}},\"contentChanges\":false}}",
            q(&lib)
        ),
    );
    let repaired = notify(
        "textDocument/didSave",
        format!(
            "{{\"textDocument\":{{\"uri\":{}}},\"text\":\"def value := 7\"}}",
            q(&lib)
        ),
    );
    let messages = fln(&[
        open(&lib, "def value := 7"),
        wait(&lib, 1, 22),
        open(&entry, "import Lib\ntheorem use : value = 7 := by rfl"),
        rejected,
        document("textDocument/didSave", &entry),
        wait(&entry, 1, 23),
        repaired,
        document("textDocument/didSave", &entry),
        wait(&entry, 1, 24),
    ]);
    assert!(
        messages
            .iter()
            .any(|m| m.contains("disk fallback is forbidden")),
        "{messages:#?}"
    );
    assert!(
        messages
            .iter()
            .any(|m| m.contains("\"id\":23") && m.contains("\"error\"")),
        "{messages:#?}"
    );
    assert!(
        messages
            .iter()
            .any(|m| m.contains("\"id\":24") && m.contains("\"result\":{}")),
        "{messages:#?}"
    );
    assert_eq!(successes(&messages).len(), 5, "{messages:#?}");
}

#[test]
fn a_new_open_import_can_supply_source_without_an_on_disk_file() {
    let root = scratch();
    let lib = uri(&root.join("NewLibrary.lean"));
    let entry = uri(&root.join("Main.lean"));
    let messages = fln(&[
        open(&lib, "def value := 13"),
        open(
            &entry,
            "import NewLibrary\ntheorem use : value = 13 := by rfl",
        ),
    ]);
    assert_eq!(successes(&messages).len(), 2, "{messages:#?}");
    assert!(errors(&messages, &entry).is_empty());
    assert!(!root.join("NewLibrary.lean").exists());
}

#[test]
fn unrelated_documents_cannot_lend_declarations_and_false_proofs_do_not_poison_recovery() {
    let messages = fln(&[
        open("untitled:Library.lean", "def secret := 7"),
        open(
            "untitled:Main.lean",
            "theorem stolen : secret = 7 := by rfl",
        ),
        wait("untitled:Main.lean", 1, 41),
        change(
            "untitled:Main.lean",
            2,
            "theorem falseProof : (0 : Nat) = 1 := by rfl",
        ),
        wait("untitled:Main.lean", 2, 42),
        change(
            "untitled:Main.lean",
            3,
            "theorem repaired : (7 : Nat) = 7 := by rfl",
        ),
    ]);
    assert_eq!(successes(&messages).len(), 2, "{messages:#?}");
    assert_eq!(
        errors(&messages, "untitled:Main.lean").len(),
        2,
        "{messages:#?}"
    );
}

#[test]
fn resource_stops_are_nonanswers_and_do_not_reuse_an_old_success() {
    let document_uri = "untitled:Limit.lean";
    let messages = fln(&[
        open(document_uri, "def valid := 7"),
        wait(document_uri, 1, 30),
        change(document_uri, 2, &" ".repeat(1024 * 1024 + 1)),
        wait(document_uri, 2, 31),
        change(document_uri, 3, "theorem valid : (7 : Nat) = 7 := by rfl"),
        wait(document_uri, 3, 32),
    ]);
    assert!(
        messages
            .iter()
            .any(|m| m.contains("diagnosticOutcome") && m.contains("resource")),
        "{messages:#?}"
    );
    assert!(
        messages
            .iter()
            .any(|m| m.contains("\"id\":31") && m.contains("\"error\"")),
        "{messages:#?}"
    );
    assert!(
        messages
            .iter()
            .any(|m| m.contains("\"id\":32") && m.contains("\"result\":{}")),
        "{messages:#?}"
    );
    assert_eq!(successes(&messages).len(), 2);
}

#[test]
fn what_a_command_prints_is_an_information_at_that_command() {
    let source = "def seven := 7\n#check seven";
    let messages = fln(&[open("untitled:Printed.lean", source)]);
    assert_eq!(successes(&messages).len(), 1, "{messages:#?}");
    let shown = errors(&messages, "untitled:Printed.lean");
    assert_eq!(shown.len(), 1, "{messages:#?}");
    for part in [
        r#""range":{"start":{"line":1,"character":0},"end":{"line":1,"character":6}}"#,
        r#""severity":3"#,
        r#""message":"seven : Nat""#,
    ] {
        assert!(shown[0].contains(part), "{part}: {messages:#?}");
    }
}

#[test]
fn unexpected_token_parse_errors_publish_the_pins_full_range() {
    let lib = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .filter(|path| path.join("Init/Core.olean").is_file());
    assert!(
        lib.is_some() || std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
        "set FLN_REFERENCE_LIB to the pinned Reference lib/lean"
    );
    let pinned = lib.map(|l| l.parent().unwrap().parent().unwrap().join("bin/lean"));
    let root = scratch();
    let empty_lib = root.join("empty-lib");
    std::fs::create_dir_all(&empty_lib).unwrap();

    for (label, source, start_line, start_char, end_line, end_char) in [
        (
            "spaces-before-token",
            "prelude\n#check (1   ]\n",
            1,
            9,
            1,
            13,
        ),
        ("touching-token", "prelude\n#check (1]\n", 1, 9, 1, 10),
        (
            "crlf-before-token",
            "prelude\r\n#check (1\r\n   ]\r\n",
            1,
            9,
            2,
            4,
        ),
        ("unexpected-eoi", "prelude\n#check (1\n", 2, 0, 2, 0),
    ] {
        let doc = format!("untitled:Range_{label}.lean");
        let messages = fln(&[open(&doc, source), wait(&doc, 1, 70)]);
        let diags = errors(&messages, &doc);
        assert_eq!(diags.len(), 1, "{label}: {messages:#?}");
        let expected_range = format!(
            "\"range\":{{\"start\":{{\"line\":{start_line},\"character\":{start_char}}},\"end\":{{\"line\":{end_line},\"character\":{end_char}}}}}"
        );
        assert!(
            diags[0].contains(&expected_range),
            "{label}: expected {expected_range} in {}",
            diags[0]
        );
        if let Some(ref lean) = pinned {
            let file = root.join(format!("Range_{label}.lean"));
            std::fs::write(&file, source).unwrap();
            let pin = Command::new(lean)
                .args(["--json"])
                .arg(&file)
                .env("LEAN_PATH", &empty_lib)
                .env("LEAN_BACKTRACE", "0")
                .output()
                .unwrap();
            assert_eq!(pin.status.code(), Some(1), "{label} pin: {pin:?}");
            let pin_json = String::from_utf8_lossy(&pin.stdout);
            let pin_pos = format!(
                "\"pos\":{{\"column\":{start_char},\"line\":{}}}",
                start_line + 1
            );
            assert!(pin_json.contains(&pin_pos), "{label}: pin={pin_json}");
            if label == "unexpected-eoi" {
                assert!(
                    pin_json.contains("\"endPos\":null"),
                    "{label}: pin={pin_json}"
                );
            } else {
                let pin_end = format!(
                    "\"endPos\":{{\"column\":{end_char},\"line\":{}}}",
                    end_line + 1
                );
                assert!(pin_json.contains(&pin_end), "{label}: pin={pin_json}");
            }
        }
    }
}

#[path = "lsp_proof_modules/reactive.rs"]
mod reactive;

#[path = "lsp_proof_modules/watched.rs"]
mod watched;
