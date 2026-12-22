#![forbid(unsafe_code)]

use std::io::{BufReader, Cursor, Write};
use std::process::{Command, Stdio};

#[path = "support/tiny_init.rs"]
mod tiny_init;

fn push_frame(stream: &mut Vec<u8>, body: &str) {
    fln_server::transport::write_message(stream, body.as_bytes()).unwrap();
}

fn run_session(
    binary: &str,
    arguments: &[&str],
    bodies: &[&str],
) -> (std::process::ExitStatus, Vec<String>, String) {
    let mut input = Vec::new();
    for body in bodies {
        push_frame(&mut input, body);
    }

    let mut child = Command::new(binary)
        .envs(tiny_init::environment())
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.as_mut().unwrap().write_all(&input).unwrap();
    drop(child.stdin.take());
    let output = child.wait_with_output().unwrap();

    let mut reader = BufReader::new(Cursor::new(output.stdout));
    let mut messages = Vec::new();
    while let Some(body) = fln_server::transport::read_message(&mut reader).unwrap() {
        messages.push(String::from_utf8(body).unwrap());
    }
    (
        output.status,
        messages,
        String::from_utf8(output.stderr).unwrap(),
    )
}

fn run_fln_session(bodies: &[&str]) -> (std::process::ExitStatus, Vec<String>, String) {
    run_session(env!("CARGO_BIN_EXE_fln"), &["serve-lsp"], bodies)
}

#[test]
fn real_fln_server_executes_full_document_lifecycle() {
    let (status, messages, stderr) = run_fln_session(&[
        r#"{"jsonrpc":"2.0","id":"init-1","method":"initialize","params":{"capabilities":{"general":{"positionEncodings":["utf-16"]}}}}"#,
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///tmp/FrankenLeanE2E.lean","languageId":"lean4","version":1,"text":"def answer := 42"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///tmp/FrankenLeanE2E.lean","version":2},"contentChanges":[{"text":"def answer := 43"}]}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":"file:///tmp/FrankenLeanE2E.lean"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":"file:///tmp/FrankenLeanE2E.lean"}}}"#,
        r#"{"jsonrpc":"2.0","id":99,"method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ]);

    assert!(status.success(), "stderr: {stderr}");
    assert!(
        stderr.is_empty(),
        "successful protocol output leaked to stderr: {stderr}"
    );
    assert!(messages.iter().any(|message| {
        message.contains("\"id\":\"init-1\"")
            && message.contains("\"positionEncoding\":\"utf-16\"")
            && message.contains("\"change\":2")
    }));
    assert!(
        messages.iter().any(|message| {
            message.contains("\"id\":99") && message.contains("\"result\":null")
        })
    );

    let progress_started = messages
        .iter()
        .filter(|message| message.contains("$/lean/fileProgress") && message.contains("\"kind\":1"))
        .count();
    let progress_finished = messages
        .iter()
        .filter(|message| {
            message.contains("$/lean/fileProgress") && message.contains("\"processing\":[]")
        })
        .count();
    assert_eq!(progress_started, 3, "messages: {messages:#?}");
    assert_eq!(progress_finished, 3, "messages: {messages:#?}");

    let document_uri = "file:///tmp/FrankenLeanE2E.lean";
    assert!(messages.iter().any(|message| {
        message.contains("textDocument/publishDiagnostics")
            && message.contains(document_uri)
            && message.contains("\"diagnostics\":[]")
    }));
    assert!(messages.last().is_some_and(|message| {
        message.contains("\"id\":99") && message.contains("\"result\":null")
    }));
}

#[test]
fn installed_lsp_doors_preserve_encoded_unsaved_document_identity() {
    const DOCUMENT_URI: &str = "file:///tmp/FrankenLean%20Unsaved.lean";
    let session = [
        r#"{"jsonrpc":"2.0","id":"init","method":"initialize","params":{"capabilities":{"general":{"positionEncodings":["utf-16"]}}}}"#,
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///tmp/FrankenLean%20Unsaved.lean","languageId":"lean4","version":1,"text":"def answer : Nat := missing"}}}"#,
        r#"{"jsonrpc":"2.0","id":"shutdown","method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ];

    for (label, binary, arguments) in [
        ("fln", env!("CARGO_BIN_EXE_fln"), &["serve-lsp"][..]),
        ("lean", env!("CARGO_BIN_EXE_lean"), &["--server"][..]),
    ] {
        let (status, messages, stderr) = run_session(binary, arguments, &session);
        assert!(status.success(), "{label} stderr: {stderr}");
        assert!(stderr.is_empty(), "{label} leaked stderr: {stderr}");

        let publications = messages
            .iter()
            .filter(|message| message.contains("textDocument/publishDiagnostics"))
            .collect::<Vec<_>>();
        let diagnostic = publications
            .iter()
            .copied()
            .find(|message| !message.contains("\"diagnostics\":[]"))
            .unwrap_or_else(|| panic!("{label} emitted no nonempty diagnostic: {messages:#?}"));
        assert!(
            diagnostic.contains(&format!("\"uri\":\"{DOCUMENT_URI}\"")),
            "{label} changed the document identity: {diagnostic}"
        );
        assert!(diagnostic.contains("\"causeClass\":\"engine-error\""));
        assert!(
            publications
                .iter()
                .all(|message| message.contains(DOCUMENT_URI)),
            "{label} split one document into multiple URI identities: {publications:#?}"
        );
        assert!(
            messages.iter().all(|message| !message.contains("%2520")),
            "{label} double-encoded the already escaped URI: {messages:#?}"
        );
    }
}

#[test]
fn fln_serve_lsp_rejects_trailing_arguments_before_transport_startup() {
    let output = Command::new(env!("CARGO_BIN_EXE_fln"))
        .args(["serve-lsp", "unexpected"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(
        String::from_utf8(output.stderr).unwrap(),
        "fln: serve-lsp does not accept arguments\n"
    );
}

// A syntax error must publish a diagnostic at the real source position, in LSP
// UTF-16 columns — not the file-head fallback the compatibility `project` entry
// produced. This exercises the full CLI bridge: the parser's byte offset is
// rebased into the file, converted to a Lean line/codepoint column, and the
// exact unsaved document is passed to `project_with_sources` so the codepoint
// column becomes a UTF-16 code unit.
//
// The document is:
//   line 1 (0-based 0): `def ok : Nat := 1`   — valid, so a good command does
//                                                not suppress a later error
//   line 2 (0-based 1): `def s : String := "🤖"@more`
// The offending `@` sits after `def s : String := "🤖"`. Its codepoint column is
// 21 (`def s : String := "` = 19, `🤖` = 1 codepoint, `"` = 1); its UTF-16 column
// is 22 because `🤖` is two UTF-16 code units. Asserting 22 (not 21) proves the
// source-aware conversion actually ran — a regression to `project` would leave
// the raw codepoint column 21, and the pre-fix code hardcoded line 0 column 0.
#[test]
fn syntax_error_reports_a_real_utf16_source_position() {
    let uri = "file:///tmp/PositionedError.lean";
    let (status, messages, stderr) = run_fln_session(&[
        r#"{"jsonrpc":"2.0","id":"init-1","method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///tmp/PositionedError.lean","languageId":"lean4","version":1,"text":"def ok : Nat := 1\ndef s : String := \"🤖\"@more"}}}"#,
        r#"{"jsonrpc":"2.0","id":99,"method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ]);

    assert!(status.success(), "stderr: {stderr}");
    let diagnostic = messages
        .iter()
        .find(|message| message.contains("publishDiagnostics") && message.contains(uri))
        .unwrap_or_else(|| panic!("no publishDiagnostics for {uri}: {messages:#?}"));

    assert!(
        diagnostic.contains(r#""start":{"line":1,"character":22}"#),
        "expected the diagnostic at line 1 (0-based) UTF-16 character 22, got: {diagnostic}"
    );
    // The pre-fix behaviour: a file-head fallback at line 0, column 0.
    assert!(
        !diagnostic.contains(r#""start":{"line":0,"character":0}"#),
        "diagnostic regressed to the hardcoded file-head position: {diagnostic}"
    );
    // The unconverted codepoint column would be 21; UTF-16 conversion makes it 22.
    assert!(
        !diagnostic.contains(r#""line":1,"character":21}"#),
        "diagnostic kept the raw codepoint column; source-aware UTF-16 conversion did not run: {diagnostic}"
    );
}

// A kernel rejection — the common "type error" in the bounded source subset —
// carries no source position of its own, so before route (a) it landed at the
// file head. The command loop now attaches the failing command's byte offset to
// `EngineExecutionError::BatchCommand`, and `primary_source_offset` falls back to
// it, so the diagnostic lands on the command's line.
//
// Document:
//   line 1 (0-based 0): `def ok : Nat := 1`   — valid
//   line 2 (0-based 1): `def bad : Type := Type` — a `Type 1` body under a `Type`
//                        declaration. The pin refuses it while elaborating ("Type
//                        mismatch"), and so does FrankenLean now, as a refused conversion
//                        between the two sorts. Before, it reached K1
//                        (DefinitionTypeMismatch). The position rule is the same for either
//                        stage: an elaboration failure carries no token position either.
// The failing command starts at byte 18 (the start of line 2), so the diagnostic
// must publish at line 1, not the hardcoded file-head line 0.
#[test]
fn kernel_rejection_reports_the_command_line_not_the_file_head() {
    let uri = "file:///tmp/KernelReject.lean";
    let (status, messages, stderr) = run_fln_session(&[
        r#"{"jsonrpc":"2.0","id":"init-1","method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///tmp/KernelReject.lean","languageId":"lean4","version":1,"text":"def ok : Nat := 1\ndef bad : Type := Type"}}}"#,
        r#"{"jsonrpc":"2.0","id":99,"method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ]);

    assert!(status.success(), "stderr: {stderr}");
    let diagnostic = messages
        .iter()
        .find(|message| {
            message.contains("publishDiagnostics")
                && message.contains(uri)
                && message.contains("diagnostics\":[{")
        })
        .unwrap_or_else(|| panic!("no nonempty publishDiagnostics for {uri}: {messages:#?}"));

    // Sanity: this really is the second command's refused conversion, not a parse error.
    assert!(
        diagnostic
            .contains("command 1, byte 18: frontend refused source: elaboration refused source")
            && diagnostic.contains("not definitionally equal"),
        "expected the second command's elaboration refusal, got: {diagnostic}"
    );
    assert!(
        diagnostic.contains(r#""start":{"line":1,"character":0}"#),
        "expected the kernel rejection at line 1 (the failing command), got: {diagnostic}"
    );
    assert!(
        !diagnostic.contains(r#""start":{"line":0,"character":0}"#),
        "kernel rejection regressed to the hardcoded file-head position: {diagnostic}"
    );
}

fn lsp_response_index(messages: &[String], id: &str) -> usize {
    let field = format!("\"id\":{}", fln_server::json_string(id));
    let indices = messages
        .iter()
        .enumerate()
        .filter_map(|(index, message)| message.contains(&field).then_some(index))
        .collect::<Vec<_>>();
    assert_eq!(
        indices.len(),
        1,
        "expected one response for {id}: {messages:#?}"
    );
    indices[0]
}

#[test]
fn installed_lsp_doors_apply_ordered_utf16_edits_and_clear_repaired_diagnostics() {
    const URI: &str = "file:///tmp/Incremental%20Unsaved.lean";
    let session = [
        r#"{"jsonrpc":"2.0","id":"init","method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///tmp/Incremental%20Unsaved.lean","languageId":"lean4","version":1,"text":"def ok : Nat := 1\ndef s : String := \"🤖\""}}}"#,
        r#"{"jsonrpc":"2.0","id":"opened","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/Incremental%20Unsaved.lean","version":1}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///tmp/Incremental%20Unsaved.lean","version":2},"contentChanges":[{"range":{"start":{"line":1,"character":19},"end":{"line":1,"character":21}},"rangeLength":2,"text":"🤖🤖"},{"range":{"start":{"line":1,"character":24},"end":{"line":1,"character":24}},"text":"@more"},{"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":0}},"text":"\n"}]}}"#,
        r#"{"jsonrpc":"2.0","id":"changed","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/Incremental%20Unsaved.lean","version":2}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":"file:///tmp/Incremental%20Unsaved.lean"}}}"#,
        r#"{"jsonrpc":"2.0","id":"saved","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/Incremental%20Unsaved.lean","version":2}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///tmp/Incremental%20Unsaved.lean","version":3},"contentChanges":[{"range":{"start":{"line":2,"character":24},"end":{"line":2,"character":29}},"rangeLength":5,"text":""}]}}"#,
        r#"{"jsonrpc":"2.0","id":"repaired","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/Incremental%20Unsaved.lean","version":3}}"#,
        r#"{"jsonrpc":"2.0","id":"shutdown","method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ];
    for (label, binary, arguments) in [
        ("fln", env!("CARGO_BIN_EXE_fln"), &["serve-lsp"][..]),
        ("lean", env!("CARGO_BIN_EXE_lean"), &["--server"][..]),
    ] {
        let (status, messages, stderr) = run_session(binary, arguments, &session);
        assert!(status.success(), "{label}: {stderr}");
        assert!(stderr.is_empty(), "{label}: {stderr}");
        assert!(messages[lsp_response_index(&messages, "init")].contains(r#""change":2"#));
        let opened = lsp_response_index(&messages, "opened");
        let changed = lsp_response_index(&messages, "changed");
        let saved = lsp_response_index(&messages, "saved");
        let repaired = lsp_response_index(&messages, "repaired");
        for index in [opened, changed, saved, repaired] {
            assert!(
                messages[index].contains(r#""result":{}"#),
                "{label}: {messages:#?}"
            );
            // Completion must follow processing, not merely acceptance of text.
            assert!(messages[index - 1].contains(r#""processing":[]"#));
        }
        for window in [
            &messages[opened + 1..changed],
            &messages[changed + 1..saved],
        ] {
            let diagnostics = window
                .iter()
                .filter(|message| {
                    message.contains("textDocument/publishDiagnostics")
                        && message.contains(r#""diagnostics":[{"#)
                })
                .collect::<Vec<_>>();
            assert_eq!(diagnostics.len(), 1, "{label}: {window:#?}");
            assert!(diagnostics[0].contains(URI));
            assert!(diagnostics[0].contains(r#""start":{"line":2,"character":24}"#));
        }
        let repair = &messages[saved + 1..repaired];
        assert!(repair.iter().any(|message| {
            message.contains("textDocument/publishDiagnostics")
                && message.contains(URI)
                && message.contains(r#""diagnostics":[]"#)
        }));
        assert!(
            !repair
                .iter()
                .any(|message| message.contains(r#""diagnostics":[{"#))
        );
        assert_eq!(
            messages
                .iter()
                .filter(|message| {
                    message.contains("$/lean/fileProgress") && message.contains(r#""kind":1"#)
                })
                .count(),
            4,
            "{label}: {messages:#?}"
        );
        assert!(messages.iter().all(|message| !message.contains("%2520")));
    }
}

#[test]
fn installed_lsp_doors_fail_rejected_version_waits_and_resume_after_full_save() {
    let session = [
        r#"{"jsonrpc":"2.0","id":"init","method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///tmp/Recovery.lean","languageId":"lean4","version":1,"text":"def answer := 42"}}}"#,
        r#"{"jsonrpc":"2.0","id":"pending","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/Recovery.lean","version":5}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///tmp/Recovery.lean","version":5},"contentChanges":[{"text":"def answer : Nat := missing"},{"text":null}]}}"#,
        r#"{"jsonrpc":"2.0","id":"rejected","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/Recovery.lean","version":5}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///tmp/Recovery.lean","version":4},"contentChanges":[{"text":"def stale := 1"}]}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":"file:///tmp/Recovery.lean"}}}"#,
        r#"{"jsonrpc":"2.0","id":"barrier","method":"textDocument/hover","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didSave","params":{"textDocument":{"uri":"file:///tmp/Recovery.lean"},"text":"def answer := 42"}}"#,
        r#"{"jsonrpc":"2.0","id":"restored","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/Recovery.lean","version":5}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///tmp/Recovery.lean","version":6},"contentChanges":[{"range":{"start":{"line":0,"character":14},"end":{"line":0,"character":16}},"rangeLength":2,"text":"43"}]}}"#,
        r#"{"jsonrpc":"2.0","id":"edited","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/Recovery.lean","version":6}}"#,
        r#"{"jsonrpc":"2.0","id":"shutdown","method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ];
    for (label, binary, arguments) in [
        ("fln", env!("CARGO_BIN_EXE_fln"), &["serve-lsp"][..]),
        ("lean", env!("CARGO_BIN_EXE_lean"), &["--server"][..]),
    ] {
        let (status, messages, stderr) = run_session(binary, arguments, &session);
        assert!(status.success(), "{label}: {stderr}");
        assert!(stderr.is_empty(), "{label}: {stderr}");
        let barrier = lsp_response_index(&messages, "barrier");
        for id in ["pending", "rejected"] {
            let index = lsp_response_index(&messages, id);
            assert!(
                index < barrier,
                "{label} postponed a rejected-version wait: {messages:#?}"
            );
            assert!(messages[index].contains(r#""error":{"code":-32803"#));
        }
        for id in ["restored", "edited"] {
            let index = lsp_response_index(&messages, id);
            assert!(index > barrier);
            assert!(
                messages[index].contains(r#""result":{}"#),
                "{label}: {messages:#?}"
            );
            assert!(messages[index - 1].contains(r#""processing":[]"#));
        }
        assert_eq!(
            messages
                .iter()
                .filter(|message| {
                    message.contains("$/lean/fileProgress") && message.contains(r#""kind":1"#)
                })
                .count(),
            3,
            "{label} checked a partial, stale, or invalidated snapshot: {messages:#?}"
        );
        assert!(
            !messages
                .iter()
                .any(|message| message.contains(r#""diagnostics":[{"#))
        );
    }
}

#[test]
fn installed_lsp_doors_publish_capability_stops_as_inconclusive_nonanswers() {
    const CAP_URI: &str = "file:///tmp/CapabilityStop.lean";
    const ERR_URI: &str = "file:///tmp/ElaborationError.lean";
    let session = [
        r#"{"jsonrpc":"2.0","id":"init","method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        // Capability stop (unknown option — FL-INV-07 nonanswer, never an error diagnostic).
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///tmp/CapabilityStop.lean","languageId":"lean4","version":1,"text":"set_option trace.Meta.synthInstance true\ndef answer : Nat := 42"}}}"#,
        r#"{"jsonrpc":"2.0","id":"cap-wait","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/CapabilityStop.lean","version":1}}"#,
        // Control: ordinary elaboration refusal still publishes an error diagnostic at its position.
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///tmp/ElaborationError.lean","languageId":"lean4","version":1,"text":"def broken : Nat := missing"}}}"#,
        r#"{"jsonrpc":"2.0","id":"err-wait","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///tmp/ElaborationError.lean","version":1}}"#,
        r#"{"jsonrpc":"2.0","id":"shutdown","method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ];

    for (label, binary, arguments) in [
        ("fln", env!("CARGO_BIN_EXE_fln"), &["serve-lsp"][..]),
        ("lean", env!("CARGO_BIN_EXE_lean"), &["--server"][..]),
    ] {
        let (status, messages, stderr) = run_session(binary, arguments, &session);
        assert!(status.success(), "{label}: {stderr}");
        assert!(stderr.is_empty(), "{label}: {stderr}");

        let cap_wait = lsp_response_index(&messages, "cap-wait");
        let cap_slice = &messages[..cap_wait];
        assert!(
            cap_slice.iter().any(|message| {
                message.contains("$/lean/diagnosticOutcome")
                    && message.contains(r#""outcome":"inconclusive""#)
                    && message.contains(r#""authority":false"#)
                    && message.contains(r#""causeClass":"capability""#)
                    && message.contains(CAP_URI)
            }),
            "{label}: capability stop must publish $/lean/diagnosticOutcome with authority:false and causeClass:capability: {cap_slice:#?}"
        );
        assert!(
            !cap_slice.iter().any(|message| {
                message.contains("textDocument/publishDiagnostics")
                    && message.contains(CAP_URI)
                    && message.contains(r#""severity":1"#)
            }),
            "{label}: capability stop must not publish a Severity::Error diagnostic: {cap_slice:#?}"
        );

        let err_wait = lsp_response_index(&messages, "err-wait");
        let err_slice = &messages[cap_wait + 1..err_wait];
        assert!(
            err_slice.iter().any(|message| {
                message.contains("textDocument/publishDiagnostics")
                    && message.contains(ERR_URI)
                    && message.contains(r#""severity":1"#)
            }),
            "{label}: elaboration refusal control must publish Severity::Error diagnostic: {err_slice:#?}"
        );
        assert!(
            !err_slice
                .iter()
                .any(|message| message.contains("$/lean/diagnosticOutcome")),
            "{label}: elaboration refusal control must not emit diagnosticOutcome: {err_slice:#?}"
        );
    }
}
