#![forbid(unsafe_code)]

use std::io::BufReader;

use fln_server::dispatch::{ServerOutcome, serve};
use fln_server::transport::{read_message, write_message};

fn frame(output: &mut Vec<u8>, body: &str) {
    write_message(output, body.as_bytes()).expect("frame protocol message");
}

fn session() -> Vec<u8> {
    let mut input = Vec::new();
    for body in [
        r#"{"jsonrpc":"2.0","id":"init","method":"initialize","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///Accounting.lean","languageId":"lean4","version":1,"text":"source"}}}"#,
        r#"{"jsonrpc":"2.0","id":"wait","method":"textDocument/waitForDiagnostics","params":{"uri":"file:///Accounting.lean","version":1}}"#,
        r#"{"jsonrpc":"2.0","id":"shutdown","method":"shutdown","params":null}"#,
        r#"{"jsonrpc":"2.0","method":"exit","params":null}"#,
    ] {
        frame(&mut input, body);
    }
    input
}

fn run(outcome: &str) -> (ServerOutcome, Vec<String>) {
    run_batch(&[outcome])
}

fn run_batch(messages: &[&str]) -> (ServerOutcome, Vec<String>) {
    let input = session();
    let mut reader = BufReader::new(input.as_slice());
    let mut output = Vec::new();
    let result = serve(&mut reader, &mut output, &mut |_, _| {
        messages
            .iter()
            .map(|message| (*message).to_owned())
            .collect()
    })
    .expect("serve framed protocol session");

    let mut frames = Vec::new();
    let mut reader = BufReader::new(output.as_slice());
    while let Some(body) = read_message(&mut reader).expect("decode server output") {
        frames.push(String::from_utf8(body).expect("server emits UTF-8 JSON"));
    }
    (result, frames)
}

fn canonical_complete(count: &str) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"$/lean/diagnosticOutcome\",\"params\":{{\"schema\":\"fln.diagnostic-projection/1\",\"outcome\":\"complete\",\"authority\":true,\"diagnosticCount\":{count}}}}}"
    )
}

fn assert_failed_accounting(message: &str) {
    assert_failed_batch(&[message]);
}

fn assert_failed_batch(messages: &[&str]) {
    let (outcome, frames) = run_batch(messages);
    assert!(outcome.clean);
    assert!(
        frames.iter().any(|frame| {
            frame.contains("\"id\":\"wait\"") && frame.contains("\"code\":-32803")
        })
    );
    assert!(frames.iter().any(|frame| {
        frame.contains("diagnostic-callback-terminal-message")
            && frame.contains("\"authority\":false")
    }));
    assert!(frames.iter().any(|frame| {
        frame.contains("textDocument/publishDiagnostics")
            && frame.contains("\"uri\":\"file:///Accounting.lean\"")
            && frame.contains("\"diagnostics\":[]")
    }));
    assert!(
        !frames
            .iter()
            .any(|frame| messages.contains(&frame.as_str())),
        "invalid callback outcome must not be forwarded"
    );
}

fn publish(fields: &str) -> String {
    format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{{"uri":"file:///Accounting.lean",{fields}}}}}"#
    )
}

#[test]
fn stale_future_or_ambiguous_publications_cannot_release_a_wait() {
    for fields in [
        r#""version":0,"diagnostics":[]"#,
        r#""version":2,"diagnostics":[]"#,
        r#""version":"1","diagnostics":[]"#,
        r#""version":null,"versi\u006fn":1,"diagnostics":[]"#,
    ] {
        assert_failed_accounting(&publish(fields));
    }
}

#[test]
fn publication_requires_one_diagnostics_array() {
    for fields in [
        r#""version":1"#,
        r#""diagnostics":{}"#,
        r#""diagnostics":null"#,
        r#""diagnostics":[],"diagn\u006fstics":[]"#,
    ] {
        assert_failed_accounting(&publish(fields));
    }
}

#[test]
fn diagnostic_outcome_cannot_override_the_checked_document_or_version() {
    for fields in [
        r#""uri":"file:///Other.lean""#,
        r#""uri":"file:///Accounting.lean","version":0"#,
        r#""version":1,"v\u0065rsion":1"#,
    ] {
        let message = canonical_complete(&format!("0,{fields}"));
        assert_failed_accounting(&message);
    }
}

#[test]
fn malformed_late_diagnostic_withholds_the_entire_publication() {
    for bad in [
        "null",
        r#"{"message":false}"#,
        r#"{"message":"one","mess\u0061ge":"two"}"#,
        r#"{"message":"invalid position","range":{}}"#,
        r#"{"message":"invalid severity","severity":8}"#,
    ] {
        let fields = format!(r#""diagnostics":[{{"message":"first"}},{bad}]"#);
        assert_failed_accounting(&publish(&fields));
    }
}

#[test]
fn zero_count_and_nonempty_diagnostics_conflict_in_either_order() {
    let complete = canonical_complete("0");
    let message = publish(
        r#""version":1,"diagnostics":[{"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":1}},"message":"broken"}]"#,
    );
    assert_failed_batch(&[&message, &complete]);
    assert_failed_batch(&[&complete, &message]);
    let (_, frames) = run(&message);
    assert!(frames.contains(&message));
    assert!(
        frames
            .iter()
            .any(|frame| frame.contains(r#""id":"wait","result":{}"#))
    );
}

#[test]
fn current_and_unversioned_empty_publications_still_complete() {
    for fields in [
        r#""version":1,"diagnostics":[]"#,
        r#""version":null,"diagnostics":[ ]"#,
        r#""diagnostics":[]"#,
    ] {
        let message = publish(fields);
        let (outcome, frames) = run_batch(&[&message, &canonical_complete("0")]);
        assert!(outcome.clean);
        assert!(frames.contains(&message));
        assert!(
            frames
                .iter()
                .any(|frame| frame.contains(r#""id":"wait","result":{}"#))
        );
    }
}

#[test]
fn zero_count_complete_outcome_releases_wait() {
    let message = canonical_complete("0");
    let (outcome, frames) = run(&message);
    assert!(outcome.clean);
    assert!(frames.iter().any(|frame| frame == &message));
    assert!(
        frames
            .iter()
            .any(|frame| { frame.contains("\"id\":\"wait\"") && frame.contains("\"result\":{}") })
    );
    assert!(
        !frames
            .iter()
            .any(|frame| frame.contains("diagnostic-callback-terminal-message"))
    );
}

#[test]
fn complete_outcome_requires_exact_zero_accounting() {
    for message in [
        r#"{"jsonrpc":"2.0","method":"$/lean/diagnosticOutcome","params":{"schema":"fln.diagnostic-projection/1","outcome":"complete","authority":true}}"#.to_string(),
        canonical_complete("1"),
        canonical_complete("-0"),
        canonical_complete("0.0"),
        canonical_complete("\"0\""),
        canonical_complete("18446744073709551616"),
        r#"{"jsonrpc":"2.0","method":"$/lean/diagnosticOutcome","params":{"schema":"fln.diagnostic-projection/1","outcome":"complete","authority":true,"diagnosticCount":0,"\u0064iagnosticCount":0}}"#.to_string(),
    ] {
        assert_failed_accounting(&message);
    }
}

#[test]
fn non_authoritative_outcomes_cannot_claim_complete_accounting() {
    for outcome_name in ["inconclusive", "internal_fault"] {
        let message = format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"$/lean/diagnosticOutcome\",\"params\":{{\"schema\":\"fln.diagnostic-projection/1\",\"outcome\":\"{outcome_name}\",\"authority\":false,\"diagnosticCount\":0}}}}"
        );
        assert_failed_accounting(&message);
    }
}
