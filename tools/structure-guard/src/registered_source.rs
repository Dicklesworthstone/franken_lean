//! Regression checks for the first migrated source suites (fln-freeze-gate-blind-spot-bi3q).
//! This is a syntactic check of direct calls. It cannot trace a local binding or
//! a user-defined wrapper back to the string that produced it.
#![forbid(unsafe_code)]

use super::{Lexeme, generic_type_params, is_double_colon, rust_lexemes, string_literals};
use crate::checks::collect_rs_files;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

fn rust_files(dir: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    collect_rs_files(dir, &mut files).unwrap();
    files
}

// Keep byte ranges, including literals (which the Rust lexer deliberately
// skips). Only separators at this call's depth end an argument.
fn arguments<'a>(text: &'a str, tokens: &[Lexeme], name: usize) -> Vec<&'a str> {
    let mut index = name + 1;
    if is_double_colon(tokens, index) {
        index += 2;
    }
    if let Some((_, next)) = generic_type_params(tokens, index) {
        index = next;
    }
    let Some(open) = tokens.get(index).filter(|t| t.text == "(") else {
        return Vec::new();
    };
    let mut args = Vec::new();
    let mut start = open.offset + 1;
    for token in &tokens[index + 1..] {
        if token.delimiter_depth == open.delimiter_depth + 1
            && matches!(token.text.as_str(), "," | ")")
        {
            args.push(&text[start..token.offset]);
            if token.text == ")" {
                break;
            }
            start = token.offset + 1;
        }
    }
    args
}

// Derive the source argument position from fln's public signatures, including
// session APIs that take a slice of SourceModuleInput instead of raw bytes.
#[derive(Default)]
struct EntryPoints(BTreeMap<String, (usize, bool)>);

fn inline_source(argument: &str) -> bool {
    let tokens = rust_lexemes(argument);
    // A module's name may itself be a literal. Only the source field
    // carries Lean text, and there can be multiple modules in a batch.
    if tokens.iter().any(|t| t.text == "SourceModuleInput") {
        for (i, field) in tokens.windows(2).enumerate() {
            if field[0].text == "source" && field[1].text == ":" {
                let end = tokens[i + 2..]
                    .iter()
                    .find(|t| {
                        t.delimiter_depth == field[0].delimiter_depth
                            && matches!(t.text.as_str(), "," | "}")
                    })
                    .map_or(argument.len(), |t| t.offset);
                if inline_source(&argument[field[1].offset + 1..end]) {
                    return true;
                }
            }
        }
        return false;
    }
    !string_literals(argument).is_empty()
        || tokens
            .windows(2)
            .any(|t| t[0].text == "format" && t[1].text == "!")
}

impl EntryPoints {
    fn collect(&mut self, text: &str) {
        let tokens = rust_lexemes(text);
        for (i, head) in tokens.windows(3).enumerate() {
            if head[0].text != "pub" || head[1].text != "fn" {
                continue;
            }
            let mut method = false;
            for (position, arg) in arguments(text, &tokens, i + 2).into_iter().enumerate() {
                let param = rust_lexemes(arg);
                if position == 0 && param.last().is_some_and(|t| t.text == "self") {
                    method = true;
                    continue;
                }
                let raw = param
                    .first()
                    .is_some_and(|t| matches!(t.text.as_str(), "source" | "sources"))
                    && param
                        .iter()
                        .any(|t| matches!(t.text.as_str(), "u8" | "str" | "SourceText"));
                if raw || param.iter().any(|t| t.text == "SourceModuleInput") {
                    let slot = (position, method);
                    if let Some(previous) = self.0.insert(head[2].text.clone(), slot) {
                        assert_eq!(
                            previous, slot,
                            "ambiguous source argument for {}",
                            head[2].text
                        );
                    }
                }
            }
        }
    }

    fn inspect(&self, path: &Path, text: &str, registered: &mut BTreeSet<String>) -> Vec<String> {
        let tokens = rust_lexemes(text);
        let mut problems = Vec::new();
        for (i, token) in tokens.iter().enumerate() {
            if token.text == "registered_do"
                && tokens.get(i + 1).is_some_and(|t| t.text == "!")
                && tokens.get(i + 2).is_some_and(|t| t.text == "(")
            {
                let case = &tokens.get(i + 3).expect("missing fixture name").text;
                assert!(
                    registered.insert(case.clone()),
                    "duplicate registration: {case}"
                );
            }
            let Some(&(position, method)) = self.0.get(&token.text) else {
                continue;
            };
            let previous = i.checked_sub(1).map(|p| tokens[p].text.as_str());
            if previous == Some("fn") {
                continue;
            }
            let receiver = method && previous == Some(".");
            let args = arguments(text, &tokens, i);
            let Some(source) = args.get(position - usize::from(receiver)) else {
                continue;
            };
            if inline_source(source) {
                problems.push(format!(
                    "{}:{}: inline source passed to {}",
                    path.display(),
                    token.line,
                    token.text
                ));
            }
        }
        problems
    }
}

#[test]
fn do_suites_bind_each_fixture_once_and_refuse_inline_source_arguments() {
    let root = fln_conformance::checked_workspace_root!();
    let mut api = EntryPoints::default();
    for path in rust_files(&root.join("crates/fln/src")) {
        api.collect(&fs::read_to_string(path).unwrap());
    }
    assert!(api.0.len() >= 40, "incomplete source API scan: {:?}", api.0);
    let plant = r#"engine.check_source_files(&[b"def p := 1"], opts, limits);
engine.execute_source_definitions(&[format!("def q := {q}").as_bytes()], opts, limits);
session.compile(&[SourceModuleInput { name, source: b"def r := 2" }], entry, budget);"#;
    assert_eq!(
        api.inspect(Path::new("plant.rs"), plant, &mut BTreeSet::new()),
        [
            "plant.rs:1: inline source passed to check_source_files",
            "plant.rs:2: inline source passed to execute_source_definitions",
            "plant.rs:3: inline source passed to compile",
        ]
    );

    let mut registered = BTreeSet::new();
    let mut problems = Vec::new();
    let tests = root.join("crates/fln/tests");
    let mut inspected = 0;
    for path in rust_files(&tests) {
        let relative = path.strip_prefix(&tests).unwrap();
        let suite = relative.iter().next().unwrap().to_str().unwrap();
        if matches!(suite, "source_do.rs" | "source_do") || suite.starts_with("source_do_") {
            let text = fs::read_to_string(&path).unwrap();
            problems.extend(api.inspect(relative, &text, &mut registered));
            inspected += 1;
        }
    }
    assert!(inspected >= 16, "only {inspected} do suite files scanned");
    eprintln!(
        "{} source APIs, {inspected} do suite files scanned",
        api.0.len()
    );
    assert!(problems.is_empty(), "{}", problems.join("\n"));
    let fixtures: BTreeSet<_> = fs::read_dir(root.join("crates/fln/tests/fixtures/reference_do"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "lean"))
        .map(|path| path.file_stem().unwrap().to_str().unwrap().to_owned())
        .collect();
    assert!(fixtures.len() >= 6);
    assert_eq!(registered, fixtures);
}

#[test]
fn inline_source_plants_are_named_and_other_arguments_are_ignored() {
    let mut api = EntryPoints::default();
    api.collect("pub fn future(&self, source: &[u8], option: &str) {}");
    api.collect("pub fn build<T>(&mut self, modules: &[SourceModuleInput<'_>]) {}");
    let plants = r##"engine.future(br#"def hidden := 1"#, option);
Engine::future(&engine, format!("def x := {x}").as_bytes(), option);
session.build::<T>(&[SourceModuleInput { name, source: b"def x := 1" }]);
engine.future(registered, "not a source argument");
session.build(&[SourceModuleInput { name: &Name::from("X"), source: registered }]);
// engine.future(b"not a call", option);
let example = "engine.future(b\"not a call\", option)";"##;
    let problems = api.inspect(Path::new("plant.rs"), plants, &mut BTreeSet::new());
    assert_eq!(
        problems,
        [
            "plant.rs:1: inline source passed to future",
            "plant.rs:2: inline source passed to future",
            "plant.rs:3: inline source passed to build",
        ]
    );
}
