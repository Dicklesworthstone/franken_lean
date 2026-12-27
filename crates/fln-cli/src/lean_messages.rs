//! What the commands of a source file show, message by message, each at its place in the file.
//!
//! [`render_lean_source_observation`] writes the text that `lean` prints, and ends with the first
//! failure that is not a message. An editor shows every message by itself and goes on, and so does
//! `lean` for a file with such a failure. The same renderer is asked for one command at a time
//! here, so that they all say the same.
use super::*;
use std::cell::RefCell;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Information,
    Warning,
    /// With the name that the pin gives this error, if it has one.
    Error(Option<&'static str>),
    /// There is no answer for the command, of this class. It can be right or wrong.
    NoAnswer(&'static str),
    Fault,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Message {
    pub(crate) command: usize,
    /// Unknown for a failure of a command that has no output.
    pub(crate) at: Option<usize>,
    pub(crate) kind: Kind,
    pub(crate) text: String,
}

#[derive(Debug, Default)]
pub(crate) struct Messages(RefCell<Vec<Message>>);

impl Messages {
    pub(crate) fn add(&self, warning: &fln::SourceWarning) {
        self.push(
            warning.command_index,
            Some(warning.at.0),
            match warning.severity {
                fln::SourceSeverity::Warning => Kind::Warning,
                fln::SourceSeverity::Error => Kind::Error(None),
                fln::SourceSeverity::CommandError(tag) => Kind::Error(error_name(tag)),
            },
            warning.message.clone(),
        );
    }

    fn push(&self, command: usize, at: Option<usize>, kind: Kind, text: String) {
        self.0.borrow_mut().push(Message {
            command,
            at,
            kind,
            text,
        });
    }

    fn len(&self) -> usize {
        self.0.borrow().len()
    }

    /// A failure as [`source_failure`] and [`source_terminal`] word it.
    fn push_failure(&self, command: usize, at: Option<usize>, failure: &MultiplexerOutput) {
        if !failure.stdout.is_empty() {
            self.push(command, at, Kind::Information, failure.stdout.clone());
        }
        let detail = failure
            .stderr
            .strip_prefix("lean: ")
            .and_then(|text| text.split_once(": "))
            .map_or(failure.stderr.as_str(), |(_class, detail)| detail);
        let number = format!("command {command}: ");
        let detail = detail
            .strip_prefix("evaluation ")
            .unwrap_or(detail)
            .strip_prefix(&number)
            .unwrap_or(detail);
        let kind = match failure.exit_code {
            1 | 2 => Kind::Error(None),
            3 => Kind::NoAnswer("resource"),
            CAPABILITY_NOT_IMPLEMENTED_EXIT => Kind::NoAnswer("capability"),
            _ => Kind::Fault,
        };
        self.push(command, at, kind, detail.trim_end().to_owned());
    }
}

/// `error(lean.unknownIdentifier)` is how `lean` prints an error that has a name.
pub(crate) fn error_name(tag: &'static str) -> Option<&'static str> {
    tag.strip_prefix("error(")?.strip_suffix(')')
}

impl WarningSink<'_> {
    /// What `stdout` has now is one message for an editor, namely `exact`, or without that the
    /// line as it is printed.
    pub(super) fn settle(
        self,
        command: usize,
        at: fln_parse::BytePos,
        exact: Option<&str>,
        stdout: &mut String,
    ) {
        let Self::Collect(messages) = self else {
            return;
        };
        if stdout.is_empty() {
            return;
        }
        let line = std::mem::take(stdout);
        let text = exact.unwrap_or_else(|| line.strip_suffix('\n').unwrap_or(&line));
        messages.push(command, Some(at.0), Kind::Information, text.to_owned());
    }
}

/// The messages of the commands that `completed` is about, in the order of the commands.
pub(crate) fn of_commands(completed: fln::SourceCommandObservation<'_>) -> Vec<Message> {
    let messages = Messages::default();
    for index in 0..completed.command_count {
        let command = completed.of_commands(index..index + 1);
        if !command.is_silent() {
            of_command(command, index, &messages);
        }
    }
    messages.0.into_inner()
}

fn of_command(command: fln::SourceCommandObservation<'_>, index: usize, messages: &Messages) {
    let failure = |command| {
        let rendered = render_lean_source_observation(command, WarningSink::Collect(messages));
        // The errors that are messages have the exit code 1 and are collected.
        (rendered.exit_code != 0 && !(rendered.exit_code == 1 && rendered.stderr.is_empty()))
            .then_some(rendered)
    };
    let before = messages.len();
    let Some(failed) = failure(command) else {
        return;
    };
    let at = command.outputs.first().map(|output| output.at().0);
    if let Some(guard) = command.guards.first() {
        // The pin shows the messages that a guard did not expect, and that it did not.
        messages.0.borrow_mut().truncate(before);
        match failure(command.without_guards()) {
            Some(failed) => messages.push_failure(index, at, &failed),
            None => messages.push_failure(index, Some(guard.at.0), &failed),
        }
        return;
    }
    if messages.len() == before
        && let Ok(others) = goal_traces::ordered(command)
    {
        // It failed before the messages had their turn.
        let mut budget = source_evaluation::FormattedOutputBudget::new(16 * 1024 * 1024);
        for message in others {
            let _ = message.emit(
                WarningSink::Collect(messages),
                &mut guard_messages::Guards::new(),
                &mut String::new(),
                &mut budget,
            );
        }
    }
    messages.push_failure(index, at, &failed);
}

/// What `lean` prints of a file of which a command has failed: what the others show, before and
/// after it, and the failure in its place. A file with a command that has no answer has none.
pub(crate) fn printed(
    completed: fln::SourceCommandObservation<'_>,
    file: &str,
    source: &[u8],
) -> MultiplexerOutput {
    let mut printed = MultiplexerOutput::success(String::new());
    for message in of_commands(completed) {
        let Message {
            command, at, kind, ..
        } = message;
        let mut text = message.text;
        if !text.ends_with('\n') {
            text.push('\n');
        }
        let position = at.and_then(|at| source_position_at(source, at));
        let (class, exit_code) = match (kind, position) {
            (Kind::Information, _) => {
                printed.stdout.push_str(&text);
                continue;
            }
            (Kind::Warning | Kind::Error(_), Some(position)) => {
                let (tag, exit_code) = match kind {
                    Kind::Warning => ("warning".to_owned(), 0),
                    Kind::Error(Some(name)) => (format!("error({name})"), 1),
                    _ => ("error".to_owned(), 1),
                };
                printed.stdout.push_str(&format!(
                    "{file}:{}:{}: {tag}: {text}",
                    position.line, position.column
                ));
                printed.exit_code = worse(printed.exit_code, exit_code);
                continue;
            }
            (Kind::Warning | Kind::Error(_), None) => ("error", 1),
            (Kind::NoAnswer("resource"), _) => ("resource", 3),
            (Kind::NoAnswer(class), _) => (class, CAPABILITY_NOT_IMPLEMENTED_EXIT),
            (Kind::Fault, _) => ("internal-fault", 4),
        };
        printed
            .stderr
            .push_str(&format!("lean: {class}: command {command}: {text}"));
        printed.exit_code = worse(printed.exit_code, exit_code);
    }
    printed
}

/// The exit code of a run that had both. A fault says the least about the file, then a command
/// without an answer, and an error is one.
pub(crate) fn worse(a: u8, b: u8) -> u8 {
    let rank = |code| match code {
        0 => 0,
        1 => 1,
        CAPABILITY_NOT_IMPLEMENTED_EXIT => 2,
        3 => 3,
        2 => 4,
        _ => 5,
    };
    if rank(b) > rank(a) { b } else { a }
}

/// Where the first token at or after `at` ends, which is where a message about it does. A message
/// about an unexpected token begins with the space before that.
pub(crate) fn end_of_token(source: &str, at: usize) -> usize {
    let Some(rest) = source.get(at..) else {
        return at;
    };
    let start = rest.len() - rest.trim_start().len();
    let token = &rest[start..];
    let mut characters = token.chars();
    let is_part = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '.' | '✝');
    let length = match characters.next() {
        // The end of the file.
        None => return at,
        Some('"') => {
            let mut is_escaped = false;
            token[1..]
                .find(|c| {
                    let ends = c == '"' && !is_escaped;
                    is_escaped = c == '\\' && !is_escaped;
                    ends
                })
                .map_or(token.len(), |end| end + 2)
        }
        Some('«') => token
            .find('»')
            .map_or(token.len(), |end| end + '»'.len_utf8()),
        Some(first) if is_part(first) || first == '#' => {
            let word = &token[first.len_utf8()..];
            first.len_utf8() + word.find(|c| !is_part(c)).unwrap_or(word.len())
        }
        Some(first) if first.is_ascii_punctuation() && !"()[]{},;".contains(first) => token
            .find(|c: char| !c.is_ascii_punctuation() || "()[]{},;\"".contains(c))
            .unwrap_or(token.len()),
        Some(first) => first.len_utf8(),
    };
    at + start + length
}

#[cfg(test)]
mod tests {
    use super::*;

    fn messages(source: &str) -> Vec<Message> {
        let limits = fln::EngineExecutionLimits::new(fln::Budget::for_stack_bytes(2 * 1024 * 1024));
        let engine = fln::Engine::with_source_seed(limits.admission())
            .unwrap()
            .into_complete()
            .unwrap();
        let commands = engine
            .execute_source_commands_with_checks(source.as_bytes(), &fln::KVMap::new(), limits)
            .unwrap()
            .into_complete()
            .unwrap();
        of_commands(commands.observation())
    }

    fn information(command: usize, at: usize, text: &str) -> Message {
        Message {
            command,
            at: Some(at),
            kind: Kind::Information,
            text: text.to_owned(),
        }
    }

    #[test]
    fn each_output_is_a_message_at_the_command_that_has_it() {
        let source = "def two := 2\n#eval two\n#check two\nexample : True := by\n  trace \"a\"; trace \"b\"; constructor\n  \n#eval 3\n";
        let at = |text| source.find(text).unwrap();
        assert_eq!(
            messages(source),
            [
                information(1, at("#eval two"), "2"),
                information(2, at("#check"), "two : Nat"),
                information(3, at("trace \"a\""), "a"),
                information(3, at("trace \"b\""), "b"),
                information(4, at("#eval 3"), "3"),
            ]
        );
    }

    /// As at the pin: what the guard did not expect is shown again, and then the error, which
    /// stands at `#guard_msgs`. What it expected is not shown, and the next command has its turn.
    #[test]
    fn a_guard_that_fails_shows_what_it_collected() {
        let source = "/-- info: 2 -/\n#guard_msgs in\n#eval 2\n/-- info: 3 -/\n#guard_msgs in\n#eval 4\n#eval 5";
        let shown = messages(source);
        let second = source.rfind("#guard_msgs").unwrap();
        assert_eq!(shown.len(), 3, "{shown:#?}");
        assert_eq!(
            shown[0],
            information(1, source.find("#eval 4").unwrap(), "4")
        );
        assert_eq!((shown[1].command, shown[1].at), (1, Some(second)));
        assert_eq!(shown[1].kind, Kind::Error(None));
        assert_eq!(
            shown[1].text,
            "❌️ Docstring on `#guard_msgs` does not match generated message:\n\n- info: 3\n+ info: 4"
        );
        assert_eq!(
            shown[2],
            information(2, source.find("#eval 5").unwrap(), "5")
        );
    }

    /// A goal is printed by a printer that can differ from the pin's. A guard on one that does
    /// not match has no answer.
    #[test]
    fn a_guard_that_cannot_be_judged_is_no_error() {
        let shown = messages(
            "/-- trace: other -/\n#guard_msgs in\nexample : True := by trace_state; constructor\n#eval 1",
        );
        assert_eq!(
            shown.iter().map(|message| message.kind).collect::<Vec<_>>(),
            [
                Kind::Information,
                Kind::NoAnswer("capability"),
                Kind::Information
            ],
            "{shown:#?}"
        );
    }

    #[test]
    fn a_failure_is_worded_without_its_frame() {
        let messages = Messages::default();
        for (class, exit) in [("execution", 1), ("resource", 3), ("internal-fault", 4)] {
            let detail = "evaluation command 7: #guard: the expression: it: failed";
            let failed = source_failure(class, detail, true, SourcePresentation::Lean, exit);
            messages.push_failure(7, None, &failed);
        }
        let messages = messages.0.into_inner();
        assert!(
            messages
                .iter()
                .all(|message| message.text == "#guard: the expression: it: failed"),
            "{messages:#?}"
        );
        assert_eq!(
            messages.iter().map(|m| m.kind).collect::<Vec<_>>(),
            [Kind::Error(None), Kind::NoAnswer("resource"), Kind::Fault]
        );
    }

    #[test]
    fn an_error_can_have_a_name() {
        assert_eq!(
            error_name("error(lean.unknownIdentifier)"),
            Some("lean.unknownIdentifier")
        );
        assert_eq!(error_name("error"), None);
    }

    #[test]
    fn a_message_ends_with_the_token_it_begins_at() {
        for (source, at, token) in [
            ("#eval 1", 0, "#eval"),
            ("  foo.bar! x", 2, "foo.bar!"),
            ("x' + y", 0, "x'"),
            ("a := b", 2, ":="),
            ("(1   ]", 2, "   ]"),
            ("f)]", 1, ")"),
            ("«a b» c", 0, "«a b»"),
            ("\"a\\\"b\" c", 0, "\"a\\\"b\""),
            ("∀ x", 0, "∀"),
            ("x ", 1, ""),
            ("x", 1, ""),
        ] {
            assert_eq!(&source[at..end_of_token(source, at)], token, "{source:?}");
        }
    }
}
