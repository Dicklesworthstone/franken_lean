//! What a declaration that breaks off declares all the same.
//!
//! The pin elaborates as much of a command as it could read, with a `sorry` for each missing
//! term, and of what is wrong there it says only that the command did not parse
//! (`elabCommandTopLevel`, `Lean/Elab/Command.lean`). So the commands after a half-written
//! declaration know its name. The elaborator here takes whole commands only. It is given one
//! whose text goes on where that of the file breaks off.

use crate::CommandReader;
use crate::builtin_interpreter::NextCommand;
use crate::extensions::FileGrammar;
use fln_core::name::Name;
use fln_syntax::source::{BytePos, SourceInfo};
use fln_syntax::tree::Syntax;

/// How often a text is made longer before it is given up.
const FILLINGS: usize = 16;

/// Stands after the text, as at the end of a file the parser does not say that it expected a
/// term. No term goes on with it. It ends a `mutual`; as the name of a constructor it is wrong.
const END: &str = "\nend";

fn is(kind: &Name, name: &[&str]) -> bool {
    *kind == Name::from_components(name.iter().copied())
}

fn is_command(kind: &Name, name: &str) -> bool {
    is(kind, &["Lean", "Parser", "Command", name])
}

/// Where the first token of `syntax`, or its last one, begins and ends. A chain of operators is
/// nested as deep as it is long, so this does not recurse.
fn token(syntax: &Syntax, last: bool) -> Option<(BytePos, BytePos)> {
    let mut left = vec![syntax];
    while let Some(syntax) = left.pop() {
        match syntax {
            Syntax::Missing => {}
            Syntax::Atom { info, .. } | Syntax::Ident { info, .. } => {
                if let SourceInfo::Original { pos, end_pos, .. } = info {
                    return Some((*pos, *end_pos));
                }
            }
            Syntax::Node { args, .. } if last => left.extend(args),
            Syntax::Node { args, .. } => left.extend(args.iter().rev()),
        }
    }
    None
}

fn is_whole(syntax: &Syntax) -> bool {
    let mut left = vec![syntax];
    while let Some(syntax) = left.pop() {
        match syntax {
            Syntax::Missing => return false,
            Syntax::Node { args, .. } => left.extend(args),
            _ => {}
        }
    }
    true
}

/// The end of the header of a declaration that has said its whole type.
fn end_of_header(declaration: &Syntax) -> Option<BytePos> {
    let Syntax::Node { args, .. } = declaration else {
        return None;
    };
    let at = args.iter().position(|part| {
        matches!(part, Syntax::Node { kind, .. }
            if is_command(kind, "declSig") || is_command(kind, "optDeclSig"))
    })?;
    let signature = &args[at];
    let Syntax::Node { args: parts, .. } = signature else {
        return None;
    };
    // Something follows it, so the parser was through with it.
    let says_type = parts.len() == 2
        && token(&parts[1], true).is_some()
        && args.len() > at + 1
        && is_whole(signature);
    says_type
        .then(|| token(signature, true))?
        .map(|(_, end)| end)
}

/// Where a declaration ends whose `deriving` clause breaks off: after the last class named there,
/// or before the clause.
fn end_of_deriving(declaration: &Syntax) -> Option<BytePos> {
    let Syntax::Node { args, .. } = declaration else {
        return None;
    };
    let (clause, before) = args.split_last()?;
    // That of a definition has no kind.
    let clause = match clause {
        Syntax::Node { kind, args, .. } if is_command(kind, "optDeriving") => args.first()?,
        clause => clause,
    };
    let Syntax::Node { args, .. } = clause else {
        return None;
    };
    if !matches!(args.first()?, Syntax::Atom { val, .. } if val.trim() == "deriving") {
        return None;
    }
    let mut left = vec![clause];
    while let Some(syntax) = left.pop() {
        if let Syntax::Node { kind, args, .. } = syntax {
            if is_command(kind, "derivingClass") && is_whole(syntax) {
                return token(syntax, true).map(|(_, end)| end);
            }
            // The last class is on top.
            left.extend(args);
        }
    }
    let last = before.iter().rev().find_map(|part| token(part, true));
    last.map(|(_, end)| end)
}

/// How much of an `open` that breaks off still opens something, and whether its list of names has
/// yet to be closed.
fn end_of_open(body: &Syntax) -> Option<(BytePos, bool)> {
    let Syntax::Node { kind, args, .. } = body else {
        return None;
    };
    let (_, namespace) = args.first().and_then(|name| token(name, true))?;
    if is_command(kind, "openHiding") {
        // Nothing is hidden.
        Some((namespace, false))
    } else if is_command(kind, "openOnly") {
        // Without a name the pin opens all of it.
        let names = args.get(2).and_then(|names| token(names, true));
        Some(names.map_or((namespace, false), |(_, end)| (end, true)))
    } else if is_command(kind, "openRenaming") {
        let Some(Syntax::Node { args: items, .. }) = args.last() else {
            return None;
        };
        let whole = items.iter().rev().find(|item| {
            matches!(item, Syntax::Node { kind, .. } if is_command(kind, "openRenamingItem"))
                && is_whole(item)
        })?;
        token(whole, true).map(|(_, end)| (end, false))
    } else {
        None
    }
}

/// What to write where a parser expected one of the things that `message` names.
fn missing(message: &str) -> Option<&'static str> {
    let expected = message
        .rsplit_once("; expected ")
        .map(|(_, expected)| expected)
        .or_else(|| message.strip_prefix("expected "))?
        .replace(" or ", ", ");
    let expects = |what: &str| expected.split(", ").any(|one| one == what);
    [
        ("term", " sorry"),
        ("')'", ")"),
        ("']'", "]"),
        ("'}'", "}"),
        ("'⟩'", "⟩"),
        ("':='", " :="),
        ("'=>'", " =>"),
        ("'then'", " then"),
        ("'else'", " else"),
        ("'|'", " |"),
    ]
    .into_iter()
    .find_map(|(what, text)| expects(what).then_some(text))
}

/// `text` with what the parser expects at its end, until that is a command.
fn filled(mut text: String, is_group: bool, file: Option<&FileGrammar>) -> Option<String> {
    for _ in 0..FILLINGS {
        let ended = format!("{text}{END}");
        let reader = CommandReader::of(ended.as_bytes()).ok()?;
        match reader.next(BytePos(0), file).ok()? {
            NextCommand::Command { end, .. } if end.0 == ended.len() => {
                return is_group.then_some(ended);
            }
            NextCommand::Command { end, .. } => return (end.0 >= text.len()).then_some(text),
            NextCommand::Refused { errors, .. } => {
                let error = errors.first()?;
                if error.at.0 < text.trim_end().len() {
                    return None;
                }
                text.push_str(missing(&error.message)?);
            }
        }
    }
    None
}

impl CommandReader {
    /// Commands that declare what the one at `from` would, of which the parser had read `partial`
    /// when it was refused. The first of them that elaborates is the one to take. None for a
    /// command that declares nothing.
    pub fn completions(
        &self,
        from: BytePos,
        partial: &Syntax,
        file: Option<&FileGrammar>,
    ) -> Vec<String> {
        self.completed(from, partial, file).unwrap_or_default()
    }

    fn completed(
        &self,
        from: BytePos,
        partial: &Syntax,
        file: Option<&FileGrammar>,
    ) -> Option<Vec<String>> {
        let mut start = self
            .view
            .from_original(from)
            .or_else(|| self.view.from_original(BytePos(from.0 + 1)))?;
        let mut command = partial;
        let (kind, args) = loop {
            let Syntax::Node { kind, args, .. } = command else {
                return None;
            };
            command = if is_command(kind, "in") && args.len() == 3 {
                &args[2]
            } else if is(kind, &["Lean", "guardMsgsCmd"]) && args.len() == 5 {
                // The messages that a guard would judge are not made.
                start = token(&args[4], false)?.0;
                &args[4]
            } else {
                break (kind, args);
            };
        };
        let is_group = is_command(kind, "mutual");
        let (declaration, end) = if is_group {
            let Some(Syntax::Node { args, .. }) = args.get(1) else {
                return None;
            };
            let Some(Syntax::Node { kind, args, .. }) = args.last() else {
                return None;
            };
            let last = is_command(kind, "declaration").then(|| args.get(1))?;
            (last, END)
        } else if is_command(kind, "declaration") {
            (args.get(1), "")
        } else if is_command(kind, "variable") || is_command(kind, "open") {
            (None, "")
        } else {
            return None;
        };
        let is_a = |name: &str| matches!(declaration, Some(Syntax::Node { kind, .. }) if is_command(kind, name));
        if is_a("example") && !is_group {
            return None;
        }
        let text = |end: BytePos| self.view.normalized().as_str().get(start.0..end.0);
        if is_command(kind, "open") {
            let (end, is_list) = args.get(1).and_then(end_of_open)?;
            let close = if is_list { ")" } else { "" };
            return Some(vec![format!("{}{close}", text(end)?)]);
        }
        let cut = declaration
            .and_then(end_of_header)
            .and_then(text)
            .map(|header| format!("{header} := sorry{end}"));
        // Nobody reads the proof of a theorem.
        let whole = if is_a("theorem") && cut.is_some() {
            None
        } else if let Some(at) = declaration.and_then(end_of_deriving) {
            Some(format!("{}{end}", text(at)?))
        } else {
            filled(text(token(partial, true)?.1)?.to_owned(), is_group, file)
        };
        // An `opaque` asks for a value of its type, and one that is not whole has none.
        let assumed = || {
            let (at, after) = token(declaration.filter(|_| is_a("opaque") && !is_group)?, false)?;
            let rest = whole.as_ref()?.get(after.0 - start.0..)?;
            Some(format!("{}axiom{rest}", text(at)?))
        };
        let assumed = assumed();
        Some(whole.into_iter().chain(cut).chain(assumed).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The completions of the first command of `text`, which is refused.
    fn completions(text: &str) -> Vec<String> {
        let reader = CommandReader::of(text.as_bytes()).unwrap();
        let NextCommand::Refused { partial, .. } = reader.next(BytePos(0), None).unwrap() else {
            panic!("{text} is a command");
        };
        partial.map_or(Vec::new(), |partial| {
            reader.completions(BytePos(0), &partial, None)
        })
    }

    #[test]
    fn a_missing_term_is_a_sorry() {
        let cut = "def two : Nat := sorry";
        for (text, whole) in [
            ("def two : Nat := 1 +", "def two : Nat := 1 + sorry"),
            ("def two : Nat := (1", "def two : Nat := (1)"),
            (
                "def two : Nat := (1 + (2 *",
                "def two : Nat := (1 + (2 * sorry))",
            ),
            ("def two : Nat := [1, 2", "def two : Nat := [1, 2]"),
            ("def two : Nat :=", "def two : Nat := sorry"),
            ("def two : Nat", "def two : Nat := sorry"),
            (
                "def two : Nat := if 1 = 2 then 3",
                "def two : Nat := if 1 = 2 then 3 else sorry",
            ),
        ] {
            for after in ["\n#check two\n", "\n\n-- more\ndef three := 3\n"] {
                assert_eq!(
                    completions(&format!("{text}{after}")),
                    [whole, cut],
                    "{text}"
                );
            }
        }
        assert_eq!(
            completions("def two : Nat := one\nwhere\n  one : Nat := 1 +\n#check two"),
            ["def two : Nat := one\nwhere\n  one : Nat := 1 + sorry", cut]
        );
        // Without a type there is nothing to cut it down to.
        assert_eq!(
            completions("def two := 1 +\n#check two"),
            ["def two := 1 + sorry"]
        );
        assert_eq!(
            completions("def two (n : Nat\n#check two"),
            ["def two (n : Nat) := sorry"]
        );
    }

    #[test]
    fn a_proof_is_left_out() {
        for text in [
            "theorem two : 1 = 1 :=",
            "theorem two : 1 = 1 := (",
            "theorem two : 1 = 1 := by\n  simp [",
            "theorem two : 1 = 1 := by\n  constructor\n  · exact (h.2",
        ] {
            assert_eq!(
                completions(&format!("{text}\n#check two")),
                ["theorem two : 1 = 1 := sorry"],
                "{text}"
            );
        }
        // The statement is what is missing.
        assert_eq!(
            completions("theorem two : 1 =\n#check two"),
            ["theorem two : 1 = sorry := sorry"]
        );
        assert_eq!(
            completions("axiom two : 1 =\n#check two"),
            ["axiom two : 1 = sorry"]
        );
    }

    #[test]
    fn other_declarations_are_filled() {
        for (text, whole) in [
            (
                "structure Two where\n  x : Nat\n  y :",
                "structure Two where\n  x : Nat\n  y : sorry",
            ),
            (
                "inductive Two where\n  | a\n  | b (n :",
                "inductive Two where\n  | a\n  | b (n : sorry)",
            ),
            ("variable (n : Nat) (m :", "variable (n : Nat) (m : sorry)"),
            (
                "mutual\ndef two : Nat := 1\ndef three := 1 +",
                "mutual\ndef two : Nat := 1\ndef three := 1 + sorry\nend",
            ),
        ] {
            assert_eq!(
                completions(&format!("{text}\n#check two")),
                [whole],
                "{text}"
            );
        }
        assert_eq!(
            completions("@[irreducible] opaque two : Nat →\n#check two"),
            [
                "@[irreducible] opaque two : Nat → sorry",
                "@[irreducible] axiom two : Nat → sorry"
            ]
        );
        for (text, whole) in [
            ("open Nat (", "open Nat"),
            ("open Nat (succ pred", "open Nat (succ pred)"),
            ("open Nat hiding", "open Nat"),
            (
                "open Nat renaming succ → foo,",
                "open Nat renaming succ → foo",
            ),
        ] {
            assert_eq!(
                completions(&format!("{text}\n#check two")),
                [whole],
                "{text}"
            );
        }
        for text in ["open", "open scoped", "open Nat renaming succ →"] {
            assert!(completions(&format!("{text}\n#check two")).is_empty());
        }
        // A clause that breaks off derives the classes before that place.
        for (text, whole) in [
            (
                "structure Two where\n  x : Nat\nderiving",
                "structure Two where\n  x : Nat",
            ),
            (
                "structure Two where\n  x : Nat\nderiving Repr,",
                "structure Two where\n  x : Nat\nderiving Repr",
            ),
            (
                "inductive Two where\n  | a | b\nderiving Repr, BEq,",
                "inductive Two where\n  | a | b\nderiving Repr, BEq",
            ),
            ("def Two := Nat\nderiving", "def Two := Nat"),
            (
                "mutual\ninductive Two where\n  | a\nderiving Repr,",
                "mutual\ninductive Two where\n  | a\nderiving Repr\nend",
            ),
        ] {
            assert_eq!(
                completions(&format!("{text}\n#check two")),
                [whole],
                "{text}"
            );
        }
        assert_eq!(
            completions("mutual\ntheorem two : 1 = 1 := (\nend"),
            ["mutual\ntheorem two : 1 = 1 := sorry\nend"]
        );
    }

    #[test]
    fn what_stands_before_a_declaration_stays_and_a_guard_does_not() {
        assert_eq!(
            completions(
                "set_option autoImplicit false in\n/-- text -/\ntheorem two : 1 = 1 := (\n#check two"
            ),
            ["set_option autoImplicit false in\n/-- text -/\ntheorem two : 1 = 1 := sorry"]
        );
        assert_eq!(
            completions(
                "/-- info: 1 -/\n#guard_msgs in\n@[simp] theorem two : 1 = 1 := (\n#check two"
            ),
            ["@[simp] theorem two : 1 = 1 := sorry"]
        );
    }

    #[test]
    fn a_command_that_declares_nothing_has_none() {
        for text in [
            "#eval 1 +\n#eval 2",
            "example : 1 = 1 := (\n#eval 2",
            "namespace\n#eval 2",
            "set_option pp.all\n#eval 2",
            ") def two := 1\n#eval 2",
            "inductive Two where\n  | a\n  |\n#eval 2",
            "def\n#eval 2",
        ] {
            assert_eq!(completions(text), Vec::<String>::new(), "{text}");
        }
    }

    #[test]
    fn a_text_is_not_filled_for_ever() {
        let open = "(".repeat(FILLINGS);
        assert_eq!(
            completions(&format!("def two := {open}\n#check two")),
            Vec::<String>::new()
        );
        assert_eq!(
            completions(&format!("def two : Nat := {open}\n#check two")),
            ["def two : Nat := sorry"]
        );
        // The length of a term is no matter of the stack.
        let long = "1 + ".repeat(3_000);
        assert_eq!(
            completions(&format!("theorem two : 1 = 1 := {long}\n#check two")),
            ["theorem two : 1 = 1 := sorry"]
        );
    }

    #[test]
    fn line_ends_are_the_pins() {
        assert_eq!(
            completions("def two :\r\n  Nat := 1 +\r\n#check two"),
            ["def two :\n  Nat := 1 + sorry", "def two :\n  Nat := sorry"]
        );
    }
}
