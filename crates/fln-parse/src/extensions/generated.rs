//! Production bridge for registered builtin parser aliases that the bounded
//! token parser cannot interpret. Whole descriptors and competing declarations
//! run together, so ordinary backtracking follows Lean's combinators. Resource
//! stops and recovered errors cannot be hidden by a successful alternative.
use super::*;
use crate::DefinitionParseError;
use crate::builtin_interpreter::{
    DEFAULT_STEP_BUDGET, ParserFailure, ParserInput, ParserResourceLimit,
    reference_builtin_interpreter,
};

const MAX_ALIAS_STEPS: usize = DEFAULT_STEP_BUDGET;

struct Work {
    nesting: usize,
    remaining: usize,
    error: Option<DefinitionParseError>,
    mismatch: Option<DefinitionParseError>,
    positions: Vec<Option<usize>>,
}

impl Default for Work {
    fn default() -> Self {
        Self {
            nesting: 0,
            remaining: MAX_ALIAS_STEPS,
            error: None,
            mismatch: None,
            positions: Vec::new(),
        }
    }
}

thread_local! {
    static WORK: RefCell<Work> = RefCell::new(Work::default());
}

struct Entered;
impl Drop for Entered {
    fn drop(&mut self) {
        WORK.with(|work| work.borrow_mut().nesting -= 1);
    }
}

/// Keep exhaustion and recovered diagnostics sticky through the hand parser's
/// alternatives. A successful cheap candidate cannot hide an incomplete run.
pub(crate) fn with_parse_errors<T>(
    parse: impl FnOnce() -> Result<T, DefinitionParseError>,
) -> Result<T, DefinitionParseError> {
    WORK.with(|work| {
        let mut work = work.borrow_mut();
        if work.nesting == 0 {
            *work = Work::default();
        }
        work.nesting += 1;
    });
    let _entered = Entered;
    let result = parse();
    match WORK.with(|work| work.borrow().error.clone()) {
        Some(error) => Err(error),
        None => match result {
            Err(error) => Err(WORK
                .with(|work| work.borrow().mismatch.clone())
                .unwrap_or(error)),
            success => success,
        },
    }
}

struct Position;
impl Drop for Position {
    fn drop(&mut self) {
        WORK.with(|work| {
            work.borrow_mut().positions.pop();
        });
    }
}

pub(super) fn with_position<T>(position: Option<usize>, parse: impl FnOnce() -> T) -> T {
    WORK.with(|work| work.borrow_mut().positions.push(position));
    let _position = Position;
    parse()
}

pub(super) fn remaining_steps() -> usize {
    WORK.with(|work| {
        let work = work.borrow();
        if work.nesting > 0 {
            work.remaining
        } else {
            DEFAULT_STEP_BUDGET
        }
    })
}

pub(super) fn charge_steps(steps: usize) {
    WORK.with(|work| {
        let mut work = work.borrow_mut();
        if work.nesting > 0 {
            work.remaining = work.remaining.saturating_sub(steps);
        }
    });
}

#[cfg(test)]
pub(crate) fn with_step_budget<T>(budget: usize, parse: impl FnOnce() -> T) -> T {
    let saved = WORK.with(|work| {
        let mut work = work.borrow_mut();
        let prev = (work.nesting, work.remaining);
        work.nesting += 1;
        work.remaining = budget;
        prev
    });
    struct Restore(usize, usize);
    impl Drop for Restore {
        fn drop(&mut self) {
            WORK.with(|work| {
                let mut work = work.borrow_mut();
                work.nesting = self.0;
                work.remaining = self.1;
            });
        }
    }
    let _restore = Restore(saved.0, saved.1);
    parse()
}

fn refuse(run: &Run<'_>, at: usize, error: ParserFailure) -> Parsed {
    let error = error.map_end_at(|end| run.view.to_original_end(end));
    WORK.with(|work| {
        let mut work = work.borrow_mut();
        if matches!(error, ParserFailure::Syntax { .. }) {
            work.mismatch = Some(DefinitionParseError::GeneratedParser {
                at: run.view.to_original(BytePos(at)),
                error,
            });
            return;
        }
        if work.error.is_none() {
            work.error = Some(DefinitionParseError::GeneratedParser {
                at: run.view.to_original(BytePos(at)),
                error,
            });
        }
    });
    if WORK.with(|work| work.borrow().error.is_some()) {
        categories::stop();
    }
    None
}

/// A rich alias transfers its enclosing descriptor to the generated engine.
/// Keeping `atomic`, `orelse` and repetitions inside that execution is essential:
/// interpreting only the leaf alias would lose consumed-error/backtrack state.
pub(super) fn needs(descr: &Descr) -> bool {
    let mut pending = vec![descr];
    while let Some(descr) = pending.pop() {
        match descr {
            Descr::Const(name) => {
                if matches!(
                    simple(name).as_deref(),
                    Some("colEq" | "colGe" | "colGt" | "lineEq" | "ws" | "linebreak")
                ) {
                    return true;
                }
                if simple(name).is_some_and(|alias| {
                    extension_census()
                        .aliases
                        .get(&alias)
                        .is_some_and(|info| info.arity == 0)
                        && !no_input(&alias)
                        && !matches!(
                            alias.as_str(),
                            "ident"
                                | "num"
                                | "str"
                                | "char"
                                | "scientific"
                                | "name"
                                | "hole"
                                | "tacticSeq"
                                | "noWs"
                                | "hygieneInfo"
                                | "ws"
                                | "linebreak"
                        )
                }) {
                    return true;
                }
            }
            Descr::Unary(name, body) => {
                if matches!(
                    simple(name).as_deref(),
                    Some(
                        "atomic"
                            | "optional"
                            | "many"
                            | "many1"
                            | "lookahead"
                            | "notFollowedBy"
                            | "withPosition"
                            | "withoutPosition"
                            | "patternIgnore"
                    )
                ) {
                    return true;
                }
                pending.push(body);
            }
            Descr::Node { body, .. }
            | Descr::TrailingNode { body, .. }
            | Descr::NodeWithAntiquot(_, _, body) => pending.push(body),
            Descr::Binary(name, left, right) => {
                if simple(name).as_deref() == Some("orelse") {
                    return true;
                }
                pending.push(left);
                pending.push(right);
            }
            Descr::SepBy { .. } => return true,
            _ => {}
        }
    }
    false
}

enum Request<'a> {
    Description(&'a Descr),
    Candidates(&'a [usize]),
}

pub(super) fn description(run: &Run<'_>, descr: &Descr, at: usize, end: usize) -> Parsed {
    read(run, Request::Description(descr), at, end, 0)
}

/// A quoted builtin slot may capture a whole signature/sequence, not just a
/// leaf inside it. Reuse the registered alias's own antiquotation combinator,
/// including its longest-match handling of typed captures and repetitions.
pub(crate) fn quoted_builtin_operand(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    alias: &str,
    at: usize,
    end: usize,
) -> Option<(Syntax, usize)> {
    if !crate::quotations::inside() || extension_census().aliases.get(alias)?.arity != 0 {
        return None;
    }
    let run = Run {
        leaves,
        view,
        tokens,
    };
    let descr = Descr::Const(Name::from_components([alias]));
    let (mut items, next) = description(&run, &descr, at, end)?;
    (items.len() == 1)
        .then(|| items.pop().map(|syntax| (syntax, next)))
        .flatten()
}

/// `None` means this set stays on the existing parser. Once selected, an error
/// from the generated engine is never retried by that other implementation.
pub(super) fn candidates(
    run: &Run<'_>,
    indices: &[usize],
    at: usize,
    end: usize,
    minimum: u32,
) -> Option<Parsed> {
    let grammar = active()?;
    if !indices
        .iter()
        .any(|&index| needs(&grammar.decls[index].descr))
    {
        return None;
    }
    Some(read(run, Request::Candidates(indices), at, end, minimum))
}

fn read(run: &Run<'_>, request: Request<'_>, at: usize, end: usize, minimum: u32) -> Parsed {
    let census = extension_census();
    let grammar = active()?;
    let start = run.tokens.get(at)?.extent.start().0;
    if WORK.with(|work| work.borrow().error.is_some()) {
        return None;
    }
    let interpreter = grammar.generated_interpreter(reference_builtin_interpreter());
    let interpreter = match interpreter {
        Ok(interpreter) => interpreter,
        Err(error) => return refuse(run, start, ParserFailure::Description(error)),
    };
    // Retain the full prefix so columns and byte offsets remain those of the
    // command. The endpoint excludes the next enclosing operand/delimiter.
    let limit = run
        .tokens
        .get(end)
        .map_or(run.view.normalized().len_bytes(), |token| {
            token.extent.start().0
        });
    let source = SourceText::from_utf8(&run.view.normalized().as_bytes()[..limit]).ok()?;
    let (remaining, saved_pos) = WORK.with(|work| {
        let work = work.borrow();
        (
            work.remaining,
            work.positions
                .last()
                .copied()
                .unwrap_or_else(|| run.tokens.first().map(|token| token.extent.start().0)),
        )
    });
    if remaining == 0 {
        return refuse(
            run,
            start,
            ParserFailure::Resource(ParserResourceLimit::Steps),
        );
    }
    let input = ParserInput {
        source: &source,
        start,
        saved_pos,
        quot_depth: crate::quotations::depth(),
        precedence: minimum,
        max_steps: remaining,
        verso_docs: grammar.docs.verso(false),
        verso_module_docs: grammar.docs.verso(true),
    };
    let parsed = match request {
        Request::Description(descr) => {
            interpreter.run_description(descr, &census.alias_declarations, input)
        }
        Request::Candidates(indices) => {
            let mut indices = indices.to_vec();
            indices.sort_unstable();
            let declarations: Vec<_> = indices
                .into_iter()
                .map(|index| grammar.decls[index].as_ref())
                .collect();
            interpreter.run_candidates(&declarations, input)
        }
    };
    WORK.with(|work| {
        let mut work = work.borrow_mut();
        work.remaining = work.remaining.saturating_sub(parsed.steps);
    });
    let mut syntax = match parsed.result {
        Ok(syntax) => syntax,
        Err((position, error)) => return refuse(run, position, error),
    };
    let next = run
        .tokens
        .partition_point(|token| token.extent.start().0 < parsed.next);
    if next > end
        || next < at
        || parsed.next > limit
        || next > at && run.tokens[next - 1].extent.end().0 > parsed.next
    {
        return refuse(run, parsed.next, ParserFailure::Boundary);
    }
    // Shared tokens retain their established trivia ownership. Generated
    // subtoken leaves (raw comments, interpolation and hygiene nodes) retain
    // the exact spans emitted by their builtin combinator.
    let mut pending: Vec<_> = syntax.iter_mut().collect();
    while let Some(syntax) = pending.pop() {
        match syntax {
            Syntax::Node { args, .. } => pending.extend(args.iter_mut()),
            Syntax::Atom { info, .. } | Syntax::Ident { info, .. } => {
                let SourceInfo::Original { pos, end_pos, .. } = info else {
                    continue;
                };
                let index = run
                    .tokens
                    .partition_point(|token| token.extent.start() < *pos);
                if let Some(token) = run.tokens.get(index)
                    && token.extent.start() == *pos
                    && token.extent.end() == *end_pos
                    && let Ok(leaf) = run.leaves.leaf(index)
                {
                    *info = leaf.info();
                }
            }
            Syntax::Missing => {}
        }
    }
    Some((syntax, next))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn command_reuse_preserves_trivia_and_charges_each_consumer() {
        let file = FileGrammar::new(false, &[], None).unwrap();
        let grammar = file.grammar();
        let source = "-- λ\r\ndef α : Nat := 42 -- tail\r\n";
        let (command, spent) = with_step_budget(MAX_ALIAS_STEPS, || {
            let parsed = with_grammar(&grammar, || crate::parse_source_command(source.as_bytes()));
            (parsed.unwrap(), MAX_ALIAS_STEPS - remaining_steps())
        });
        assert!(spent > 0);
        let last = || grammar.recent_commands.last().unwrap();
        let first = last();
        let definition = with_step_budget(MAX_ALIAS_STEPS, || {
            let parsed = with_grammar(&file.grammar(), || {
                crate::parse_definition(source.as_bytes())
            });
            assert_eq!(remaining_steps(), MAX_ALIAS_STEPS - spent);
            parsed.unwrap()
        });
        assert!(Rc::ptr_eq(&first, &last()), "second consumer missed");
        assert_eq!(command.syntax(), definition.syntax());
        assert_eq!(command.epilogue(), definition.epilogue());
        assert_eq!(definition.reconstruct_original(), source.as_bytes());
        assert_eq!(definition.source_view().removed_count(), 2);
        let exhausted = with_step_budget(spent - 1, || {
            with_grammar(&grammar, || crate::parse_source_command(source.as_bytes()))
        });
        assert!(matches!(
            exhausted,
            Err(DefinitionParseError::GeneratedParser {
                error: ParserFailure::Resource(ParserResourceLimit::Steps),
                ..
            })
        ));
        assert!(Rc::ptr_eq(&first, &last()));

        // Equal normalized text still has a different original-byte mapping.
        let lf = source.replace("\r\n", "\n");
        let next = with_grammar(&grammar, || crate::parse_definition(lf.as_bytes())).unwrap();
        assert!(!Rc::ptr_eq(&first, &last()));
        assert_eq!(next.reconstruct_original(), lf.as_bytes());
        assert_eq!(next.source_view().removed_count(), 0);
        let changed = lf.replace("42", "43");
        let next = with_grammar(&grammar, || crate::parse_definition(changed.as_bytes())).unwrap();
        assert_ne!(next.syntax(), command.syntax());
        assert_eq!(next.reconstruct_normalized().unwrap(), changed.as_bytes());
    }

    #[test]
    fn command_reuse_is_local_to_the_active_grammar_and_excludes_file_resolution() {
        let mut file = FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only();
        let original = file.grammar();
        let source = b"declareOnce!";
        let declaration = crate::parse_source_command(
            br#"syntax (name := declareOnce) "declareOnce!" : command"#,
        )
        .unwrap();
        file.declare(declaration.syntax()).unwrap();
        let active = file.grammar();
        with_grammar(&active, || {
            let parsed = crate::parse_source_command(source).unwrap();
            assert!(!active.recent_commands.list().is_empty());
            assert!(with_grammar(&original, || crate::parse_source_command(source)).is_err());
            assert!(original.recent_commands.list().is_empty());
            assert_eq!(crate::parse_source_command(source).unwrap(), parsed);
        });
        let snapshot = file.clone();
        assert!(snapshot.grammar().recent_commands.list().is_empty());
        let abbreviation =
            crate::parse_source_command(br#"syntax pieces := "[" withoutPosition(term,*,?) "]""#)
                .unwrap();
        file.declare(abbreviation.syntax()).unwrap();
        let quoted = b"def quoted := `(pieces| [1, 2])";
        file.parse_source_command(quoted).unwrap();
        assert!(with_grammar(&file.grammar(), || crate::parse_source_command(quoted)).is_err());
    }

    fn fresh_file() -> FileGrammar {
        FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only()
    }

    #[test]
    fn command_history_replays_only_inside_the_build_and_charges_full_work() {
        let source = "-- λ\r\ndef α : Nat := 42 -- tail\r\n";
        let parse = |grammar: &Arc<ActiveGrammar>| {
            with_step_budget(MAX_ALIAS_STEPS, || {
                let parsed =
                    with_grammar(grammar, || crate::parse_source_command(source.as_bytes()));
                (parsed.unwrap(), MAX_ALIAS_STEPS - remaining_steps())
            })
        };
        let (first, expected) = with_command_history(|| {
            let grammar = fresh_file().grammar();
            let expected = parse(&grammar);
            assert!(expected.1 > 0);
            let first = grammar.recent_commands.last().unwrap();
            with_grammar(&grammar, || crate::parse_source_command(b"def next := 1")).unwrap();
            let weak = Arc::downgrade(&grammar);
            drop(grammar);
            assert!(weak.upgrade().is_none());

            let nested = with_command_history(|| {
                let grammar = fresh_file().grammar();
                assert_eq!(parse(&grammar), expected);
                assert!(grammar.generated.get().is_some());
                Err::<(), _>("stop nested build")
            });
            assert_eq!(nested, Err("stop nested build"));
            let grammar = fresh_file().grammar();
            assert_eq!(parse(&grammar), expected);
            assert!(grammar.generated.get().is_none());
            assert!(Rc::ptr_eq(&first, &grammar.recent_commands.last().unwrap()));
            let exhausted = with_step_budget(expected.1 - 1, || {
                with_grammar(&fresh_file().grammar(), || {
                    crate::parse_source_command(source.as_bytes())
                })
            });
            assert!(matches!(
                exhausted,
                Err(DefinitionParseError::GeneratedParser {
                    error: ParserFailure::Resource(ParserResourceLimit::Steps),
                    ..
                })
            ));
            let lf = source.replace("\r\n", "\n");
            let grammar = fresh_file().grammar();
            let parsed = with_grammar(&grammar, || crate::parse_definition(lf.as_bytes())).unwrap();
            assert_eq!(parsed.reconstruct_original(), lf.as_bytes());
            assert!(grammar.generated.get().is_some());
            // A live file supplies lexical resolution even on the same bytes.
            let file = fresh_file();
            file.parse_source_command(source.as_bytes()).unwrap();
            assert!(file.grammar().generated.get().is_some());
            assert!(file.grammar().recent_commands.list().is_empty());
            (first, expected)
        });
        assert_eq!(Rc::strong_count(&first), 1);
        let grammar = fresh_file().grammar();
        assert_eq!(parse(&grammar), expected);
        assert!(grammar.generated.get().is_some());
    }

    #[test]
    fn command_history_checks_tokens_categories_declaration_order_and_docs() {
        let parse = |grammar: &Arc<ActiveGrammar>| {
            with_grammar(grammar, || crate::parse_source_command(b"def x := 1")).unwrap()
        };
        with_command_history(|| {
            let original = fresh_file().grammar();
            let expected = parse(&original);
            let mut changed = fresh_file().grammar();
            let grammar = Arc::get_mut(&mut changed).unwrap();
            let matches = |grammar: &ActiveGrammar| {
                COMMAND_HISTORY.with_borrow(|slot| {
                    slot.as_ref()
                        .unwrap()
                        .grammar
                        .as_ref()
                        .unwrap()
                        .matches(grammar)
                })
            };
            assert!(matches(grammar));
            grammar.docs.verso = true;
            assert!(!matches(grammar));
            grammar.docs.verso = false;
            grammar.command_decls.as_mut().unwrap().swap(0, 1);
            assert!(!matches(grammar));
            grammar.command_decls.as_mut().unwrap().swap(0, 1);
            let quotations = grammar.command_quot_categories.take();
            assert!(!matches(grammar));
            grammar.command_quot_categories = quotations;
            let behaviors = std::mem::take(&mut grammar.command_category_behaviors);
            assert!(!matches(grammar));
            grammar.command_category_behaviors = behaviors;
            assert!(matches(grammar));
            grammar.table.insert("freshKeyword");
            assert_eq!(parse(&changed), expected);
            assert!(changed.generated.get().is_some(), "different token table");
            assert!(!Rc::ptr_eq(
                &original.recent_commands.last().unwrap(),
                &changed.recent_commands.last().unwrap(),
            ));
        });
    }

    #[test]
    fn command_history_limits_retention_without_rejecting_later_commands() {
        let parse = |grammar: &Arc<ActiveGrammar>, index| {
            let source = format!("def x{index} := 1");
            let padded = format!("{source:<16384}");
            with_grammar(grammar, || crate::parse_definition(padded.as_bytes())).unwrap()
        };
        with_command_history(|| {
            let grammar = fresh_file().grammar();
            let first = parse(&grammar, 0);
            for index in 1..4 {
                parse(&grammar, index);
            }
            let fifth = parse(&grammar, 4);
            let next = fresh_file().grammar();
            assert_eq!(parse(&next, 0), first);
            assert!(next.generated.get().is_none());
            assert_eq!(parse(&next, 4), fifth);
            assert!(next.generated.get().is_some());
        });
    }

    #[test]
    fn the_history_of_one_file_covers_more_commands_than_that_of_a_build() {
        const COMMANDS: usize = 600;
        let parse = |grammar: &Arc<ActiveGrammar>, index| {
            let source = format!("theorem x{index} (a : Nat) : a + {index} = a + {index} := rfl");
            with_grammar(grammar, || crate::parse_source_command(source.as_bytes())).unwrap()
        };
        let kept = || {
            super::super::COMMAND_HISTORY.with_borrow(|slot| {
                let Some(history) = slot else { return 0 };
                let shared = history.file.as_ref().map(|file| {
                    let grammars = file.trees.grammars.lock().unwrap();
                    let of = |grammar: &Arc<GrammarTrees>| grammar.commands.lock().unwrap().len();
                    grammars.iter().map(of).sum()
                });
                shared.unwrap_or(history.commands.len())
            })
        };
        let alone = fresh_file().grammar();
        let fresh: Vec<_> = (0..COMMANDS).map(|index| parse(&alone, index)).collect();
        let twice = || {
            let first = fresh_file().grammar();
            assert!((0..COMMANDS).all(|index| parse(&first, index) == fresh[index]));
            let kept = kept();
            let second = fresh_file().grammar();
            assert!((0..COMMANDS).all(|index| parse(&second, index) == fresh[index]));
            // Whether the second reading needed an interpreter at all.
            (kept, second.generated.get().is_some())
        };
        assert_eq!(super::super::with_file_history(twice), (COMMANDS, false));
        let (few, read_again) = with_command_history(twice);
        assert!(few < COMMANDS && read_again, "{few}");
        assert_eq!(kept(), 0);
    }

    #[test]
    fn the_threads_that_read_a_file_share_its_trees_and_nobody_else_does() {
        let source = b"theorem x (a : Nat) : a = a := rfl";
        let parse = |grammar: &Arc<ActiveGrammar>| {
            with_step_budget(MAX_ALIAS_STEPS, || {
                let parsed = with_grammar(grammar, || crate::parse_source_command(source));
                (parsed.unwrap(), MAX_ALIAS_STEPS - remaining_steps())
            })
        };
        let expected = parse(&fresh_file().grammar());
        // What another thread finds out with a grammar of its own: the tree, the steps it was
        // charged, and whether it had to parse.
        let elsewhere = |history: &FileHistory, change: fn(&mut ActiveGrammar)| {
            std::thread::scope(|scope| {
                let read = || {
                    let mut grammar = fresh_file().grammar();
                    change(Arc::get_mut(&mut grammar).unwrap());
                    let result = history.enter(|| parse(&grammar));
                    (result, grammar.generated.get().is_some())
                };
                scope.spawn(read).join().unwrap()
            })
        };
        let outside = with_file_history(|| {
            assert_eq!(parse(&fresh_file().grammar()), expected);
            let history = FileHistory::of_this_thread();
            assert_eq!(elsewhere(&history, |_| ()), (expected.clone(), false));
            // The same command with another grammar is another command.
            let other = |grammar: &mut ActiveGrammar| {
                grammar.table.insert("freshKeyword");
            };
            assert_eq!(elsewhere(&history, other), (expected.clone(), true));
            assert_eq!(elsewhere(&history, other), (expected.clone(), false));
            assert_eq!(elsewhere(&history, |_| ()), (expected.clone(), false));
            let nested = with_file_history(FileHistory::of_this_thread);
            assert_eq!(elsewhere(&nested, |_| ()), (expected.clone(), true));
            with_command_history(FileHistory::of_this_thread)
        });
        assert_eq!(elsewhere(&outside, |_| ()), (expected, true));
        assert!(FileHistory::of_this_thread().0.is_none());
    }

    #[test]
    fn exhausted_alias_budget_cannot_succeed_through_optional() {
        let mut file = FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only();
        let declaration = crate::parse_source_command(
            b"syntax \"budgeted \" optional(bracketedBinder) \" done\" : command",
        )
        .unwrap();
        file.declare(declaration.syntax()).unwrap();
        let result = with_parse_errors(|| {
            WORK.with(|work| work.borrow_mut().remaining = 0);
            with_grammar(&file.grammar(), || {
                crate::parse_source_command(b"budgeted (n : Nat) done")
            })
        });
        assert!(matches!(
            result,
            Err(DefinitionParseError::GeneratedParser {
                error: ParserFailure::Resource(ParserResourceLimit::Steps),
                ..
            })
        ));
    }

    #[test]
    fn public_generated_entry_points_keep_depth_and_step_stops_sticky() {
        let interpreter = reference_builtin_interpreter();
        let depth = crate::builtin_interpreter::DEFAULT_MAX_DEPTH + 2;
        let nested = format!("{}Nat{}", "(".repeat(depth), ")".repeat(depth));
        let term = SourceText::from_utf8(nested.as_bytes()).unwrap();
        let error = interpreter
            .parse_category("term", &term, MAX_ALIAS_STEPS)
            .unwrap_err();
        assert!(error.unexpected.contains("depth"));
        let module = SourceText::from_utf8(format!("def deep := {nested}").as_bytes()).unwrap();
        let parsed = interpreter.parse_module(&module, MAX_ALIAS_STEPS);
        assert!(parsed.budget_exhausted);
        assert!(
            parsed
                .errors
                .iter()
                .any(|error| error.unexpected.contains("depth"))
        );
        let tiny = SourceText::from_utf8(b"Nat").unwrap();
        assert!(interpreter.parse_category("term", &tiny, 0).is_err());
    }
}
