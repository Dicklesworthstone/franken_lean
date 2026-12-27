//! File-level scope commands. The ordinary declaration parser remains the only
//! declaration parser; this layer partitions original bytes without rewriting.
use super::*;
pub mod attributes;
pub mod guard_spec;
pub mod imports;
pub mod instances;
pub mod modifiers;
pub mod mutual;
mod opening;
pub mod reducibility;
pub(crate) mod syntax_decls;
pub mod trees;
pub mod variables;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScopeCommand {
    /// The kernel quotient initialization command. It declares one checked
    /// primitive quartet, with root names independent of the lexical scope.
    InitQuot,
    /// The generated `addDocString` command names an existing declaration.
    /// Documentation has the same validation-only policy as declaration docs;
    /// the source driver must still check resolution and current-file ownership.
    AddDeclDoc(Name),
    /// The builtin `recommended_spelling` documentation command
    /// (`Lean/Elab/RecommendedSpelling.lean`). Validates every listed global
    /// constant uniquely without overload (including imported declarations).
    RecommendedSpelling(Vec<Name>),
    Namespace(Name),
    Section(Option<Name>),
    /// The pin's `sectionHeader` public and exposure defaults. These are lexical
    /// flags restored by the matching `end`, not declaration modifiers to drop.
    SectionWithModifiers {
        name: Option<Name>,
        public: bool,
        expose: bool,
        /// Suppress declaration code-generation failures, not elaboration or checking.
        noncomputable: bool,
        /// Declarations without a modifier of their own are `meta`.
        meta: bool,
    },
    End(Option<Name>),
    Open(Vec<Name>),
    OpenScoped(Vec<Name>),
    Universe(Vec<Name>),
    Variable(Syntax),
    Include(Vec<Name>),
    Omit(Vec<Name>),
    /// Mixed name and instance-type selectors in the original command tree.
    OmitBinders(Syntax),
    Simp(attributes::SimpAttribute),
    /// Preserve the attribute kinds and source order for checked symmetry
    /// registration, including lexical `local` and namespace `scoped` entries.
    Symm(Syntax),
    /// Preserve the attribute kinds, options, and source order for checked
    /// extensionality registration (`attribute [ext] ...`).
    Ext(Syntax),
    /// Preserve the attribute kinds, modifiers, and source order for checked
    /// `grind` attribute registration (`attribute [grind ...] ...`).
    Grind(Syntax),
    /// Preserve the attribute kinds and source order for `cases_eliminator`,
    /// `induction_eliminator` and `elab_as_elim`.
    CustomEliminator(Syntax),
    /// Explicit E-matching triggers, elaborated in the named proof's telescope.
    GrindPattern(Syntax),
    /// Late constructor auxiliaries requested for an admitted inductive. The
    /// driver retains the canonical tree and checks every generated definition.
    ConstructorElims(Syntax),
    Instance(instances::InstanceAttribute),
    Reducibility(reducibility::ReducibilityAttribute),
    /// Executable metadata is checked against admitted declarations by the
    /// source driver; preserve the complete attribute tree and its ordering.
    Executable(Syntax),
    /// `open A B in <command>` (`Lean.Parser.Command.in`): the pin's macro elaborates it as
    /// `section open A B <command> end`. `body` is the byte offset, within this command's own
    /// source, where the inner command starts.
    OpenIn {
        names: Vec<Name>,
        scoped: bool,
        body: usize,
    },
    /// `<command> in <command>` (`Lean.Parser.Command.in`) for any other head the partition joins
    /// (`variable`, `universe`, `include`, `omit`, an explicit `open Ns (a)`): the
    /// pin's macro elaborates it as `section <head> <body> end`. `head` is where the head command's
    /// own source ends (the `in`), and `body` is as in [`ScopeCommand::OpenIn`].
    In {
        head: usize,
        body: usize,
    },
    /// `set_option <name> <value>` (`Lean.Parser.Command.«set_option»`): the option holds to the
    /// end of the enclosing `section` or `namespace`. `value` is the pin's `optionValue` (`true`,
    /// `false`, a string or a numeral) as read; whether it is admitted is the option table's
    /// decision, not the parser's.
    SetOption {
        name: Name,
        value: fln_core::options::DataValue,
    },
    /// `set_option <name> <value> in <command>`: the pin's `in` macro elaborates it as
    /// `section set_option <name> <value> <command> end`. `body` is as in [`ScopeCommand::OpenIn`].
    SetOptionIn {
        name: Name,
        value: fln_core::options::DataValue,
        body: usize,
    },
    /// `[docComment] #guard_msgs [spec] in <command>` (`Lean.guardMsgsCmd`). `expected` is the
    /// doc's text as the pin's `elabGuardMsgs` reads it: `getDocStringText` (between `/--` and
    /// `-/`), ASCII-trimmed, `⏎` markers removed; `""` without a doc. `specified` records a
    /// `(…)` spec, which this parser does not read. `body` is as in [`ScopeCommand::OpenIn`].
    GuardMsgs {
        expected: String,
        specified: bool,
        body: usize,
    },
    /// `export Ns (a b …)` (`Lean.Parser.Command.export`): the pin's `elabExport` makes each
    /// `currentNamespace ++ a` an alias of the declaration `a` names in the namespaces `Ns`
    /// resolves to.
    Export {
        namespace: Name,
        names: Vec<Name>,
    },
    /// `open Ns (a b …)` (`openOnly`): the pin's `elabOpenDecl` resolves each name in the
    /// namespaces `Ns` resolves to and adds `OpenDecl.explicit a Ns.a`.
    OpenExplicit {
        namespace: Name,
        names: Vec<Name>,
    },
    /// `open Ns renaming x → y` opens the selected declarations under new names.
    OpenRenaming {
        namespace: Name,
        renames: Vec<(Name, Name)>,
    },
    /// `open Ns hiding x y` opens the namespace with exact name exclusions.
    OpenHiding {
        namespace: Name,
        names: Vec<Name>,
    },
    Trivia,
    /// `#exit` (`Lean.Parser.Command.exit`): the pin warns "using 'exit' to interrupt Lean"
    /// (`elabExit`) and stops there, a terminal command (`Parser.isTerminalCommand`); the
    /// partition keeps nothing after it.
    Exit,
}

/// Lex with the scope layer's table, the one declaration bodies use: the implicit-Init table, or
/// the entered grammar's (`crate::extensions::with_grammar`). Every scope keyword this layer
/// recognises (`namespace`, `end`, `open`, `universe`, `scoped`, `omit`, …) is a token at the
/// pin, so nothing is added by hand; `prelude` is header-only and lives in `imports`' header
/// table.
fn lex(view: &SourceView) -> Result<fln_syntax::run::LexRun, DefinitionParseError> {
    crate::lex_source(view)
}
pub(crate) enum ScopeLex {
    Clean(Vec<LexedToken>),
    Refused {
        prefix: Vec<LexedToken>,
        first_refusal: BytePos,
    },
}

/// Lex `view` up to any first lexical refusal. Callers that only recognize a
/// subset of commands (scope controls, `mutual`) must not preempt the
/// authoritative generated command parser (`parse_source_command`) when a
/// non-matching command contains a lexical refusal: the pin's `recover`
/// handlers (such as `declId`'s `skipUntilWsOrDelim`) advance past the bad
/// token before recording the error position.
pub(crate) fn lex_for_scope(view: &SourceView) -> Result<ScopeLex, DefinitionParseError> {
    let run = lex(view)?;
    let mut prefix = Vec::new();
    for event in run.events {
        match event {
            Event::Token(token) => prefix.push(token),
            Event::Refused { error, .. } => {
                return Ok(ScopeLex::Refused {
                    prefix,
                    first_refusal: error.at(),
                });
            }
            Event::Trivia(_) => {}
        }
    }
    Ok(ScopeLex::Clean(prefix))
}

fn body_start_after(
    view: &SourceView,
    tokens: &[LexedToken],
    in_index: usize,
    first_refusal: Option<BytePos>,
    source_len: usize,
) -> Option<usize> {
    if let Some(body) = tokens.get(in_index + 1) {
        return Some(view.to_original(body.extent.start()).0);
    }
    let first_refusal = first_refusal?;
    let after_in = tokens.get(in_index)?.extent.end();
    let start = match fln_syntax::trivia::scan_trivia(view.normalized(), after_in) {
        Ok(ws) => ws,
        Err(err) => err.at().min(first_refusal),
    };
    let orig = view.to_original(start).0;
    (orig < source_len).then_some(orig)
}

pub(crate) fn tokens(view: &SourceView) -> Result<Vec<LexedToken>, DefinitionParseError> {
    let run = lex(view)?;
    let diagnostics: Vec<_> = run
        .diagnostics()
        .into_iter()
        .map(|(message, at)| ParseDiagnostic {
            message,
            at: view.to_original(at),
        })
        .collect();
    if !diagnostics.is_empty() {
        return Err(NatDefinitionParseError::Lexical { diagnostics });
    }
    Ok(run
        .events
        .into_iter()
        .filter_map(|event| match event {
            Event::Token(token) => Some(token),
            _ => None,
        })
        .collect())
}

/// The original byte offset at which the pin positions a declaration command's warnings, such as
/// "declaration uses `sorry`": the declared name for `def`, `theorem`, `abbrev`, `opaque`,
/// `axiom` and a named `instance`, and the keyword for `example`, an anonymous `instance`,
/// `structure`, `class` and `inductive` (measured at the pinned v4.32.0: `protected def Foo.bar`
/// after a doc comment and an attribute warns at the name; `structure S` with a `sorry` field
/// default warns at `structure`). `None` when no declaration keyword is found.
pub fn declaration_warning_offset(source: &[u8]) -> Option<usize> {
    let original = SourceText::from_utf8(source).ok()?;
    let view = SourceView::of(&original);
    // The declaration has already been parsed in its file grammar. A notation in its
    // signature or body can be unknown to this later scan of the original bytes.
    let (tokens, refused) = partition_tokens(&view).ok()?;
    let symbol = |index: usize| match tokens.get(index).map(|token| &token.kind) {
        Some(TokenKind::Symbol(symbol)) => Some(symbol.as_str()),
        _ => None,
    };
    // A keyword inside an attribute list (`@[instance] def f`) names an attribute, not the
    // declaration.
    let mut depth = 0usize;
    let keyword = (0..tokens.len()).find(|&index| {
        match symbol(index) {
            Some("@[") => depth += 1,
            Some("[") if depth > 0 => depth += 1,
            Some("]") if depth > 0 => depth -= 1,
            _ => {}
        }
        depth == 0
            && matches!(
                symbol(index),
                Some(
                    "def"
                        | "theorem"
                        | "abbrev"
                        | "opaque"
                        | "axiom"
                        | "instance"
                        | "example"
                        | "structure"
                        | "class"
                        | "inductive"
                )
            )
    })?;
    let named = matches!(
        symbol(keyword),
        Some("def" | "theorem" | "abbrev" | "opaque" | "axiom" | "instance")
    ) && matches!(
        tokens.get(keyword + 1).map(|token| &token.kind),
        Some(TokenKind::Ident(_))
    );
    let reference_index = if named { keyword + 1 } else { keyword };
    let reference = tokens[reference_index].extent.start();
    if refused.iter().any(|(_, at)| *at < reference) {
        return None;
    }
    Some(view.to_original(reference).0)
}

/// The non-trivia command substring used by the pin's `elabCommandTopLevel`
/// (`Command.lean:636-641`, `stx.getSubstring? (withLeading := false) (withTrailing := false)`
/// followed by `trimAscii`) to seed `withInitQuotContext`. Call inside the active grammar
/// (`grammar.enter(...)`) so imported command tokens participate in lexing.
pub fn command_quot_hint_text(source: &[u8]) -> Result<Option<String>, DefinitionParseError> {
    let original = SourceText::from_utf8(source).map_err(NatDefinitionParseError::Source)?;
    let view = SourceView::of(&original);
    let (tokens, _) = partition_tokens(&view)?;
    let (Some(first), Some(last)) = (tokens.first(), tokens.last()) else {
        return Ok(None);
    };
    let slice = view
        .normalized()
        .as_str()
        .get(first.extent.start().0..last.extent.end().0)
        .unwrap_or_default()
        .trim_ascii();
    if slice.is_empty() {
        Ok(None)
    } else {
        Ok(Some(slice.to_owned()))
    }
}

/// [`tokens`] for [`partition`], which goes past a refusal of one token: a symbol the table
/// does not have (a notation this table lacks, such as a scoped one) or a character literal with
/// no closing quote (`x#'lt` without the scoped `#'`). The pin's frontend reports such an error on
/// the command that holds it and goes on with the next command; here that command keeps its
/// bytes, so parsing it refuses it where the token starts. Every other refusal (an unterminated
/// comment, string or identifier escape, which runs on past the command) still refuses the whole
/// source.
/// The tokens [`partition`] reads, with the one-token refusals it goes past (message and
/// normalized position), which only the command holding them reports.
type PartitionTokens = (Vec<LexedToken>, Vec<(&'static str, BytePos)>);

fn partition_tokens(view: &SourceView) -> Result<PartitionTokens, DefinitionParseError> {
    partition_tokens_with_heads(view, &PartitionCommandHeads::new(), Broken::Refused)
}

fn partition_tokens_with_heads(
    view: &SourceView,
    heads: &PartitionCommandHeads,
    broken: Broken,
) -> Result<PartitionTokens, DefinitionParseError> {
    // Partitioning precedes lexical scope transitions. A receipt-bound scoped
    // command must start its own slice even before `open scoped` is applied;
    // parsing that slice still uses only the actually active grammar.
    let run = crate::extensions::with_partition_token_table(|table| {
        if heads.is_empty() {
            crate::lex_source_with_table(view, table)
        } else {
            let mut table = table.clone();
            for head in heads.keys() {
                table.insert(head);
            }
            crate::lex_source_with_table(view, &table)
        }
    })?;
    let diagnostics: Vec<_> = run
        .events
        .iter()
        .filter_map(|event| match event {
            Event::Refused { error, .. } if refusal_of_one_token(error) => None,
            Event::Token(_) | Event::Trivia(_) => None,
            Event::Refused { error, .. } => Some(ParseDiagnostic {
                message: error.message(),
                at: view.to_original(error.at()),
            }),
        })
        .collect();
    if !diagnostics.is_empty() && broken == Broken::Refused {
        return Err(NatDefinitionParseError::Lexical { diagnostics });
    }
    let mut refused = Vec::new();
    let mut tokens = Vec::new();
    for event in run.events {
        match event {
            Event::Token(token) => tokens.push(token),
            // It runs on to the end of the text, and so does the command that has it.
            Event::Refused { error, .. } if !refusal_of_one_token(&error) => break,
            Event::Refused { error, .. } => refused.push((error.message(), error.at())),
            Event::Trivia(_) => {}
        }
    }
    Ok((tokens, refused))
}

/// Leading atoms declared by source command syntax. This is only a boundary hint:
/// it never installs a parser or authorizes a macro. The actual command parser
/// still checks the complete declaration and every later invocation.
type PartitionCommandHeads = std::collections::BTreeMap<String, BytePos>;
type DeclaredCommandHeads = (std::collections::BTreeSet<String>, BytePos);

fn partition_column(view: &SourceView, token: &LexedToken) -> usize {
    let source = view.normalized();
    let start = token.extent.start();
    start.0
        - source
            .line_start(source.line_of(start))
            .expect("token line")
            .0
}

/// Locate a bounded syntax header without inspecting its macro implementation.
/// Only the header's generated `stx` trees can contribute command boundary hints.
fn partition_command_header(
    view: &SourceView,
    tokens: &[LexedToken],
    keyword: usize,
    base_column: usize,
) -> Option<(std::ops::Range<usize>, BytePos)> {
    const HEADER_TOKENS: usize = 4096;
    let source = view.normalized();
    let end = tokens.len().min(keyword.saturating_add(HEADER_TOKENS));
    let symbol = |at: usize, expected: &str| {
        at < end && matches!(&tokens[at].kind, TokenKind::Symbol(found) if found == expected)
    };
    let word = |at: usize, expected: &str| {
        at < end
            && matches!(&tokens[at].kind, TokenKind::Symbol(_) | TokenKind::Ident(_))
            && source.span_str(tokens[at].extent) == Some(expected)
    };
    let group_end = |start: usize| {
        let mut depth = 0_usize;
        for (at, token) in tokens.iter().enumerate().take(end).skip(start) {
            if let TokenKind::Symbol(text) = &token.kind {
                match bracket(text) {
                    Some(true) => depth += 1,
                    Some(false) => {
                        depth = depth.checked_sub(1)?;
                        if depth == 0 {
                            return Some(at + 1);
                        }
                    }
                    None => {}
                }
            }
        }
        None
    };
    let is_macro = symbol(keyword, "macro");
    let mut first = keyword + 1;
    if symbol(first, ":") {
        first += 1;
        if symbol(first, "(") {
            first = group_end(first)?;
        } else if first < end
            && (matches!(&tokens[first].kind, TokenKind::Literal(LiteralKind::Nat))
                || ["max", "arg", "lead", "min", "min1"]
                    .iter()
                    .any(|value| word(first, value)))
        {
            first += 1;
        } else {
            return None;
        }
    }
    for option in ["name", "priority"] {
        if symbol(first, "(") && word(first + 1, option) && symbol(first + 2, ":=") {
            first = group_end(first)?;
        }
    }
    let mut depth = 0_usize;
    for at in first..end {
        let token = &tokens[at];
        if depth == 0
            && source.line_of(token.extent.start()) > source.line_of(tokens[at - 1].extent.end())
            && partition_column(view, token) <= base_column
        {
            return None;
        }
        if depth == 0 && symbol(at, ":") && word(at + 1, "command") {
            let tail = if is_macro {
                symbol(at + 2, "=>")
            } else {
                tokens.get(at + 2).is_none_or(|next| {
                    source.line_of(next.extent.start())
                        > source.line_of(tokens[at + 1].extent.end())
                })
            };
            if tail && first < at {
                return Some((first..at, tokens[at + 1].extent.end()));
            }
        }
        if let TokenKind::Symbol(text) = &token.kind {
            if depth == 0 && matches!(text.as_str(), ":=" | "=>") {
                return None;
            }
            match bracket(text) {
                Some(true) => depth += 1,
                Some(false) => depth = depth.checked_sub(1)?,
                None => {}
            }
        }
    }
    None
}

/// Use the generated syntax-expression parser, including its grouping and
/// alternative precedence. A later item contributes only after a proven
/// nullable prefix; unknown parser names never expose their following atoms.
fn partition_declared_command_heads(
    view: &SourceView,
    tokens: &[LexedToken],
    keyword: usize,
    base_column: usize,
) -> Result<Option<DeclaredCommandHeads>, DefinitionParseError> {
    use crate::builtin_interpreter::{DEFAULT_STEP_BUDGET, ParserFailure, ParserInput};
    let Some((header, after)) = partition_command_header(view, tokens, keyword, base_column) else {
        return Ok(None);
    };
    let offset = tokens[header.start].extent.start().0;
    let end = tokens[header.end].extent.start().0;
    // The parser cannot read the category delimiter, a later command or a macro
    // RHS. Its local positions are mapped back through the original source view.
    let source = SourceText::from_utf8(&view.normalized().as_bytes()[offset..end])
        .map_err(NatDefinitionParseError::Source)?;
    let is_macro = matches!(&tokens[keyword].kind, TokenKind::Symbol(text) if text == "macro");
    let description = crate::extensions::Descr::Cat(Name::from_components(["stx"]), 1023);
    let aliases = std::collections::BTreeMap::new();
    let mut remaining_steps = DEFAULT_STEP_BUDGET;
    let mut heads = std::collections::BTreeSet::new();
    let mut cursor = header.start;
    while cursor < header.end {
        // Each macro argument may have the adjacent `name:` binder, including
        // an optional prefix or an alternative that owns the leading atom.
        if is_macro
            && cursor + 1 < header.end
            && matches!(&tokens[cursor].kind, TokenKind::Ident(_))
            && matches!(&tokens[cursor + 1].kind, TokenKind::Symbol(text) if text == ":")
            && tokens[cursor].extent.end() == tokens[cursor + 1].extent.start()
        {
            cursor += 2;
        }
        if cursor == header.end {
            return Ok(None);
        }
        let start = tokens[cursor].extent.start().0 - offset;
        let run = crate::extensions::default_init_interpreter().run_description(
            &description,
            &aliases,
            ParserInput {
                source: &source,
                start,
                saved_pos: None,
                quot_depth: 0,
                precedence: 1023,
                max_steps: remaining_steps,
                verso_docs: false,
                verso_module_docs: false,
            },
        );
        remaining_steps = remaining_steps.saturating_sub(run.steps);
        let syntax = match run.result {
            Ok(syntax) if run.next > start => syntax,
            Err((at, error @ ParserFailure::Resource(_))) => {
                return Err(NatDefinitionParseError::GeneratedParser {
                    at: view.to_original(BytePos(offset + at)),
                    error,
                });
            }
            _ => return Ok(None),
        };
        let [item] = syntax.as_slice() else {
            return Ok(None);
        };
        let first = crate::extensions::partition_syntax_heads(item).map_err(|limit| {
            NatDefinitionParseError::GeneratedParser {
                at: view.to_original(BytePos(offset + start)),
                error: ParserFailure::Resource(limit),
            }
        })?;
        let Some((first, nullable)) = first else {
            return Ok(None);
        };
        heads.extend(first);
        if !nullable {
            return Ok(Some((heads, after)));
        }
        cursor += tokens[cursor..header.end]
            .partition_point(|token| token.extent.start().0 < offset + run.next);
    }
    // A production that can consume no tokens cannot start a command slice.
    Ok(None)
}

/// Find only top-level declaration headers. Quotations and bracketed operands
/// stay nested; indented bodies cannot declare file-level command heads.
fn partition_source_command_heads(
    view: &SourceView,
    tokens: &[LexedToken],
) -> Result<PartitionCommandHeads, DefinitionParseError> {
    let source = view.normalized();
    let mut heads = PartitionCommandHeads::new();
    let mut depth = 0_usize;
    let mut owner_column = None;
    let mut prefix_column = None;
    let mut mutual_until = 0;
    for (index, token) in tokens.iter().enumerate() {
        if index < mutual_until {
            continue;
        }
        let symbol = match &token.kind {
            TokenKind::Symbol(symbol) => Some(symbol.as_str()),
            _ => None,
        };
        if depth == 0 {
            let column = partition_column(view, token);
            let command_line = (index == 0
                || source.line_of(token.extent.start())
                    > source.line_of(tokens[index - 1].extent.end()))
                && owner_column.is_none_or(|base| column <= base);
            let prefix = symbol.is_some_and(|text| {
                modifiers::is_modifier(text) || matches!(text, "local" | "scoped" | "@[" | "/--")
            });
            if prefix && (command_line || prefix_column.is_some()) {
                prefix_column.get_or_insert(column);
            } else if command_line || prefix_column.is_some() {
                let base = prefix_column.take().unwrap_or(column);
                if matches!(symbol, Some("syntax" | "macro"))
                    && let Some((declared, after)) =
                        partition_declared_command_heads(view, tokens, index, base)?
                {
                    for head in declared {
                        heads.entry(head).or_insert(after);
                    }
                }
                if symbol == Some("#exit") {
                    break;
                }
                if symbol == Some("mutual") {
                    mutual_until = mutual::block_end(view, tokens, index)? + 1;
                    owner_column = None;
                    continue;
                }
                owner_column = if symbol.is_some_and(|text| {
                    control(text) || matches!(text, "module" | "prelude" | "import" | "/-!")
                }) {
                    None
                } else {
                    Some(base)
                };
            }
        }
        if let Some(symbol) = symbol {
            match bracket(symbol) {
                Some(true) => depth = depth.saturating_add(1),
                Some(false) => depth = depth.saturating_sub(1),
                None => {}
            }
        }
    }
    Ok(heads)
}

/// A refusal of one token that [`partition`] goes past, leaving it to the command that holds it.
pub(crate) fn refusal_of_one_token(error: &fln_syntax::run::RunError) -> bool {
    use fln_syntax::literal::LiteralError;
    use fln_syntax::run::RunError;
    use fln_syntax::token::TokenError;
    matches!(
        error,
        RunError::Token(
            TokenError::NotAToken { .. }
                | TokenError::UnterminatedIdentifierEscape { .. }
                | TokenError::Literal(
                    LiteralError::MissingEndOfCharLiteral { .. }
                        | LiteralError::ExpectedDigit { .. }
                ),
        )
    )
}
fn control(s: &str) -> bool {
    matches!(
        s,
        "namespace"
            | "section"
            | "end"
            | "open"
            | "universe"
            | "attribute"
            | "variable"
            | "include"
            | "omit"
            | "set_option"
    )
}
/// A command this grammar does not parse, at the head of a line where a declaration's body
/// cannot go on: it ends the declaration before it rather than becoming its tokens. (`set_option`
/// is a scope command, [`control`].)
fn line_command(s: &str) -> bool {
    !declaration(s)
        && !modifiers::is_modifier(s)
        && !matches!(s, "local" | "scoped")
        && (PIN_DOC_CARRIERS.contains(&s)
            || matches!(
                s,
                "grind_pattern"
                    | "deprecated_syntax"
                    | "seal"
                    | "unseal"
                    | "export"
                    | "init_grind_norm"
                    | "gen_injective_theorems%"
                    | "init_quot"
                    | "docs_to_verso"
            )
            || crate::extensions::is_partition_command_keyword(s))
}
/// A doc comment: the lexer's one token for `/--` or `/-!` and its whole body.
fn doc_comment(token: &LexedToken) -> bool {
    matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "/--" || symbol == "/-!")
}

/// The links to the reference manual in a declaration's doc comment that the pin refuses. It
/// attaches the docstring through `addMarkdownDocString`, whose `validateDocComment` runs
/// `rewriteManualLinksCore` (vendored `src/Lean/DocString/Links.lean`) and reports every link it
/// cannot rewrite as an error. A module doc (`/-!`) is stored unvalidated.
fn refused_links_of(view: &SourceView, token: &LexedToken) -> Vec<(BytePos, String)> {
    if !matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "/--") {
        return Vec::new();
    }
    let text = view.normalized().span_str(token.extent).unwrap_or("");
    // `commentBodyFn`: the space after `/--` and before `-/` does not belong to the text.
    let body = (text.get(3..).unwrap_or("")).trim_start_matches([' ', '\n']);
    let docstring = body.strip_suffix("-/").unwrap_or(body);
    let docstring = docstring.trim_end_matches([' ', '\n']);
    let start = token.extent.start().0 + (text.len() - body.len());
    refused_manual_links(docstring)
        .into_iter()
        .map(|(link, message)| (view.to_original(BytePos(start + link)), message))
        .collect()
}

/// The links to the manual that lead nowhere in the documentation of the command `source`: where
/// each begins, and what is wrong with it. The pin reports them, in this order, for a command
/// that has declared something, and the declaration stands.
pub fn refused_documentation_links(source: &[u8]) -> Vec<(BytePos, String)> {
    let scheme = MANUAL_SCHEME.as_bytes();
    if !source.windows(scheme.len()).any(|text| text == scheme) {
        return Vec::new();
    }
    let Ok(text) = SourceText::from_utf8(source) else {
        return Vec::new();
    };
    let view = SourceView::of(&text);
    let heads = PartitionCommandHeads::new();
    let Ok((tokens, _)) = partition_tokens_with_heads(&view, &heads, Broken::Kept) else {
        return Vec::new();
    };
    let spelling = |token: &LexedToken| view.normalized().span_str(token.extent);
    let (mut links, mut own) = (Vec::new(), 0);
    for (index, token) in tokens.iter().enumerate() {
        // That of a guard is what it expects.
        let next = tokens.get(index + 1).and_then(spelling);
        if next != Some("#guard_msgs") {
            links.extend(refused_links_of(&view, token));
        }
        if index == 0 {
            own = links.len();
        }
    }
    let mut depth = 0_usize;
    let mut words = (tokens.iter().skip(1)).filter_map(|token| {
        let word = spelling(token)?;
        match bracket(word) {
            Some(true) => depth += 1,
            Some(false) => depth = depth.saturating_sub(1),
            None if depth == 0 => return Some(word),
            None => {}
        }
        None
    });
    match words.find(|word| !modifiers::is_modifier(word) && !matches!(*word, "scoped" | "local")) {
        // The fields are documented before the type is.
        Some("structure") => links.rotate_left(own),
        Some("class") if words.next() != Some("inductive") => links.rotate_left(own),
        // Two commands stand for it, and each has the comment.
        Some("macro" | "elab" | "binder_predicate") => links.extend(links.clone()),
        _ => {}
    }
    links
}

const MANUAL_SCHEME: &str = "lean-manual://";

/// The errors `rewriteManualLinksCore` reports on `docstring`, scanning exactly as it does:
/// at each `lean-manual://`, the URL runs over URL characters, and a URL character that ends the
/// string ends the URL without being part of it; the path must be `section/<id>` or
/// `errorExplanation/<name>`, one nonempty item after the kind. The offset is the link's own.
/// After an error it goes on with the next character, so a link in the path is one more.
fn refused_manual_links(docstring: &str) -> Vec<(usize, String)> {
    let mut errors = Vec::new();
    let url_char = |c: char| {
        c.is_ascii_alphanumeric()
            || matches!(
                c,
                '-' | '.'
                    | '_'
                    | '~'
                    | ':'
                    | '/'
                    | '?'
                    | '#'
                    | '['
                    | ']'
                    | '@'
                    | '!'
                    | '$'
                    | '&'
                    | '\''
                    | '*'
                    | '+'
                    | ','
                    | ';'
                    | '='
            )
    };
    let mut at = 0;
    while let Some(found) = docstring[at..].find(MANUAL_SCHEME) {
        let start = at + found + MANUAL_SCHEME.len();
        let rest = &docstring[start..];
        let mut chars = rest.char_indices().peekable();
        let mut path_end = None;
        while let Some((offset, c)) = chars.next() {
            if url_char(c) && chars.peek().is_some() {
                continue;
            }
            path_end = Some(offset);
            break;
        }
        // At the very end of the string there is no character to end the URL: no rewrite and
        // no error.
        let Some(path_end) = path_end else {
            break;
        };
        // `rw`
        let path = &rest[..path_end];
        let mut parts = path.split('/');
        let kind = parts.next().unwrap_or("");
        let args: Vec<&str> = parts.collect();
        let message = match (kind, args.as_slice()) {
            ("", []) => "Missing documentation type".to_owned(),
            ("section" | "errorExplanation", [""]) => format!("Empty {kind} ID"),
            ("section" | "errorExplanation", [_]) => {
                at = start + path_end;
                continue;
            }
            ("section" | "errorExplanation", _) => format!(
                "Expected one item after `{kind}`, but got [{}]",
                args.join(", ")
            ),
            _ => format!(
                "Unknown documentation type `{kind}`. Expected one of the following: `section`, `errorExplanation`"
            ),
        };
        errors.push((at + found, message));
        at += found + 1;
    }
    errors
}

/// Refuses the doc comment at `tokens[index]` unless it is a module doc (a command of its own) or
/// leads what can carry it: a declaration this grammar parses, or a command only the pin parses
/// (`syntax`, `macro`, `add_decl_doc`, ...), with which the doc stays, so that one command is
/// refused where it is parsed rather than the whole file here. A declaration's doc must not need
/// manual-link validation, and the pin refuses `/-- d -/ #eval e` at the `#eval` and a doc at
/// end of input. Out of line, with the refusals built here, so they occupy nothing of
/// `partition`'s frame.
#[inline(never)]
fn doc_comment_is_carried(
    view: &SourceView,
    (tokens, refused): (&[LexedToken], &[(&'static str, BytePos)]),
    index: usize,
    source_len: usize,
) -> Result<(), NatDefinitionParseError> {
    let token = &tokens[index];
    if !matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "/--") {
        return Ok(());
    }
    let next = tokens.get(index + 1);
    // Bytes the table cannot read right after the doc are what follows it: the pin stops there
    // ("expected token", `/-- d -/ #guard_msgs …` without `#guard_msgs`'s module), not at the
    // token after them.
    if let Some(&(message, at)) = refused.iter().find(|(_, at)| {
        *at >= token.extent.end() && next.is_none_or(|next| *at < next.extent.start())
    }) {
        return Err(NatDefinitionParseError::Lexical {
            diagnostics: vec![ParseDiagnostic {
                message,
                at: view.to_original(at),
            }],
        });
    }
    // A carrier the file itself declares (`Init/Meta.lean`'s `macro … "declare_simp_like_tactic"`)
    // is an identifier under its imports' table: the partition is one pass over the whole file,
    // before any of its declarations, so it reads the word by its text.
    if next.is_some_and(|next| {
        carries_doc_comment(next)
            || matches!(&next.kind, TokenKind::Symbol(symbol)
                if PIN_DOC_CARRIERS.contains(&symbol.as_str()))
            || matches!(&next.kind, TokenKind::Ident(name)
                if PIN_DOC_CARRIERS.contains(&name.to_display_string().as_str()))
    }) {
        return Ok(());
    }
    Err(NatDefinitionParseError::OutsideSeedGrammar {
        at: next.map_or(BytePos(source_len), |next| {
            view.to_original(next.extent.start())
        }),
        expected: NatDefinitionExpectation::DefinitionKeyword,
    })
}

/// Every command keyword the pin accepts after a declaration's doc comment, as its parser lists
/// them when the doc is followed by anything else (measured 2026-10-07), with the attribute kinds
/// `scoped` and `local` that lead `syntax`, `notation` and `macro`.
const PIN_DOC_CARRIERS: &[&str] = &[
    "#guard_msgs",
    "abbrev",
    "add_decl_doc",
    "axiom",
    "binder_predicate",
    "builtin_cbv_simproc",
    "builtin_cbv_simproc_decl",
    "builtin_dsimproc",
    "builtin_dsimproc_decl",
    "builtin_grind_propagator",
    "builtin_initialize",
    "builtin_simproc",
    "builtin_simproc_decl",
    "cbv_simproc",
    "cbv_simproc_decl",
    "class",
    "coinductive",
    "declare_simp_like_tactic",
    "declare_syntax_cat",
    "def",
    "dsimproc",
    "dsimproc_decl",
    "elab",
    "elab_rules",
    "example",
    "grind_propagator",
    "inductive",
    "infix",
    "infixl",
    "infixr",
    "initialize",
    "instance",
    "local",
    "macro",
    "macro_rules",
    "notation",
    "opaque",
    "postfix",
    "prefix",
    "recommended_spelling",
    "register_error_explanation",
    "register_tactic_tag",
    "register_try?_tactic",
    "scoped",
    "simproc",
    "simproc_decl",
    "structure",
    "syntax",
    "tactic_extension",
    "theorem",
    "unif_hint",
];

/// Whether `token` can follow a declaration's doc comment: the declaration keywords and the
/// rest of `declModifiers` (attributes, then the modifiers), whose first slot the doc fills.
/// Whether a symbol opens (`Some(true)`) or closes (`Some(false)`) a bracket, for the
/// partition's nesting depth. The pin's tokens put brackets inside longer symbols: `#[`, `%[`,
/// `.(`, `-[`, `` `(tactic| ``, `wp⟦` open, and `]'` (`xs[i]'h`, `Init/GetElem.lean`) and
/// `+1]` close, so a symbol is read by the brackets it contains.
fn bracket(symbol: &str) -> Option<bool> {
    const OPEN: &[char] = &['(', '[', '{', '⟨', '⟦', '⦃'];
    const CLOSE: &[char] = &[')', ']', '}', '⟩', '⟧', '⦄'];
    match (symbol.contains(OPEN), symbol.contains(CLOSE)) {
        (true, false) => Some(true),
        (false, true) => Some(false),
        _ => None,
    }
}

fn carries_doc_comment(token: &LexedToken) -> bool {
    matches!(&token.kind, TokenKind::Symbol(symbol)
    if modifiers::is_modifier(symbol)
        || matches!(
            symbol.as_str(),
            "def" | "theorem" | "abbrev" | "opaque" | "axiom" | "example" | "instance"
                | "structure" | "class" | "inductive" | "@["
        ))
}

fn declaration(s: &str) -> bool {
    matches!(
        s,
        "def" | "theorem" | "example" | "instance" | "structure" | "class" | "inductive"
    ) || query(s)
}

fn query(s: &str) -> bool {
    matches!(
        s,
        "#check" | "#eval" | "#eval!" | "#guard" | "#synth" | "#reduce" | "#print"
    )
}

/// What follows the white space and comments that `source` starts with, doc comments among them.
/// `None` if a comment does not end.
pub fn after_trivia(mut source: &str) -> Option<&str> {
    loop {
        source = source.trim_ascii_start();
        if source.starts_with("--") {
            source = &source[source.find('\n')?..];
        } else if source.starts_with("/-") {
            let bytes = source.as_bytes();
            let (mut depth, mut at) = (1usize, 2usize);
            while depth > 0 {
                match bytes.get(at..at + 2)? {
                    b"/-" => (depth, at) = (depth + 1, at + 2),
                    b"-/" => (depth, at) = (depth - 1, at + 2),
                    _ => at += 1,
                }
            }
            source = &source[at..];
        } else {
            return Some(source);
        }
    }
}

/// Whether `source`, one command of a file, is seen to be a declaration by its first word. It may
/// be one where this says no.
pub fn starts_as_declaration(source: &[u8]) -> bool {
    std::str::from_utf8(source)
        .ok()
        .and_then(after_trivia)
        .is_some_and(|source| {
            let end = source
                .find(|c: char| !c.is_ascii_alphanumeric())
                .unwrap_or(source.len());
            matches!(
                &source[..end],
                "theorem" | "def" | "example" | "instance" | "abbrev" | "private" | "protected"
            )
        })
}

/// Recognize complete scope commands, including comments and escaped identifiers.
/// `open A in <command>` is recognized with its body; selective opens (`open A (x)`,
/// `hiding`, `renaming`) are never ignored.
pub fn parse(source: &[u8]) -> Result<Option<ScopeCommand>, DefinitionParseError> {
    let original = SourceText::from_utf8(source).map_err(NatDefinitionParseError::Source)?;
    let view = SourceView::of(&original);
    let tokens = match lex_for_scope(&view)? {
        ScopeLex::Clean(tokens) => tokens,
        ScopeLex::Refused {
            prefix,
            first_refusal,
        } => {
            return Ok(parse_wrapper_before_refusal(
                &view,
                &prefix,
                first_refusal,
                source.len(),
            ));
        }
    };
    let Some(first) = tokens.first() else {
        return Ok(Some(ScopeCommand::Trivia));
    };
    // A module doc, or a declaration's doc comment that `partition` split off after checking
    // what follows it, changes no environment and prints nothing.
    if tokens.len() == 1 && doc_comment(first) {
        return Ok(Some(ScopeCommand::Trivia));
    }
    if view.normalized().span_str(first.extent) == Some("recommended_spelling")
        || (matches!(&first.kind, TokenKind::Symbol(s) if s == "/--")
            && tokens.get(1).is_some_and(|token| {
                view.normalized().span_str(token.extent) == Some("recommended_spelling")
            }))
    {
        let parsed = crate::parse_source_command(source)?;
        if crate::extensions::is_active_command_macro(parsed.syntax()) {
            return Ok(None);
        }
        if let Syntax::Node { kind, args, .. } = parsed.syntax()
            && kind == &parser_kind(&["Command", "recommended_spelling"])
            && let [
                doc,
                Syntax::Atom { val: kw, .. },
                spelling,
                Syntax::Atom { val: for_kw, .. },
                notation,
                Syntax::Atom { val: in_kw, .. },
                Syntax::Atom { val: open, .. },
                decls,
                Syntax::Atom { val: close, .. },
            ] = args.as_slice()
            && kw == "recommended_spelling"
            && for_kw == "for"
            && in_kw == "in"
            && open == "["
            && close == "]"
            && spelling.kind() == Some(&Name::from_components(["str"]))
            && notation.kind() == Some(&Name::from_components(["str"]))
            && let Syntax::Node {
                kind: doc_kind,
                args: doc_args,
                ..
            } = doc
            && doc_kind == &Name::from_components(["null"])
            && (doc_args.is_empty()
                || matches!(
                    doc_args.as_slice(),
                    [comment] if comment.kind() == Some(&parser_kind(&["Command", "docComment"]))
                ))
            && let Syntax::Node {
                kind: decls_kind,
                args: decl_items,
                ..
            } = decls
            && decls_kind == &Name::from_components(["null"])
        {
            let mut names = Vec::new();
            let mut valid = !decl_items.is_empty();
            for (index, item) in decl_items.iter().enumerate() {
                if index % 2 == 1 {
                    if !matches!(item, Syntax::Atom { val, .. } if val == ",") {
                        valid = false;
                        break;
                    }
                } else if let Syntax::Ident { val, .. } = item {
                    names.push(val.clone());
                } else {
                    valid = false;
                    break;
                }
            }
            if valid && !names.is_empty() {
                return Ok(Some(ScopeCommand::RecommendedSpelling(names)));
            }
        }
        return Ok(None);
    }
    let TokenKind::Symbol(keyword) = &first.kind else {
        return Ok(None);
    };
    if keyword == "/--"
        && tokens
            .get(1)
            .is_some_and(|token| view.normalized().span_str(token.extent) == Some("add_decl_doc"))
    {
        // Use the active generated production, including its complete doc and
        // identifier syntax. A macro replacing this command must remain on the
        // ordinary expansion path, not acquire builtin control semantics.
        let parsed = crate::parse_source_command(source)?;
        if crate::extensions::is_active_command_macro(parsed.syntax()) {
            return Ok(None);
        }
        if let Syntax::Node { kind, args, .. } = parsed.syntax()
            && kind == &parser_kind(&["Command", "addDocString"])
            && let [
                doc,
                Syntax::Atom { val: keyword, .. },
                Syntax::Ident { val, .. },
            ] = args.as_slice()
            && doc.kind() == Some(&parser_kind(&["Command", "docComment"]))
            && keyword == "add_decl_doc"
        {
            return Ok(Some(ScopeCommand::AddDeclDoc(val.clone())));
        }
        return Ok(None);
    }
    if keyword == "#exit" && tokens.len() == 1 {
        return Ok(Some(ScopeCommand::Exit));
    }
    if keyword == "init_quot" {
        // Consult the generated command parser even for this one-token form:
        // trailing input and an entered grammar's different production must
        // never acquire the builtin command's declaration authority.
        let parsed = crate::parse_source_command(source)?;
        if crate::extensions::is_active_command_macro(parsed.syntax()) {
            return Ok(None);
        }
        return Ok(matches!(parsed.syntax(), Syntax::Node { kind, args, .. }
            if *kind == parser_kind(&["Command", "init_quot"])
                && matches!(args.as_slice(), [Syntax::Atom { val, .. }] if val == "init_quot"))
        .then_some(ScopeCommand::InitQuot));
    }
    if matches!(keyword.as_str(), "public" | "noncomputable" | "meta" | "@[")
        && let Some(section) = trees::modified_section(&view, &tokens)
    {
        return Ok(Some(section));
    }
    if let Some(command) = generic_in(&view, &tokens, keyword, source.len()) {
        return Ok(Some(command));
    }
    if keyword == "grind_pattern"
        || (matches!(keyword.as_str(), "local" | "scoped")
            && matches!(tokens.get(1).map(|token| &token.kind),
                Some(TokenKind::Symbol(command)) if command == "grind_pattern"))
    {
        // Preserve the active production's complete term trees. A command
        // macro must remain on the ordinary expansion path.
        let parsed = crate::parse_source_command(source)?;
        if crate::extensions::is_active_command_macro(parsed.syntax()) {
            return Ok(None);
        }
        return Ok(
            (parsed.syntax().kind() == Some(&parser_kind(&["Command", "grindPattern"])))
                .then(|| ScopeCommand::GrindPattern(parsed.syntax().clone())),
        );
    }
    if keyword == "variable" {
        return variables::parse(&view, &tokens).map(|syntax| Some(ScopeCommand::Variable(syntax)));
    }
    if keyword == "omit"
        && tokens
            .iter()
            .any(|token| matches!(&token.kind, TokenKind::Symbol(s) if s == "["))
    {
        let parsed = crate::parse_source_command(source)?;
        if crate::extensions::is_active_command_macro(parsed.syntax()) {
            return Ok(None);
        }
        return Ok(
            (parsed.syntax().kind() == Some(&parser_kind(&["Command", "omit"])))
                .then(|| ScopeCommand::OmitBinders(parsed.syntax().clone())),
        );
    }
    if keyword == "attribute" {
        if let Some(attribute) = attributes::parse_constructor_elims(&view, &tokens)? {
            return Ok(Some(ScopeCommand::ConstructorElims(attribute)));
        }
        if let Some(attribute) = attributes::parse_symm(&view, &tokens)? {
            return Ok(Some(ScopeCommand::Symm(attribute)));
        }
        if let Some(attribute) = attributes::parse_grind(&view, &tokens)? {
            return Ok(Some(ScopeCommand::Grind(attribute)));
        }
        if let Some(attribute) = attributes::parse_ext(&view, &tokens)? {
            return Ok(Some(ScopeCommand::Ext(attribute)));
        }
        if let Some(attribute) = attributes::parse_eliminator(&view, &tokens)? {
            return Ok(Some(ScopeCommand::CustomEliminator(attribute)));
        }
        if let Some(attribute) = attributes::parse_executable(&view, &tokens)? {
            return Ok(Some(ScopeCommand::Executable(attribute)));
        }
        if let Some(attribute) = instances::parse(&view, &tokens)? {
            return Ok(Some(ScopeCommand::Instance(attribute)));
        }
        if let Some(attribute) = reducibility::parse(&view, &tokens)? {
            return Ok(Some(ScopeCommand::Reducibility(attribute)));
        }
        return attributes::parse(source).map(|attribute| attribute.map(ScopeCommand::Simp));
    }
    if keyword == "set_option" {
        return set_option(&view, &tokens, source.len()).map(Some);
    }
    let guarded = |index: usize| {
        matches!(tokens.get(index).map(|t| &t.kind),
            Some(TokenKind::Symbol(symbol)) if symbol == "#guard_msgs")
    };
    if keyword == "#guard_msgs" || (keyword == "/--" && guarded(1)) {
        return guard_msgs(&view, &tokens, source.len()).map(Some);
    }
    if keyword == "export" {
        return export(&view, &tokens, source.len()).map(Some);
    }
    if keyword == "open"
        && matches!(tokens.get(2).map(|t| &t.kind), Some(TokenKind::Symbol(s)) if matches!(s.as_str(), "renaming" | "hiding"))
    {
        return opening::parse(source);
    }
    // `open Ns (a b …)`: the same shape as `export`'s.
    if keyword == "open"
        && matches!(tokens.get(2).map(|t| &t.kind), Some(TokenKind::Symbol(s)) if s == "(")
    {
        return export(&view, &tokens, source.len()).map(|command| match command {
            ScopeCommand::Export { namespace, names } => {
                Some(ScopeCommand::OpenExplicit { namespace, names })
            }
            other => Some(other),
        });
    }
    if !control(keyword) {
        return Ok(None);
    }
    let bad = |index: usize| NatDefinitionParseError::OutsideSeedGrammar {
        at: tokens.get(index).map_or(BytePos(source.len()), |t| {
            view.to_original(t.extent.start())
        }),
        expected: NatDefinitionExpectation::EndOfCommand,
    };
    let scoped = keyword == "open"
        && tokens.get(1).is_some_and(
            |token| matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "scoped"),
        );
    let leaves = Leaves::build(view.normalized(), &tokens)?;
    let mut names = Vec::new();
    for (index, token) in tokens.iter().enumerate().skip(if scoped { 2 } else { 1 }) {
        let TokenKind::Ident(name) = &token.kind else {
            // `open A B in <command>`: everything after `in` is one more command.
            if keyword == "open"
                && !names.is_empty()
                && matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "in")
            {
                let Some(body) = tokens.get(index + 1) else {
                    return Err(bad(index + 1));
                };
                return Ok(Some(ScopeCommand::OpenIn {
                    names,
                    scoped,
                    body: view.to_original(body.extent.start()).0,
                }));
            }
            return Err(bad(index));
        };
        // Module.commandParser saves the command start; these identifier
        // lists all use checkColGt. Bracketed explicit opens were handled
        // separately above and do not inherit this list's column restriction.
        if !leaves.starts_right_of(view.normalized(), index, 0) {
            return Err(bad(index));
        }
        names.push(name.clone());
    }
    let command = match keyword.as_str() {
        "namespace" if names.len() == 1 => ScopeCommand::Namespace(names.remove(0)),
        "section" if names.len() <= 1 => ScopeCommand::Section(names.pop()),
        "end" if names.len() <= 1 => ScopeCommand::End(names.pop()),
        "open" if !names.is_empty() && scoped => ScopeCommand::OpenScoped(names),
        "open" if !names.is_empty() => ScopeCommand::Open(names),
        "include" if !names.is_empty() => ScopeCommand::Include(names),
        "omit" if !names.is_empty() => ScopeCommand::Omit(names),
        "universe" if !names.is_empty() && names.iter().all(|n| n.parent().is_anonymous()) => {
            ScopeCommand::Universe(names)
        }
        _ => return Err(bad(1)),
    };
    Ok(Some(command))
}

/// `<head> in <body>` for the heads [`ScopeCommand::In`] covers: the first `in` outside brackets,
/// with a command after it. `open Ns in …` and `set_option … in …` keep their own forms.
fn generic_in(
    view: &SourceView,
    tokens: &[LexedToken],
    keyword: &str,
    end: usize,
) -> Option<ScopeCommand> {
    generic_in_with_refusal(view, tokens, keyword, end, None)
}

fn generic_in_with_refusal(
    view: &SourceView,
    tokens: &[LexedToken],
    keyword: &str,
    end: usize,
    first_refusal: Option<BytePos>,
) -> Option<ScopeCommand> {
    let explicit_open = keyword == "open"
        && matches!(tokens.get(2).map(|t| &t.kind), Some(TokenKind::Symbol(s)) if matches!(s.as_str(), "(" | "renaming" | "hiding"));
    // A global `attribute [a] x in …` is not one: the pin refuses it ("Despite the `in`, the
    // attribute … is added globally"). A `local` one scopes to the body. Instance
    // erasure is state-only as well: the pin applies eraseAttr without adding a
    // global attribute (Lean/Elab/Declaration.lean and Linter/GlobalAttributeIn.lean).
    let local_attribute = keyword == "attribute"
        && matches!(tokens.get(2).map(|t| &t.kind), Some(TokenKind::Symbol(s)) if s == "local");
    let attribute_erasure = keyword == "attribute"
        && matches!(tokens.get(1).map(|t| &t.kind), Some(TokenKind::Symbol(s)) if s == "[")
        && matches!(tokens.get(2).map(|t| &t.kind), Some(TokenKind::Symbol(s)) if s == "-")
        && tokens.get(3).is_some_and(|token| {
            matches!(
                view.normalized().span_str(token.extent),
                Some("instance" | "simp")
            )
        });
    if !matches!(keyword, "variable" | "universe" | "include" | "omit")
        && !explicit_open
        && !local_attribute
        && !attribute_erasure
    {
        return None;
    }
    let mut depth = 0usize;
    for (index, token) in tokens.iter().enumerate().skip(1) {
        let TokenKind::Symbol(symbol) = &token.kind else {
            continue;
        };
        match crate::canonical_bracket(symbol.as_str()) {
            "(" | "[" | "{" | ".{" | "⦃" | "⟨" | "@[" => depth += 1,
            ")" | "]" | "}" | "⦄" | "⟩" => depth = depth.saturating_sub(1),
            "in" if depth == 0 => {
                let body = body_start_after(view, tokens, index, first_refusal, end)?;
                let head = view.to_original(token.extent.start()).0;
                return (head < body && body < end).then_some(ScopeCommand::In { head, body });
            }
            _ => {}
        }
    }
    None
}

/// If a command contains a lexical refusal, still unwrap a temporary wrapper
/// (`open ... in`, `set_option ... in`, `#guard_msgs ... in`, or `generic_in`)
/// whose header before `in` lexed cleanly so the body reaches the authoritative
/// generated parser; defer everything else to `parse_source_command`.
fn parse_wrapper_before_refusal(
    view: &SourceView,
    prefix: &[LexedToken],
    first_refusal: BytePos,
    source_len: usize,
) -> Option<ScopeCommand> {
    let TokenKind::Symbol(keyword) = &prefix.first()?.kind else {
        return None;
    };
    if let Some(command) =
        generic_in_with_refusal(view, prefix, keyword, source_len, Some(first_refusal))
    {
        return Some(command);
    }
    if keyword == "set_option"
        && matches!(
            prefix.get(3).map(|t| &t.kind),
            Some(TokenKind::Symbol(s)) if s == "in"
        )
    {
        return set_option_with_refusal(view, prefix, source_len, Some(first_refusal)).ok();
    }
    let guarded = |index: usize| {
        matches!(
            prefix.get(index).map(|t| &t.kind),
            Some(TokenKind::Symbol(symbol)) if symbol == "#guard_msgs"
        )
    };
    if keyword == "#guard_msgs" || (keyword == "/--" && guarded(1)) {
        return guard_msgs_with_refusal(view, prefix, source_len, Some(first_refusal)).ok();
    }
    if keyword == "open" {
        let scoped = prefix.get(1).is_some_and(
            |token| matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "scoped"),
        );
        let leaves = Leaves::build(view.normalized(), prefix).ok()?;
        let mut names = Vec::new();
        for (index, token) in prefix.iter().enumerate().skip(if scoped { 2 } else { 1 }) {
            let TokenKind::Ident(name) = &token.kind else {
                if !names.is_empty()
                    && matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "in")
                {
                    let body =
                        body_start_after(view, prefix, index, Some(first_refusal), source_len)?;
                    return Some(ScopeCommand::OpenIn {
                        names,
                        scoped,
                        body,
                    });
                }
                return None;
            };
            if !leaves.starts_right_of(view.normalized(), index, 0) {
                return None;
            }
            names.push(name.clone());
        }
    }
    None
}

/// The body boundary of a temporary command scope. This query reads only an
/// actual `open`/`set_option`/`#guard_msgs` header containing `in`; other heads
/// may be unfinished and are never sent through their scope/declaration parser.
pub fn wrapper_body(source: &[u8]) -> Result<Option<usize>, DefinitionParseError> {
    let original = SourceText::from_utf8(source).map_err(NatDefinitionParseError::Source)?;
    let view = SourceView::of(&original);
    let tokens = match lex_for_scope(&view)? {
        ScopeLex::Clean(tokens) => tokens,
        ScopeLex::Refused { prefix, .. } => prefix,
    };
    let symbol = |index: usize, expected: &str| {
        matches!(tokens.get(index).map(|token| &token.kind),
            Some(TokenKind::Symbol(symbol)) if symbol == expected)
    };
    if !(symbol(0, "open")
        || symbol(0, "set_option")
        || symbol(0, "#guard_msgs")
        || (symbol(0, "/--") && symbol(1, "#guard_msgs")))
        || !tokens
            .iter()
            .any(|token| matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "in"))
    {
        return Ok(None);
    }
    Ok(match parse(source)? {
        Some(
            ScopeCommand::OpenIn { body, .. }
            | ScopeCommand::SetOptionIn { body, .. }
            | ScopeCommand::In { body, .. }
            | ScopeCommand::GuardMsgs { body, .. },
        ) => Some(body),
        _ => None,
    })
}

/// `set_option`'s operands, as the pin's `«set_option»` reads them: an identifier, then
/// `optionValue` (`nonReservedSymbol "true" <|> nonReservedSymbol "false" <|> strLit <|> numLit`,
/// vendored `src/Lean/Parser/Command.lean`), then the end of the command or `in` and one more
/// command. A numeral is read in its own radix and refused past `u64`, the width of the
/// `DataValue` it becomes. A string is read only without escapes or gaps, so nothing here decodes
/// one differently from the pin; one with a backslash is refused.
/// `"export " ident " (" ident+ ")"`: exactly a namespace and a parenthesized list of names.
fn export(
    view: &SourceView,
    tokens: &[LexedToken],
    source_len: usize,
) -> Result<ScopeCommand, DefinitionParseError> {
    let bad = |index: usize| NatDefinitionParseError::OutsideSeedGrammar {
        at: tokens
            .get(index)
            .map_or(BytePos(source_len), |t| view.to_original(t.extent.start())),
        expected: NatDefinitionExpectation::EndOfCommand,
    };
    let symbol = |index: usize, text: &str| matches!(tokens.get(index).map(|t| &t.kind), Some(TokenKind::Symbol(s)) if s == text);
    let Some(TokenKind::Ident(namespace)) = tokens.get(1).map(|t| &t.kind) else {
        return Err(bad(1));
    };
    if !symbol(2, "(") {
        return Err(bad(2));
    }
    let mut names = Vec::new();
    let mut at = 3;
    while let Some(TokenKind::Ident(name)) = tokens.get(at).map(|t| &t.kind) {
        names.push(name.clone());
        at += 1;
    }
    if names.is_empty() || !symbol(at, ")") || at + 1 != tokens.len() {
        return Err(bad(at));
    }
    Ok(ScopeCommand::Export {
        namespace: namespace.clone(),
        names,
    })
}

fn set_option(
    view: &SourceView,
    tokens: &[LexedToken],
    source_len: usize,
) -> Result<ScopeCommand, DefinitionParseError> {
    set_option_with_refusal(view, tokens, source_len, None)
}

fn set_option_with_refusal(
    view: &SourceView,
    tokens: &[LexedToken],
    source_len: usize,
    first_refusal: Option<BytePos>,
) -> Result<ScopeCommand, DefinitionParseError> {
    use fln_core::options::DataValue;
    let bad = |index: usize| NatDefinitionParseError::OutsideSeedGrammar {
        at: tokens
            .get(index)
            .map_or(BytePos(source_len), |t| view.to_original(t.extent.start())),
        expected: NatDefinitionExpectation::EndOfCommand,
    };
    let Some(TokenKind::Ident(name)) = tokens.get(1).map(|token| &token.kind) else {
        return Err(bad(1));
    };
    let Some(operand) = tokens.get(2) else {
        return Err(bad(2));
    };
    let text = view
        .normalized()
        .as_str()
        .get(operand.extent.start().0..operand.extent.end().0)
        .ok_or_else(|| bad(2))?;
    let value = match &operand.kind {
        TokenKind::Ident(word) if *word == Name::from_components(["true"]) => {
            DataValue::OfBool(true)
        }
        TokenKind::Ident(word) if *word == Name::from_components(["false"]) => {
            DataValue::OfBool(false)
        }
        TokenKind::Literal(LiteralKind::Nat) => {
            let (digits, radix) = match text.get(..2) {
                Some("0x" | "0X") => (&text[2..], 16),
                Some("0b" | "0B") => (&text[2..], 2),
                Some("0o" | "0O") => (&text[2..], 8),
                _ => (text, 10),
            };
            DataValue::OfNat(u64::from_str_radix(digits, radix).map_err(|_| bad(2))?)
        }
        TokenKind::Literal(LiteralKind::Str) => {
            DataValue::OfString(fln_syntax::literal::decode_string(text).ok_or_else(|| bad(2))?)
        }
        _ => return Err(bad(2)),
    };
    match tokens.get(3) {
        None => Ok(ScopeCommand::SetOption {
            name: name.clone(),
            value,
        }),
        Some(token) if matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "in") => {
            let body = body_start_after(view, tokens, 3, first_refusal, source_len)
                .ok_or_else(|| bad(4))?;
            Ok(ScopeCommand::SetOptionIn {
                name: name.clone(),
                value,
                body,
            })
        }
        Some(_) => Err(bad(3)),
    }
}

/// `[docComment] #guard_msgs [spec] in <command>`, as the pin's `guardMsgsCmd` reads it. The
/// expected text is the pin's: `getDocStringText` takes the doc between `/--` and `-/`, and
/// `elabGuardMsgs` trims it (`trimAscii`) and removes trailing-whitespace markers
/// (`removeTrailingWhitespaceMarker`, `⏎` before a line break). A spec is only skipped to its
/// closing parenthesis and reported, never interpreted here.
fn guard_msgs(
    view: &SourceView,
    tokens: &[LexedToken],
    source_len: usize,
) -> Result<ScopeCommand, DefinitionParseError> {
    guard_msgs_with_refusal(view, tokens, source_len, None)
}

fn guard_msgs_with_refusal(
    view: &SourceView,
    tokens: &[LexedToken],
    source_len: usize,
    first_refusal: Option<BytePos>,
) -> Result<ScopeCommand, DefinitionParseError> {
    let bad = |index: usize| NatDefinitionParseError::OutsideSeedGrammar {
        at: tokens
            .get(index)
            .map_or(BytePos(source_len), |t| view.to_original(t.extent.start())),
        expected: NatDefinitionExpectation::EndOfCommand,
    };
    let symbol = |index: usize, text: &str| {
        matches!(tokens.get(index).map(|t| &t.kind),
            Some(TokenKind::Symbol(symbol)) if symbol == text)
    };
    let (expected, mut index) = if symbol(0, "/--") {
        let doc = view
            .normalized()
            .as_str()
            .get(tokens[0].extent.start().0..tokens[0].extent.end().0)
            .and_then(|text| text.strip_prefix("/--"))
            .and_then(|text| text.strip_suffix("-/"))
            .ok_or_else(|| bad(0))?;
        let expected = doc
            .trim_matches(|c: char| c.is_ascii_whitespace())
            .replace("⏎\n", "\n");
        (expected, 1)
    } else {
        (String::new(), 0)
    };
    if !symbol(index, "#guard_msgs") {
        return Err(bad(index));
    }
    index += 1;
    let specified = symbol(index, "(");
    if specified {
        let mut depth = 0_usize;
        loop {
            let Some(TokenKind::Symbol(text)) = tokens.get(index).map(|t| &t.kind) else {
                if tokens.get(index).is_none() {
                    return Err(bad(index));
                }
                index += 1;
                continue;
            };
            match bracket(text) {
                Some(true) => depth += 1,
                Some(false) => depth = depth.saturating_sub(1),
                None => {}
            }
            index += 1;
            if depth == 0 {
                break;
            }
        }
    }
    if !symbol(index, "in") {
        return Err(bad(index));
    }
    let body = body_start_after(view, tokens, index, first_refusal, source_len)
        .ok_or_else(|| bad(index + 1))?;
    Ok(ScopeCommand::GuardMsgs {
        expected,
        specified,
        body,
    })
}

/// Partition both scope commands and declarations, preserving every source byte.
/// Delimiters protect nested terms and explicit universe argument lists; comments
/// and strings are lexer events, not text searched for command-looking words.
/// Scope directives must start a source line. Within a declaration they must
/// also leave its layout block; `end` is still a valid local name in a proof.
/// A token the table lacks ends only the command holding it ([`partition_tokens`]).
pub fn partition(source: &[u8]) -> Result<Vec<(BytePos, &[u8])>, DefinitionParseError> {
    crate::extensions::partition_with_history(source, || {
        partition_commands(source, &mut false, Broken::Refused)
    })
}

/// [`partition`], where a command that is not finished does not cost the others: it has what
/// seems to belong to it, which can be too much or too little. [`crate::CommandReader`] tells
/// where it ends once it did not parse.
pub fn partition_broken(source: &[u8]) -> Result<Vec<(BytePos, &[u8])>, DefinitionParseError> {
    partition(source).or_else(|_| partition_commands(source, &mut false, Broken::Kept))
}

/// What the partition does with a command that runs on past those after it: a comment or string
/// with no end, a `mutual` block without its `end`, a doc comment with nothing to document.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Broken {
    /// Refuse the whole text for it.
    Refused,
    Kept,
}

/// Whether the partitioner encountered a query or message guard, including
/// inside command wrappers. This only selects a frontend. The chosen grammar
/// must still parse and check the complete command stream.
pub fn has_query(source: &[u8]) -> Result<bool, DefinitionParseError> {
    if !source.contains(&b'#') {
        return Ok(false);
    }
    let mut found = false;
    partition_commands(source, &mut found, Broken::Refused)?;
    Ok(found)
}

fn partition_commands<'a>(
    source: &'a [u8],
    has_query: &mut bool,
    broken: Broken,
) -> Result<Vec<(BytePos, &'a [u8])>, DefinitionParseError> {
    let original = SourceText::from_utf8(source).map_err(NatDefinitionParseError::Source)?;
    let view = SourceView::of(&original);
    let (initial_tokens, initial_refused) =
        partition_tokens_with_heads(&view, &PartitionCommandHeads::new(), broken)?;
    let source_heads = match partition_source_command_heads(&view, &initial_tokens) {
        Err(_) if broken == Broken::Kept => PartitionCommandHeads::new(),
        heads => heads?,
    };
    let (tokens, refused) = if source_heads.is_empty() {
        (initial_tokens, initial_refused)
    } else {
        partition_tokens_with_heads(&view, &source_heads, broken)?
    };
    let mut starts = Vec::new();
    let mut depth = 0_usize;
    let source_view = view.normalized();
    let column = |token: &LexedToken| {
        let start = token.extent.start();
        start.0
            - source_view
                .line_start(source_view.line_of(start))
                .expect("token line")
                .0
    };
    let mut declaration_column = None;
    // Wrappers keep the column of their first command token. An inline custom
    // operand must measure later indentation from the wrapper, not its own word.
    let mut command_column = None;
    let mut attribute_prefix = false;
    // The column of the attribute or modifier that opened the current declaration, so its
    // body's layout block is measured from the command's first token, not its keyword.
    let mut prefix_column = None;
    // `open A in <command>` is one command: after an `open`'s `in`, the next command that
    // starts belongs to it. `set_option o v in <command>` is the same `in`.
    let mut current_open = false;
    let mut open_in = false;
    let mut mutual_until = 0;
    let mut exit_end = None;
    // A custom command can consume another command, such as "pass_command def".
    // Its operand belongs to it through the same line and indented continuations.
    let mut custom_command = false;
    for (index, token) in tokens.iter().enumerate() {
        if index < mutual_until {
            continue;
        }
        if let TokenKind::Symbol(symbol) = &token.kind {
            let begins_line = index == 0
                || source_view.line_of(token.extent.start())
                    > source_view.line_of(tokens[index - 1].extent.end());
            // A declaration doc may be indented farther than its declaration
            // (as in Init.Prelude's Macro.resolveNamespace). The following
            // declaration exits the previous layout block and owns the doc.
            let command_line = begins_line
                && declaration_column.is_none_or(|base| {
                    column(token) <= base
                        || (symbol == "/--"
                            && tokens.get(index + 1).is_some_and(|next| {
                                carries_doc_comment(next) && column(next) <= base
                            }))
                });
            if depth == 0 && custom_command && !command_line {
                match bracket(symbol) {
                    Some(true) => depth = depth.saturating_add(1),
                    Some(false) => depth = depth.saturating_sub(1),
                    None => {}
                }
                continue;
            }
            if depth == 0 && command_line {
                custom_command = false;
            }
            if depth == 0 && symbol == "mutual" {
                // A mutual group is one admission unit. In particular its end
                // cannot close the surrounding namespace or section, and no
                // member may be published before the entire group is checked.
                if !open_in {
                    starts.push(view.to_original(token.extent.start()).0);
                    command_column = Some(column(token));
                }
                open_in = false;
                current_open = false;
                match mutual::block_end(&view, &tokens, index) {
                    Err(_) if broken == Broken::Kept => {}
                    end => mutual_until = end? + 1,
                }
                declaration_column = None;
                attribute_prefix = false;
                continue;
            }
            // `#exit` is a terminal command: the pin's frontend parses nothing after it
            // (`Parser.isTerminalCommand`), so it is the last command, ending at its token.
            if depth == 0 && command_line && !open_in && symbol == "#exit" {
                starts.push(view.to_original(token.extent.start()).0);
                exit_end = Some(view.to_original(token.extent.end()).0);
                break;
            }
            // A module doc (`moduleDoc`) is its own command. A declaration's doc comment
            // (`declModifiers`' first slot) leads its declaration's command, as an attribute
            // does, and only before what can carry it, as at the pin, which refuses
            // `/-- d -/ #eval e` at the `#eval`.
            if depth == 0 && command_line && !open_in && doc_comment(token) {
                if broken == Broken::Refused {
                    doc_comment_is_carried(&view, (&tokens, &refused), index, source.len())?;
                }
                starts.push(view.to_original(token.extent.start()).0);
                command_column = Some(column(token));
                current_open = false;
                declaration_column = None;
                attribute_prefix = false;
                prefix_column = None;
                // The command after a declaration's doc continues the doc's command, whether
                // this grammar parses it or not.
                if symbol == "/--" {
                    attribute_prefix = true;
                    prefix_column = Some(column(token));
                }
                continue;
            }
            // `deriving instance … for …` is a command; `deriving C` alone is a declaration's
            // clause and stays with it.
            let deriving_command = symbol == "deriving"
                && matches!(tokens.get(index + 1).map(|t| &t.kind),
                    Some(TokenKind::Symbol(next)) if next == "instance");
            // Census entries also include hand-written query heads such as
            // "#reduce" and "#guard". Keep their existing declaration boundaries
            // and the built-in wrappers' explicit "in" handling.
            let custom_head = !declaration(symbol)
                && !control(symbol)
                && symbol != "#guard_msgs"
                && (crate::extensions::is_partition_command_keyword(symbol)
                    || source_heads
                        .get(symbol)
                        .is_some_and(|after| token.extent.start() >= *after));
            let scope_start =
                (control(symbol) || line_command(symbol) || deriving_command || custom_head)
                    && command_line;
            // Attributes and declaration modifiers (`private`, `protected`, `noncomputable`,
            // …) precede the declaration keyword in one command (`declModifiers`).
            // `local` and `scoped` (`attrKind`) lead `instance`, `notation`, `syntax`, … the same way.
            let prefix = symbol == "@["
                || modifiers::is_modifier(symbol)
                || (command_line || attribute_prefix) && (symbol == "local" || symbol == "scoped");
            let inline_start = prefix && command_line;
            // `class inductive` and `class abbrev` are one declaration keyword at the pin.
            let after_class = index > 0
                && matches!(&tokens[index - 1].kind, TokenKind::Symbol(previous) if previous == "class");
            // `deriving instance …` is one command: its `instance` starts none.
            let after_deriving = index > 0
                && matches!(&tokens[index - 1].kind, TokenKind::Symbol(previous) if previous == "deriving");
            // A command keyword after the prefix is its command's (`@[inherit_doc f]` then
            // `infixr:100 …` on the next line).
            let continues_prefix = (attribute_prefix
                && (declaration(symbol)
                    || prefix
                    || line_command(symbol)
                    || custom_head
                    || symbol == "section"))
                || (after_class && declaration(symbol));
            if depth == 0 && current_open && symbol == "in" {
                open_in = true;
                current_open = false;
                continue;
            }
            if depth == 0
                && !after_deriving
                && (scope_start
                    || declaration(symbol)
                    || inline_start
                    || continues_prefix
                    || (custom_head && open_in))
            {
                *has_query |= query(symbol) || symbol == "#guard_msgs";
                if !continues_prefix {
                    if !open_in {
                        starts.push(view.to_original(token.extent.start()).0);
                        command_column = Some(column(token));
                    }
                    open_in = false;
                    // `Command.in` (`cmd " in " cmd`): after these, a top-level `in` takes
                    // the next command into this one.
                    current_open = scope_start
                        && matches!(
                            symbol.as_str(),
                            "open"
                                | "set_option"
                                | "attribute"
                                | "variable"
                                | "omit"
                                | "include"
                                | "universe"
                        );
                    prefix_column = inline_start.then(|| column(token));
                }
                attribute_prefix = inline_start
                    || (continues_prefix
                        && !declaration(symbol)
                        && !line_command(symbol)
                        && !custom_head
                        && symbol != "section");
                // `[doc] #guard_msgs … in <command>`: the guarded command belongs to it, whether
                // the guard starts its command or continues its doc comment's.
                if symbol == "#guard_msgs" {
                    current_open = true;
                }
                custom_command = custom_head;
                declaration_column = (declaration(symbol)
                    || custom_head
                    || matches!(symbol.as_str(), "syntax" | "macro" | "macro_rules"))
                .then(|| {
                    let base = prefix_column.map_or(column(token), |base| base.min(column(token)));
                    if custom_head {
                        command_column.map_or(base, |outer| outer.min(base))
                    } else {
                        base
                    }
                });
            } else if depth == 0 && attribute_prefix {
                // Any other keyword ends the prefix: it carries the prefix (`abbrev`, `opaque`,
                // `axiom`, …) and belongs to its command, and the next declaration starts anew.
                attribute_prefix = false;
            }
            match bracket(symbol) {
                Some(true) => depth = depth.saturating_add(1),
                Some(false) => depth = depth.saturating_sub(1),
                None => {}
            }
        }
    }
    // Trivia before the first start belongs to its command. A token before it is a command of
    // its own that this layer does not recognise (`grind_annotated "…"` right after a header),
    // which is refused where it is parsed, not merged into the command after it.
    let first_token = tokens
        .first()
        .map(|token| view.to_original(token.extent.start()).0);
    if starts
        .first()
        .is_some_and(|&first| first_token.is_some_and(|token| token < first))
    {
        starts.insert(0, 0);
    }
    let mut output = Vec::new();
    let mut start = 0;
    for next in starts.into_iter().skip(1) {
        // A standalone command keeps its indentation. Starting its slice at
        // the keyword resets that keyword to column zero and can turn an
        // aligned, invalid tactic body into a valid indented one.
        let line_start = source[..next]
            .iter()
            .rposition(|byte| matches!(byte, b'\n' | b'\r'))
            .map_or(0, |newline| newline + 1);
        let next = if source[line_start..next]
            .iter()
            .all(|byte| matches!(byte, b' ' | b'\t'))
        {
            line_start
        } else {
            next
        };
        output.push((BytePos(start), &source[start..next]));
        start = next;
    }
    output.push((
        BytePos(start),
        &source[start..exit_end.unwrap_or(source.len())],
    ));
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn query_routing_follows_command_boundaries() {
        for source in [
            "-- #check hidden\ndef text := \"#eval hidden\"\n",
            "def «#check» := 1 /- #print hidden -/\n",
            "macro \"test\" : command => `(#check Nat)\n",
            "#exit\n#check hidden\n",
        ] {
            assert!(!has_query(source.as_bytes()).unwrap(), "{source}");
        }
        for source in [
            "def a := 1 #check a",
            "set_option pp.all true in\n#check Nat",
            "/-- info: 2 -/\n#guard_msgs in #eval 2",
            "#guard_msgs in def silent := 1",
            "open Nat in #print Nat.add",
        ] {
            assert!(has_query(source.as_bytes()).unwrap(), "{source}");
        }
    }

    #[test]
    fn add_decl_doc_uses_the_generated_command_and_preserves_original_bytes() {
        let source =
            "/-- Existing declaration documentation. -/\r\nadd_decl_doc Ns.«odd target»\r\n";
        let parsed = crate::parse_source_command(source.as_bytes()).unwrap();
        assert_eq!(
            parsed.syntax().kind(),
            Some(&parser_kind(&["Command", "addDocString"]))
        );
        assert_eq!(parsed.reconstruct_original(), source.as_bytes());
        assert_eq!(
            parse(source.as_bytes()).unwrap(),
            Some(ScopeCommand::AddDeclDoc(Name::from_components([
                "Ns",
                "odd target"
            ])))
        );
        let commands = partition(source.as_bytes()).unwrap();
        assert_eq!(commands.len(), 1);
        assert_eq!(commands[0].1, source.as_bytes());
    }

    #[test]
    fn add_decl_doc_does_not_admit_malformed_commands() {
        for source in [
            "add_decl_doc Quot",
            "/-- Doc. -/ add_decl_doc",
            "/-- Doc. -/ add_decl_doc Quot extra",
            "/-- Doc. -/ add_decl_doc Quot := Quot",
            "/-- Doc. -/ add_decl_doc _",
        ] {
            assert!(
                !matches!(
                    parse(source.as_bytes()),
                    Ok(Some(ScopeCommand::AddDeclDoc(_)))
                ),
                "{source}"
            );
        }
    }

    #[test]
    fn syntax_deprecations_are_independent_commands_after_macros() {
        let source = br#"macro (name := old) "oldVal" : term => `(42)
deprecated_syntax old
  "use 42" (since := "v1")
deprecated_syntax old
#check oldVal
"#;
        let commands = partition(source).unwrap();
        assert_eq!(commands.len(), 4, "{commands:?}");
        for (_, command) in &commands[1..3] {
            let parsed = crate::parse_source_command(command).unwrap();
            assert_eq!(
                parsed.syntax().kind(),
                Some(&Name::from_components([
                    "Lean",
                    "Parser",
                    "Command",
                    "deprecatedSyntax"
                ])),
            );
        }
    }

    #[test]
    fn source_command_headers_partition_their_later_invocations() {
        let source = r###"macro "generated " n:ident " := " v:term : command =>
  `(def $n:ident : Nat := $v)
generated answer := 4
syntax "forward " command : command
macro_rules
  | `(forward $cmd:command) => pure cmd
forward def forwarded : Nat := 5
theorem checked : forwarded = 5 := rfl
"###;
        let commands = partition(source.as_bytes()).unwrap();
        let heads: Vec<_> = commands
            .iter()
            .map(|(_, bytes)| std::str::from_utf8(bytes).unwrap().lines().next().unwrap())
            .collect();
        assert_eq!(
            heads,
            [
                "macro \"generated \" n:ident \" := \" v:term : command =>",
                "generated answer := 4",
                "syntax \"forward \" command : command",
                "macro_rules",
                "forward def forwarded : Nat := 5",
                "theorem checked : forwarded = 5 := rfl",
            ]
        );
        assert_eq!(
            commands
                .iter()
                .flat_map(|(_, bytes)| *bytes)
                .copied()
                .collect::<Vec<_>>(),
            source.as_bytes()
        );
    }

    #[test]
    fn source_command_groups_partition_every_leading_alternative() {
        let source = r###"def before : Nat := 0
syntax ("left_cmd " <|> "right_cmd ") ident " := " term : command
macro_rules
  | `(left_cmd $n:ident := $value:term) => `(def $n : Nat := $value)
  | `(right_cmd $n:ident := $value:term) => `(def $n : Nat := $value)
left_cmd leftValue := 11
right_cmd rightValue := 31
syntax ("later_cmd ") ident : command
later_cmd result
theorem checked : leftValue + rightValue = 42 := rfl
"###;
        let commands = partition(source.as_bytes()).unwrap();
        assert_eq!(commands.len(), 8);
        assert_eq!(commands[3].1, b"left_cmd leftValue := 11\n");
        assert_eq!(commands[4].1, b"right_cmd rightValue := 31\n");
        assert_eq!(commands[6].1, b"later_cmd result\n");

        // Feed the slices through the production generated parser and evolve
        // the grammar in source order, as the file driver does.
        let mut grammar = crate::extensions::FileGrammar::new(false, &[], None).unwrap();
        for (_, command) in &commands {
            let parsed = crate::extensions::with_grammar(&grammar.grammar(), || {
                crate::parse_source_command(command)
            })
            .unwrap();
            grammar.declare(&parsed.syntax).unwrap();
        }
        assert_eq!(
            commands
                .iter()
                .flat_map(|(_, bytes)| *bytes)
                .copied()
                .collect::<Vec<_>>(),
            source.as_bytes()
        );
    }

    #[test]
    fn source_command_groups_keep_macro_operands_and_optional_prefixes() {
        let source = r###"macro ("pass_left " <|> "pass_right ") cmd:command : command => return cmd
pass_left def leftValue : Nat := 11
pass_right
  theorem checked : leftValue = 11 := rfl
syntax ("optional ")? "generated " ident : command
optional generated firstValue
generated secondValue
def after : Nat := 0
"###;
        let commands = partition(source.as_bytes()).unwrap();
        assert_eq!(commands.len(), 7);
        assert_eq!(commands[1].1, b"pass_left def leftValue : Nat := 11\n");
        assert_eq!(
            commands[2].1,
            b"pass_right\n  theorem checked : leftValue = 11 := rfl\n"
        );
        assert_eq!(commands[4].1, b"optional generated firstValue\n");
        assert_eq!(commands[5].1, b"generated secondValue\n");
        assert_eq!(commands[6].1, b"def after : Nat := 0\n");
    }

    #[test]
    fn source_command_groups_respect_precedence_and_proven_nullability() {
        let cases: &[(&str, &[&str])] = &[
            (
                r#"syntax (("first " "tail ") <|> "second ") ident : command"#,
                &["first", "second"],
            ),
            (
                r#"syntax ("first " "middle " <|> "alternate ") ident : command"#,
                &["first"],
            ),
            (
                r#"syntax ("prefix " "body ")? "fallback " ident : command"#,
                &["fallback", "prefix"],
            ),
            (
                r#"syntax (("prefix ")? "body ") "tail " ident : command"#,
                &["body", "prefix"],
            ),
            (r#"syntax !("forbidden ") "actual " : command"#, &["actual"]),
            (
                r#"syntax sepBy("item", ",") "done" : command"#,
                &["done", "item"],
            ),
            (r#"syntax ident "not_a_head " : command"#, &[]),
            (
                r#"syntax unknownAlias("hidden ") "not_a_head " : command"#,
                &[],
            ),
            (
                r#"syntax (ident <|> "known ") "not_a_head " : command"#,
                &["known"],
            ),
            (
                r#"macro p:("maybe ")? h:("one " <|> "two ") : command => return h"#,
                &["maybe", "one", "two"],
            ),
            (
                r#"syntax ppSpace ("layout_head ") : command"#,
                &["layout_head"],
            ),
            (r#"syntax ("nullable ")? : command"#, &[]),
            (
                "syntax (\"invalid\u{a0}head\" <|> \"valid \") : command",
                &[],
            ),
            (r#"syntax ("123bad " <|> "valid ") : command"#, &[]),
            (
                r#"macro ("term_only " <|> "another_term ") : term => `(0)"#,
                &[],
            ),
            (
                r#"macro ("real ") : command => do let _ := "rhs_fake "; return `(def value := 0)"#,
                &["real"],
            ),
        ];
        for (source, expected) in cases {
            let original = SourceText::from_utf8(source.as_bytes()).unwrap();
            let view = SourceView::of(&original);
            let (tokens, _) = partition_tokens(&view).unwrap();
            let heads = partition_source_command_heads(&view, &tokens).unwrap();
            assert_eq!(
                heads.keys().map(String::as_str).collect::<Vec<_>>(),
                *expected,
                "{source}"
            );
        }
    }

    #[test]
    fn source_command_groups_preserve_layout_activation_and_original_offsets() {
        let source = "-- 😀\r\ndef before : Nat := 0\r\nfirst_cmd earlier\r\nsyntax (\"first_cmd \" <|> \"second_cmd \") ident : command\r\ndef body : Nat := by\r\n  first_cmd nested\r\n  second_cmd nested\r\n  exact 0\r\n-- second_cmd comment\r\ndef quoted := `(command| second_cmd hidden)\r\ndef escaped : Nat := 1\r\n«first_cmd» value\r\nfirst_cmd_suffix value\r\nfirst_cmd later\r\nsecond_cmd final\r\n";
        let commands = partition(source.as_bytes()).unwrap();
        assert_eq!(commands.len(), 7);
        assert!(commands[0].1.ends_with(b"first_cmd earlier\r\n"));
        assert!(
            std::str::from_utf8(commands[2].1)
                .unwrap()
                .contains("  first_cmd nested\r\n  second_cmd nested\r\n")
        );
        assert!(commands[3].1.starts_with(b"def quoted"));
        assert!(commands[4].1.ends_with(b"first_cmd_suffix value\r\n"));
        assert_eq!(commands[5].1, b"first_cmd later\r\n");
        assert_eq!(commands[6].1, b"second_cmd final\r\n");
        let mut joined = Vec::new();
        for (offset, bytes) in commands {
            assert_eq!(offset, BytePos(joined.len()));
            joined.extend_from_slice(bytes);
        }
        assert_eq!(joined, source.as_bytes());
    }

    #[test]
    fn source_command_groups_bound_recursive_header_translation() {
        let source = format!(
            "syntax {}\"deep \"{} : command\ndeep\n",
            "(".repeat(96),
            ")".repeat(96)
        );
        assert!(matches!(
            partition(source.as_bytes()),
            Err(NatDefinitionParseError::GeneratedParser {
                error: crate::builtin_interpreter::ParserFailure::Resource(
                    crate::builtin_interpreter::ParserResourceLimit::Depth
                ),
                ..
            })
        ));
    }

    #[test]
    fn custom_command_operands_keep_inline_and_indented_declarations() {
        let source = r###"namespace Generated
macro "pass_command " cmd:command : command => pure cmd
pass_command
  def first : Nat := 1
pass_command def second : Nat := 2
open Generated in pass_command theorem checked : second = 2 := rfl
pass_command
  mutual
    def left : Nat := 0
    def right : Nat := 0
  end
end Generated
"###;
        let commands = partition(source.as_bytes()).unwrap();
        assert_eq!(commands.len(), 7);
        let text = |index: usize| std::str::from_utf8(commands[index].1).unwrap();
        assert_eq!(text(0), "namespace Generated\n");
        assert!(text(2).starts_with("pass_command\n  def first"));
        assert!(text(3).starts_with("pass_command def second"));
        assert!(text(4).starts_with("open Generated in pass_command theorem checked"));
        assert!(text(5).starts_with("pass_command\n  mutual\n"));
        assert!(text(5).ends_with("  end\n"));
        assert_eq!(text(6), "end Generated\n");
    }

    #[test]
    fn source_command_discovery_ignores_strings_quotes_and_nonleading_atoms() {
        let source = r###"def text : String := "macro \"string_head\" : command => body"
-- macro "comment_head" : command => body
def quoted := `(command| macro "quoted_head" : command => `(def hidden : Nat := 0))
def indented := by
  macro "indented_head" : command => body
macro "term_head " : term => `(0)
macro value:term "later_atom" : command => pure value
macro (name := realHead) "real_head " : command => `(def real : Nat := 0)
"###;
        let original = SourceText::from_utf8(source.as_bytes()).unwrap();
        let view = SourceView::of(&original);
        let (tokens, _) = partition_tokens(&view).unwrap();
        let heads = partition_source_command_heads(&view, &tokens).unwrap();
        assert_eq!(
            heads.keys().map(String::as_str).collect::<Vec<_>>(),
            ["real_head"]
        );
    }

    #[test]
    fn source_command_heads_do_not_activate_earlier_or_escaped_spellings() {
        let source = r###"def before : Nat := 0
emit earlier
syntax "emit " ident : command
emit later
def escaped : Nat := 1
«emit» value
emit_more value
def after : Nat := 2
"###;
        let commands = partition(source.as_bytes()).unwrap();
        assert_eq!(commands.len(), 5);
        let text = |index: usize| std::str::from_utf8(commands[index].1).unwrap();
        assert!(text(0).contains("emit earlier\n"));
        assert_eq!(text(2), "emit later\n");
        assert!(text(3).contains("«emit» value\nemit_more value\n"));
        assert_eq!(text(4), "def after : Nat := 2\n");
    }

    #[test]
    fn fresh_punctuation_command_heads_preserve_original_offsets() {
        let source = "-- 😀\r\nsyntax \"#generated \" ident : command\r\n#generated chosen\r\ndef after : Nat := 0\r\n";
        let commands = partition(source.as_bytes()).unwrap();
        assert_eq!(commands.len(), 3);
        assert_eq!(commands[1].0.0, source.find("#generated chosen").unwrap());
        let mut joined = Vec::new();
        for (offset, bytes) in commands {
            assert_eq!(offset, BytePos(joined.len()));
            joined.extend_from_slice(bytes);
        }
        assert_eq!(joined, source.as_bytes());
    }

    #[test]
    fn registered_command_operands_are_not_split_at_declaration_keywords() {
        let mut grammar = crate::extensions::FileGrammar::new(false, &[], None).unwrap();
        let declaration =
            crate::parse_source_command(b"syntax \"already_registered \" command : command")
                .unwrap();
        assert!(grammar.declare(&declaration.syntax).unwrap().is_some());
        let source = b"already_registered def first : Nat := 0\nalready_registered\n  theorem checked : first = 0 := rfl\ndef last : Nat := 1\n";
        let active = grammar.grammar();
        let commands = crate::extensions::with_grammar(&active, || partition(source)).unwrap();
        assert_eq!(commands.len(), 3);
        assert_eq!(commands[0].1, b"already_registered def first : Nat := 0\n");
        assert!(commands[1].1.starts_with(b"already_registered\n  theorem"));
        assert_eq!(commands[2].1, b"def last : Nat := 1\n");
    }

    #[test]
    fn wrapped_custom_commands_measure_layout_from_the_wrapper() {
        let source = r###"syntax "pass_command " command : command
open Generated in pass_command
  def first : Nat := 1
set_option pp.all true in pass_command
  theorem checked : first = 1 := by
    rfl
/-- info: generated -/
#guard_msgs in pass_command
  def guarded : Nat := 2
def after : Nat := 3
"###;
        let commands = partition(source.as_bytes()).unwrap();
        assert_eq!(commands.len(), 5);
        let text = |index: usize| std::str::from_utf8(commands[index].1).unwrap();
        assert_eq!(
            text(1),
            "open Generated in pass_command\n  def first : Nat := 1\n"
        );
        assert!(text(2).starts_with("set_option pp.all true in pass_command\n  theorem"));
        assert!(text(2).ends_with("    rfl\n"));
        assert!(text(3).starts_with("/-- info: generated -/\n#guard_msgs in pass_command\n"));
        assert!(text(3).ends_with("  def guarded : Nat := 2\n"));
        assert_eq!(text(4), "def after : Nat := 3\n");
    }

    #[test]
    fn builtin_query_heads_keep_inline_declaration_boundaries() {
        let grammar = crate::extensions::FileGrammar::new(false, &[], None).unwrap();
        let active = grammar.grammar();
        let source =
            b"#reduce 0 def first : Nat := 0\n#guard true theorem checked : first = 0 := rfl\n";
        let commands = crate::extensions::with_grammar(&active, || partition(source)).unwrap();
        assert_eq!(commands.len(), 4);
        assert_eq!(commands[0].1, b"#reduce 0 ");
        assert_eq!(commands[1].1, b"def first : Nat := 0\n");
        assert_eq!(commands[2].1, b"#guard true ");
        assert_eq!(commands[3].1, b"theorem checked : first = 0 := rfl\n");
    }

    #[test]
    fn wrapper_queries_parse_only_temporary_scope_headers() {
        for source in [
            "variable (x :",
            "attribute [instance]",
            "open",
            "set_option maxRecDepth",
            "@[expose] public def use (A : Type) : A := let x := Type in",
        ] {
            assert_eq!(wrapper_body(source.as_bytes()).unwrap(), None, "{source}");
        }
        for source in [
            "open Chosen in @[expose] public def use (A : Type) : A :=",
            "set_option maxRecDepth 256 in @[expose] public def use (",
            "/-- note -/\r\n#guard_msgs in @[expose] public def use (",
        ] {
            let body = wrapper_body(source.as_bytes()).unwrap().unwrap();
            assert!(source[body..].starts_with("@[expose] public def"));
        }
    }

    #[test]
    fn scoped_openings_preserve_structural_names_without_becoming_name_opens() {
        let source = "-- 😀\r\nopen scoped A.«B.C» D";
        assert_eq!(
            parse(source.as_bytes()).unwrap(),
            Some(ScopeCommand::OpenScoped(vec![
                Name::from_components(["A", "B.C"]),
                Name::from_components(["D"]),
            ]))
        );
        assert_eq!(
            parse(b"open A").unwrap(),
            Some(ScopeCommand::Open(vec![Name::from_components(["A"])]))
        );
        for source in [
            "open scoped",
            "open scoped A hiding x",
            "open scoped A in",
            "open scoped A, B",
            "open scoped 4",
        ] {
            assert!(parse(source.as_bytes()).is_err(), "{source}");
        }
    }

    /// The pin's command boundaries (`Lines.lean`, dumped at the pin): a line-start command this
    /// grammar cannot parse ends the declaration before it, `set_option … in` leads the next
    /// command, and attributes and `noncomputable scoped`/`local` lead theirs.
    #[test]
    fn line_start_commands_end_the_declaration_before_them() {
        let source = "theorem a : True := by\n  trivial\n\ngrind_pattern Nat.add_zero => n + 0\n\
                      set_option pp.all true in\ntheorem b : True := trivial\n\
                      @[inherit_doc f]\ninfixr:100 \" <&&> \" => Nat.add\n\
                      noncomputable scoped instance i : Inhabited Nat := ⟨0⟩\n\
                      local notation \"xx\" => 1\n";
        let commands = partition(source.as_bytes()).unwrap();
        let heads: Vec<_> = commands
            .iter()
            .map(|(_, bytes)| std::str::from_utf8(bytes).unwrap().lines().next().unwrap())
            .collect();
        assert_eq!(
            heads,
            [
                "theorem a : True := by",
                "grind_pattern Nat.add_zero => n + 0",
                "set_option pp.all true in",
                "@[inherit_doc f]",
                "noncomputable scoped instance i : Inhabited Nat := ⟨0⟩",
                "local notation \"xx\" => 1",
            ]
        );
    }

    #[test]
    fn scopes_preserve_structural_names_and_original_offsets() {
        let source = b"-- namespace Fake\r\nnamespace Real\r\n-- end Real\r\ndef x := \"end Real\"\r\nsection\r\nuniverse u v\r\nend\r\nend Real\r\n";
        let commands = partition(source).unwrap();
        assert_eq!(commands.len(), 6);
        let mut joined = Vec::new();
        for (offset, bytes) in &commands {
            assert_eq!(*offset, BytePos(joined.len()));
            joined.extend_from_slice(bytes);
        }
        assert_eq!(joined, source);
        for (source, accepted) in [
            ("def n : Nat := 0\n theorem t : 0 = 0 := by\n rfl", false),
            ("def n : Nat := 0\n theorem t : 0 = 0 := by\n  rfl", true),
            (
                "def n : Nat := 0\r\n theorem t : 0 = 0 := by\r\n  rfl",
                true,
            ),
        ] {
            let commands = partition(source.as_bytes()).unwrap();
            assert_eq!(commands.len(), 2, "{source}");
            assert_eq!(commands[1].0.0, source.find(" theorem").unwrap());
            assert_eq!(
                commands
                    .iter()
                    .flat_map(|(_, bytes)| *bytes)
                    .copied()
                    .collect::<Vec<_>>(),
                source.as_bytes()
            );
            assert_eq!(
                crate::parse_definition(commands[1].1).is_ok(),
                accepted,
                "{source}"
            );
        }
        assert_eq!(
            parse(commands[0].1).unwrap(),
            Some(ScopeCommand::Namespace(Name::from_components(["Real"])))
        );
        assert_eq!(
            parse("namespace «A.B»".as_bytes()).unwrap(),
            Some(ScopeCommand::Namespace(Name::from_components(["A.B"])))
        );
        assert_eq!(
            parse(b"section").unwrap(),
            Some(ScopeCommand::Section(None))
        );
        assert_eq!(
            parse(b"/- only trivia -/").unwrap(),
            Some(ScopeCommand::Trivia)
        );
    }

    #[test]
    fn public_and_exposure_sections_keep_flags_and_multiline_command_boundaries() {
        for (source, public, expose, name) in [
            ("public section", true, false, None),
            ("@[expose] section", false, true, None),
            (
                "@[expose] public section «A.B».C",
                true,
                true,
                Some(Name::from_components(["A.B", "C"])),
            ),
        ] {
            assert_eq!(
                parse(source.as_bytes()).unwrap(),
                Some(ScopeCommand::SectionWithModifiers {
                    name,
                    public,
                    expose,
                    noncomputable: false,
                    meta: false,
                }),
                "{source}"
            );
        }
        let source = b"-- header\r\n@[expose]\r\npublic\r\nsection A.B\r\ndef identity (a : Type) (x : a) : a := x\r\nend B\r\nend A\r\n";
        let commands = partition(source).unwrap();
        assert_eq!(commands.len(), 4);
        assert_eq!(
            parse(commands[0].1).unwrap(),
            Some(ScopeCommand::SectionWithModifiers {
                name: Some(Name::from_components(["A", "B"])),
                public: true,
                expose: true,
                noncomputable: false,
                meta: false,
            })
        );
        let mut joined = Vec::new();
        for (offset, bytes) in commands {
            assert_eq!(offset.0, joined.len());
            joined.extend_from_slice(bytes);
        }
        assert_eq!(joined, source);
    }

    #[test]
    fn unsupported_or_escaped_section_modifiers_are_never_consumed_as_scope_flags() {
        for (source, expose, noncomputable) in [
            ("public noncomputable meta section", false, true),
            ("@[expose] public meta section", true, false),
        ] {
            assert_eq!(
                parse(source.as_bytes()).unwrap(),
                Some(ScopeCommand::SectionWithModifiers {
                    name: None,
                    public: true,
                    expose,
                    noncomputable,
                    meta: true,
                }),
                "{source}"
            );
        }
        for source in [
            "public @[expose] section",
            "@[local expose] public section",
            "@[«expose»] public section",
            "@[expose] «public» section",
            "@[expose, simp] public section",
        ] {
            assert_eq!(parse(source.as_bytes()).unwrap(), None, "{source}");
        }
    }

    #[test]
    fn public_section_tree_keeps_pinned_slots_and_original_leaves() {
        let source = "-- preface\n@[expose] public section API";
        let tree = trees::tree(source.as_bytes()).unwrap().unwrap();
        let Syntax::Node { kind, args, .. } = &tree else {
            panic!("section tree");
        };
        assert_eq!(kind, &parser_kind(&["Command", "section"]));
        let Syntax::Node {
            kind, args: header, ..
        } = &args[0]
        else {
            panic!("section header");
        };
        assert_eq!(kind, &parser_kind(&["Command", "sectionHeader"]));
        let slot_lengths = header
            .iter()
            .map(|slot| match slot {
                Syntax::Node { kind, args, .. } if kind == &Name::from_components(["null"]) => {
                    args.len()
                }
                _ => panic!("optional header slot"),
            })
            .collect::<Vec<_>>();
        assert_eq!(slot_lengths, [3, 1, 0, 0]);
        let mut stack = vec![&tree];
        let mut leaves = Vec::new();
        while let Some(node) = stack.pop() {
            match node {
                Syntax::Node { args, .. } => stack.extend(args.iter().rev()),
                Syntax::Atom { info, val } => {
                    let fln_syntax::source::SourceInfo::Original { pos, end_pos, .. } = info else {
                        panic!("original atom positions");
                    };
                    assert_eq!(&source[pos.0..end_pos.0], val);
                    leaves.push(val.as_str());
                }
                Syntax::Ident { info, .. } => {
                    let fln_syntax::source::SourceInfo::Original { pos, end_pos, .. } = info else {
                        panic!("original name positions");
                    };
                    leaves.push(&source[pos.0..end_pos.0]);
                }
                Syntax::Missing => panic!("complete section syntax"),
            }
        }
        assert_eq!(leaves, ["@[", "expose", "]", "public", "section", "API"]);
    }
    #[test]
    fn malformed_scope_commands_are_not_partially_accepted() {
        for source in [
            "namespace",
            "namespace A B",
            "end A B",
            "section A B",
            "open",
            "open A ()",
            "open A (x",
            "open A (1)",
            "open A in",
            "open scoped",
            "open scoped A in",
            "open A hiding",
            "open A renaming x ->",
            "universe A.u",
            "universe u, v",
            "end := 3",
        ] {
            assert!(parse(source.as_bytes()).is_err(), "{source}");
        }
        assert_eq!(parse(b"def value := 3").unwrap(), None);
        // The pin's `openOnly` (measured: `open A ()`, `open A (x` and `open A (1)` are its parse
        // errors; `open A (x)` is not).
        assert_eq!(
            parse(b"open A (x)").unwrap(),
            Some(ScopeCommand::OpenExplicit {
                namespace: Name::str(Name::anonymous(), "A"),
                names: vec![Name::str(Name::anonymous(), "x")],
            })
        );
    }
    /// `attribute`, `variable`, `omit` and `include` take the next command after a top-level
    /// `in` too (`Command.in`), as in `Init/GrindInstances/Ring/SInt.lean`; an `in` inside
    /// brackets is not that.
    #[test]
    fn scope_commands_followed_by_in_take_the_next_command() {
        let file = "attribute [local instance] f in\ntheorem t : True := trivial\n\
                    variable (x : Nat) in\ndef y := x\n\
                    omit [Inhabited Nat] in\ndef z := 1\n\
                    include x in\ndef w := x\n\
                    def after := 2\n";
        let commands = partition(file.as_bytes()).unwrap();
        let texts: Vec<_> = commands
            .iter()
            .map(|(_, bytes)| std::str::from_utf8(bytes).unwrap())
            .collect();
        assert_eq!(
            texts,
            [
                "attribute [local instance] f in\ntheorem t : True := trivial\n",
                "variable (x : Nat) in\ndef y := x\n",
                "omit [Inhabited Nat] in\ndef z := 1\n",
                "include x in\ndef w := x\n",
                "def after := 2\n",
            ]
        );
    }

    /// `open A in <command>` (`Lean.Parser.Command.in`) is one command whose body is the next
    /// command; the pin's macro elaborates it as `section open A <command> end`.
    #[test]
    fn open_in_is_one_command_with_its_body() {
        let source = "open A B in\ndef x := 1";
        assert_eq!(
            parse(source.as_bytes()).unwrap(),
            Some(ScopeCommand::OpenIn {
                names: vec![Name::from_components(["A"]), Name::from_components(["B"])],
                scoped: false,
                body: source.find("def").unwrap(),
            })
        );
        let source = "open scoped A in def x := 1";
        assert!(matches!(
            parse(source.as_bytes()).unwrap(),
            Some(ScopeCommand::OpenIn { scoped: true, body, .. }) if body == source.find("def").unwrap()
        ));

        // The body belongs to the open; the command after it does not.
        let file = "namespace N\nopen A in\ndef x := 1\ndef y := 2\nend N";
        let commands = partition(file.as_bytes()).unwrap();
        let texts: Vec<_> = commands
            .iter()
            .map(|(_, bytes)| std::str::from_utf8(bytes).unwrap())
            .collect();
        assert_eq!(
            texts,
            [
                "namespace N\n",
                "open A in\ndef x := 1\n",
                "def y := 2\n",
                "end N"
            ]
        );

        // Nested opens are one command; each level's body is the rest.
        let file = "open A in\nopen B in\ndef x := 1\ndef y := 2";
        let commands = partition(file.as_bytes()).unwrap();
        assert_eq!(commands.len(), 2);
        let Some(ScopeCommand::OpenIn { body, .. }) = parse(commands[0].1).unwrap() else {
            panic!("open-in");
        };
        let inner = &commands[0].1[body..];
        assert!(matches!(
            parse(inner).unwrap(),
            Some(ScopeCommand::OpenIn { body, .. }) if parse_definition(&inner[body..]).is_ok()
        ));

        // An `in` inside a later declaration does not reach back to an earlier open.
        let file = "open A\ndef f := Id.run do\n  for x in [1] do pure ()\n  pure 0\ndef g := 1";
        assert_eq!(partition(file.as_bytes()).unwrap().len(), 3);
    }

    #[test]
    fn set_option_reads_the_pins_option_values_and_its_in_form() {
        use fln_core::options::DataValue;
        let option = |source: &str| match parse(source.as_bytes()).unwrap() {
            Some(ScopeCommand::SetOption { name, value }) => (name.to_display_string(), value),
            other => panic!("{source}: {other:?}"),
        };
        assert_eq!(
            option("set_option linter.unusedVariables false"),
            ("linter.unusedVariables".into(), DataValue::OfBool(false))
        );
        assert_eq!(
            option("set_option autoLift true"),
            ("autoLift".into(), DataValue::OfBool(true))
        );
        assert_eq!(
            option("set_option maxHeartbeats 400000 -- more"),
            ("maxHeartbeats".into(), DataValue::OfNat(400_000))
        );
        assert_eq!(option("set_option o 0x10").1, DataValue::OfNat(16));
        assert_eq!(option("set_option o 0b101").1, DataValue::OfNat(5));
        assert_eq!(
            option("set_option o \"text\"").1,
            DataValue::OfString("text".into())
        );

        let source = "set_option pp.all true in\n#check 1";
        assert_eq!(
            parse(source.as_bytes()).unwrap(),
            Some(ScopeCommand::SetOptionIn {
                name: Name::from_components(["pp", "all"]),
                value: DataValue::OfBool(true),
                body: source.find("#check").unwrap(),
            })
        );
        // The body belongs to the option; the command after it does not.
        let file =
            "set_option autoLift false in\ndef x := 1\ndef y := 2\nset_option autoLift true\n";
        let texts: Vec<_> = partition(file.as_bytes())
            .unwrap()
            .into_iter()
            .map(|(_, bytes)| std::str::from_utf8(bytes).unwrap())
            .collect();
        assert_eq!(
            texts,
            [
                "set_option autoLift false in\ndef x := 1\n",
                "def y := 2\n",
                "set_option autoLift true\n"
            ]
        );

        assert_eq!(
            option("set_option o \"a\\nb\"").1,
            DataValue::OfString("a\nb".into())
        );
        assert_eq!(
            option(r##"set_option o r#"a\nb"#"##).1,
            DataValue::OfString(r"a\nb".into())
        );
        // An invalid escape stops lexing before the operand. Leave the
        // diagnostic to the command parser without applying a partial option.
        let malformed = b"set_option o \"a\\qb\"";
        let text = SourceText::from_utf8(malformed).unwrap();
        assert!(matches!(
            lex_for_scope(&SourceView::of(&text)).unwrap(),
            ScopeLex::Refused { prefix, .. } if prefix.len() == 2
        ));
        assert_eq!(parse(malformed).unwrap(), None);

        // Not the pin's optionValue, a value past u64, no value,
        // trailing tokens, and `in` without a command: each refused, none ignored.
        for source in [
            "set_option",
            "set_option o",
            "set_option o maybe",
            "set_option o 1.5",
            "set_option o 18446744073709551616",
            "set_option o true false",
            "set_option o true in",
            "set_option 3 true",
        ] {
            assert!(parse(source.as_bytes()).is_err(), "{source}");
        }
    }

    #[test]
    fn guard_msgs_reads_the_pins_expected_text_and_keeps_its_command() {
        let guard = |source: &str| match parse(source.as_bytes()).unwrap() {
            Some(ScopeCommand::GuardMsgs {
                expected,
                specified,
                body,
            }) => (expected, specified, source[body..].to_owned()),
            other => panic!("{source}: {other:?}"),
        };
        // `getDocStringText`, `trimAscii` and `removeTrailingWhitespaceMarker`.
        assert_eq!(
            guard("/-- info: 4 -/\n#guard_msgs in\n#eval 2 + 2"),
            ("info: 4".to_owned(), false, "#eval 2 + 2".to_owned())
        );
        assert_eq!(
            guard("/--\ninfo: a⏎\nb\n-/\n#guard_msgs in #eval x"),
            ("info: a\nb".to_owned(), false, "#eval x".to_owned())
        );
        assert_eq!(
            guard("#guard_msgs in\nexample : True := trivial"),
            (String::new(), false, "example : True := trivial".to_owned())
        );
        assert_eq!(
            guard("/-- info: 1 -/ #guard_msgs (drop warning) in #eval 1"),
            ("info: 1".to_owned(), true, "#eval 1".to_owned())
        );

        // The doc, the guard and its command are one command; the next is not.
        let file = "def a := 1\n/-- info: 4 -/\n#guard_msgs in\n#eval 2 + 2\ndef b := 2\n";
        let texts: Vec<_> = partition(file.as_bytes())
            .unwrap()
            .into_iter()
            .map(|(_, bytes)| std::str::from_utf8(bytes).unwrap())
            .collect();
        assert_eq!(
            texts,
            [
                "def a := 1\n",
                "/-- info: 4 -/\n#guard_msgs in\n#eval 2 + 2\n",
                "def b := 2\n"
            ]
        );

        for source in [
            "#guard_msgs",
            "#guard_msgs in",
            "/-- info: 4 -/ #guard_msgs #eval 1",
            "#guard_msgs (drop info in #eval 1",
        ] {
            assert!(parse(source.as_bytes()).is_err(), "{source}");
        }
    }

    #[test]
    fn universe_commas_and_escaped_command_names_are_not_command_boundaries() {
        let commands = partition(
            "namespace A\ndef «end».{u,v} (x : Sort u) : Sort u := x\ndef q := f.{1,2} Nat\nend A"
                .as_bytes(),
        )
        .unwrap();
        assert_eq!(commands.len(), 4);
        assert!(parse_definition(commands[1].1).is_ok());
    }
    /// `#exit` is terminal, as the pin's `Parser.isTerminalCommand`: it is the last command,
    /// ending at its token, and nothing after it is a command, even text no grammar reads. A
    /// comment naming it is not it.
    #[test]
    fn exit_is_the_last_command_and_ends_at_its_token() {
        let source = b"def x : Nat := 1\n-- #exit in a comment\n#exit\ndef y := ((\n";
        let commands = partition(source).unwrap();
        let exit_at = source.windows(6).position(|w| w == b"\n#exit").unwrap() + 1;
        // The comment is trailing trivia of the definition; the `#exit` command is its token.
        assert_eq!(commands.len(), 2);
        assert_eq!(commands[1], (BytePos(exit_at), &b"#exit"[..]));
        assert_eq!(parse(commands[1].1).unwrap(), Some(ScopeCommand::Exit));
        assert_eq!(parse(b"#exit").unwrap(), Some(ScopeCommand::Exit));
    }

    /// `#synth C` (`Lean.Parser.Command.synth`) starts a command and is read as a query.
    #[test]
    fn synth_starts_a_command_and_reads_as_a_query() {
        let source = b"def x : Nat := 1\n#synth Inhabited Nat\n";
        let commands = partition(source).unwrap();
        assert_eq!(commands.len(), 2);
        assert_eq!(commands[1].1, b"#synth Inhabited Nat\n");
        let parsed = crate::parse_source_command(commands[1].1).unwrap();
        assert_eq!(parsed.kind(), crate::SourceCommandKind::Check);
        assert_eq!(
            parsed
                .syntax()
                .kind()
                .map(Name::to_display_string)
                .as_deref(),
            Some("Lean.Parser.Command.synth")
        );
    }

    /// `#print` starts a command, and each of its forms reads as the pin's node
    /// (`Lean/Parser/Command.lean:594-603`), a query of the `#check` kind.
    #[test]
    fn print_starts_a_command_and_reads_each_form_as_the_pins_node() {
        let source = b"def x : Nat := 1\n#print x\n";
        let commands = partition(source).unwrap();
        assert_eq!(commands.len(), 2);
        assert_eq!(commands[1].1, b"#print x\n");
        let kind = |text: &[u8]| {
            let parsed = crate::parse_source_command(text).unwrap();
            assert_eq!(parsed.kind(), crate::SourceCommandKind::Check);
            let Syntax::Node { kind, args, .. } = parsed.syntax() else {
                panic!("#print is a node");
            };
            // The `nonReservedSymbol` word is an atom of the node, as in the pin's tree; a
            // string argument is a `str` node.
            let word = match args.get(1) {
                Some(Syntax::Atom { val, .. }) => val.clone(),
                Some(Syntax::Node { kind, .. }) => kind.to_display_string(),
                _ => String::new(),
            };
            (
                kind.to_display_string(),
                args.len(),
                word,
                parsed.query_term_normalized().unwrap().to_owned(),
            )
        };
        let print = |form: &str, arity, word: &str, term: &str| {
            (
                format!("Lean.Parser.Command.{form}"),
                arity,
                word.to_owned(),
                term.to_owned(),
            )
        };
        assert_eq!(kind(b"#print x"), print("print", 2, "", "x"));
        assert_eq!(kind(b"#print \"hi\""), print("print", 2, "str", "\"hi\""));
        assert_eq!(
            kind(b"#print axioms Nat.add"),
            print("printAxioms", 3, "axioms", "Nat.add")
        );
        assert_eq!(kind(b"#print sig x"), print("printSig", 3, "sig", "x"));
        assert_eq!(
            kind(b"#print equations x"),
            print("printEqns", 3, "equations", "x")
        );
        assert_eq!(kind(b"#print eqns x"), print("printEqns", 3, "eqns", "x"));
        // The longest match: a form's word alone is an identifier to print.
        assert_eq!(kind(b"#print axioms"), print("print", 2, "", "axioms"));
        for refused in [
            &b"#print"[..],
            b"#print x y",
            b"#print axioms \"s\"",
            b"#print 1",
        ] {
            assert!(crate::parse_source_command(refused).is_err());
        }
    }

    #[test]
    fn scope_words_inside_branch_binders_and_indented_terms_stay_in_the_declaration() {
        // Each bare scope word is a keyword, so the pinned Reference refuses the declaration;
        // escaped, each is an ordinary name and the Reference accepts it. Captured with the pin
        // (v4.32.0, 2026-10-05) on `namespace Example\n<declaration>\nend Example`:
        //   1. `let end := 7` -> 5:16 unexpected token 'end'; expected '(', ':=', '|' or term
        //   2. `Nat.succ end =>` -> 2:69 unexpected token 'end'; expected '=>'
        //   3. `(end : Nat)` -> 2:12 unexpected token 'end'; expected '_' or identifier
        //   4. `(namespace …` -> 2:12 unexpected token 'namespace'; expected '_' or identifier
        //   5. `«open» universe :` -> 2:40 unexpected token 'universe'; expected ')'
        //   6-9. the same with every word escaped: accepted.
        // Wherever the declaration is refused, the scope words inside it still never split it.
        for (source, accepted) in [
            (
                "def choose (x : Bool) : Nat := by\n  cases x with\n  | false => exact 0\n  | true => let end := 7; exact end",
                false,
            ),
            (
                "def choose (x : Nat) : Nat := match x with | Nat.zero => 0 | Nat.succ end => end",
                false,
            ),
            ("def choose (end : Nat) : Nat :=\n  end", false),
            (
                "def choose (namespace section open universe : Nat) : Nat := open",
                false,
            ),
            (
                "def choose («namespace» «section» «open» universe : Nat) : Nat := «open»",
                false,
            ),
            (
                "def choose (x : Bool) : Nat := by\n  cases x with\n  | false => exact 0\n  | true => let «end» := 7; exact «end»",
                true,
            ),
            (
                "def choose (x : Nat) : Nat := match x with | Nat.zero => 0 | Nat.succ «end» => «end»",
                true,
            ),
            ("def choose («end» : Nat) : Nat :=\n  «end»", true),
            (
                "def choose («namespace» «section» «open» «universe» : Nat) : Nat := «open»",
                true,
            ),
        ] {
            let file = format!("namespace Example\n{source}\nend Example");
            let commands = partition(file.as_bytes()).unwrap();
            assert_eq!(commands.len(), 3, "{file}");
            assert_eq!(parse_definition(commands[1].1).is_ok(), accepted, "{file}");
            assert_eq!(
                parse(commands[2].1).unwrap(),
                Some(ScopeCommand::End(Some(Name::from_components(["Example"]))))
            );
        }
        let source = include_bytes!("../../../examples/native_index_refinement.lean");
        let commands = partition(source).unwrap();
        assert_eq!(
            commands.len(),
            partition_definition_commands(source).unwrap().len()
        );
        for (_, command) in commands {
            assert!(
                parse_definition(command).is_ok(),
                "{}",
                String::from_utf8_lossy(command)
            );
        }
    }

    /// The pin's tokens carry brackets inside longer symbols (`]'` in `xs[i]'h`, `#[`, `⟦`).
    /// The partition's nesting depth reads them, so the next command starts where the pin
    /// starts it instead of inside the previous one.
    #[test]
    fn brackets_inside_longer_symbols_keep_the_nesting_depth() {
        for source in [
            "theorem a (xs : Array Nat) (i : Nat) (h : i < xs.size) : xs[i]'h = xs[i]'h := rfl\ntheorem b : 1 = 1 := rfl\n",
            "def a : Array Nat := #[1, 2]\ndef b : Nat := 1\n",
        ] {
            assert_eq!(partition(source.as_bytes()).unwrap().len(), 2, "{source}");
        }
        assert_eq!(bracket("]'"), Some(false));
        assert_eq!(bracket("#["), Some(true));
        assert_eq!(bracket("`(tactic|"), Some(true));
        assert_eq!(bracket("+1]"), Some(false));
        assert_eq!(bracket("=>"), None);
    }

    /// `class inductive` is one declaration (`Init/Prelude.lean`'s `Nonempty`): its constructors'
    /// docs belong to it, and the next declaration starts a command of its own.
    #[test]
    fn class_inductive_is_one_command() {
        let source = "/-- d -/\nclass inductive Nonempty (α : Sort u) : Prop where\n  /-- c -/\n  | intro (val : α) : Nonempty α\n\ndef x : Nat := 1\n";
        let commands = partition(source.as_bytes()).unwrap();
        assert_eq!(commands.len(), 2, "{commands:?}");
        assert!(commands[1].1.starts_with(b"def x"));
    }

    #[test]
    fn indented_doc_before_an_outdented_declaration_belongs_to_that_declaration() {
        let source = b"structure S where\r\n  /-- Field. -/\r\n  n : Nat\r\n  /-- Next declaration. -/\r\ndef laterDecl : Nat := 0\r\n";
        let commands = partition(source).unwrap();
        assert_eq!(commands.len(), 2);
        let split = source.windows(8).position(|w| w == b"  /-- Ne").unwrap();
        assert_eq!(commands[0], (BytePos(0), &source[..split]));
        assert_eq!(commands[1], (BytePos(split), &source[split..]));
        for (_, command) in commands {
            parse_definition(command).unwrap();
        }
    }

    /// A module doc is a command of its own wherever a command may start; a declaration's doc
    /// leads its declaration's command, and only before what can carry it, the way the pin
    /// refuses `/-- d -/ #eval e`.
    #[test]
    fn doc_comments_lead_their_declarations_and_must_be_carried() {
        let source = "/-! A module doc with `code`; it's prose. -/\n/-- The answer. -/\ndef answer : Nat := 42\n/-- Inline. -/ private def other : Nat := 1\n#eval answer\n";
        let commands = partition(source.as_bytes()).unwrap();
        let texts: Vec<_> = commands
            .iter()
            .map(|(_, command)| std::str::from_utf8(command).unwrap().trim_end())
            .collect();
        assert_eq!(
            texts,
            [
                "/-! A module doc with `code`; it's prose. -/",
                "/-- The answer. -/\ndef answer : Nat := 42",
                "/-- Inline. -/ private def other : Nat := 1",
                "#eval answer",
            ]
        );
        assert_eq!(
            parse(texts[0].as_bytes()).unwrap(),
            Some(ScopeCommand::Trivia)
        );
        // A declaration's doc is the first slot of its `declModifiers`, as at the pin.
        for declaration in [texts[1], texts[2]] {
            assert_eq!(
                parse(declaration.as_bytes()).unwrap(),
                None,
                "{declaration}"
            );
            let parsed = crate::parse_source_command(declaration.as_bytes())
                .unwrap_or_else(|error| panic!("{declaration}: {error:?}"));
            let Syntax::Node { args, .. } = parsed.syntax() else {
                panic!("a declaration");
            };
            let Syntax::Node {
                args: modifiers, ..
            } = &args[0]
            else {
                panic!("declModifiers");
            };
            assert!(
                matches!(&modifiers[0], Syntax::Node { args, .. }
                    if matches!(args.as_slice(), [Syntax::Node { kind, .. }]
                        if kind == &parser_kind(&["Command", "docComment"]))),
                "{declaration}"
            );
        }
        for bad in [
            "/-- d -/\n#eval 1\n",
            "def x : Nat := 1\n/-- dangling -/\n",
            "/-- d -/\n/-- e -/\ndef x : Nat := 1\n",
        ] {
            assert!(partition(bad.as_bytes()).is_err(), "{bad}");
        }
        // A command the pin lets a doc lead (`elab`, verified against v4.32.0) keeps its doc
        // through partitioning and parses into `Lean.Parser.Command.elab`.
        let elab_cmd = "/-- d -/\nelab \"x\" : term => return default\ndef y : Nat := 1\n";
        let commands = partition(elab_cmd.as_bytes()).unwrap();
        assert_eq!(commands.len(), 2, "{commands:?}");
        assert!(
            std::str::from_utf8(commands[0].1)
                .unwrap()
                .starts_with("/-- d -/\nelab")
        );
        assert!(!matches!(
            parse(commands[0].1),
            Ok(Some(ScopeCommand::Trivia))
        ));
        let parsed_elab = crate::parse_source_command(commands[0].1)
            .expect("the unified registry parser reads `elab` with its doc comment");
        assert_eq!(parsed_elab.reconstruct_original(), commands[0].1);
        // A syntax declaration is parsed with its doc (`Command.syntax`), and so is a macro
        // (`Command.macro`).
        assert!(crate::parse_source_command(b"/-- d -/\nscoped syntax \"x\" : term").is_ok());
        assert!(crate::parse_source_command(b"/-- d -/\nmacro \"x\" : term => `(0)").is_ok());
        // The links the pin rewrites pass, and the ones it reports are found ("Expected one item
        // after `section`", "Empty section ID"); all four verdicts measured 2026-10-08.
        assert_eq!(
            refused_documentation_links(
                b"/-- [s](lean-manual://section/foo) [e](lean-manual://errorExplanation/lean.x) -/\ndef x := 44\n"
            ),
            Vec::new()
        );
        for (bad, message) in [
            (
                "section/a/b",
                "Expected one item after `section`, but got [a, b]",
            ),
            ("section", "Expected one item after `section`, but got []"),
            ("section/", "Empty section ID"),
            ("", "Missing documentation type"),
            (
                "f",
                "Unknown documentation type `f`. Expected one of the following: `section`, `errorExplanation`",
            ),
        ] {
            assert_eq!(
                refused_manual_links(&format!("see [s](lean-manual://{bad}) ")),
                [(8, message.to_owned())],
                "{bad}"
            );
        }
        // A link that reaches the end of the docstring has no character to end it: no error.
        assert_eq!(refused_manual_links("trailing lean-manual://"), Vec::new());
    }

    /// Where the pin (v4.36.0) reports the links of each command, and in which order.
    #[test]
    fn all_links_of_a_command_that_lead_nowhere_are_found() {
        let missing = "Missing documentation type";
        let unknown = |kind: &str| {
            format!(
                "Unknown documentation type `{kind}`. Expected one of the following: `section`, `errorExplanation`"
            )
        };
        let (f, g) = (&*unknown("f"), &*unknown("g"));
        for (command, links) in [
            (
                "/-- [](lean-manual://) [](lean-manual://f) [](lean-manual://section/a) -/ def x := 1",
                vec![(7, missing), (26, f)],
            ),
            // One in the path of another.
            (
                "/-- lean-manual://f/lean-manual://g x -/ def x := 1",
                vec![(4, f), (20, g)],
            ),
            // The last character of the text belongs to no path.
            (
                "/-- lean-manual://f -/ @[ext] structure S where\n  /-- lean-manual://g -/\n  a : Nat",
                vec![(54, missing), (4, missing)],
            ),
            (
                "/-- lean-manual://section/a\n\n -/ def x := 1",
                vec![(4, "Empty section ID")],
            ),
            ("/-- lean-manual:// -/ def x := 1", Vec::new()),
            ("/-- lean-manual://\t-/ def x := 1", vec![(4, missing)]),
            (
                "/-- lean-manual://f x -/ @[ext] structure S where\n  /-- lean-manual://g x -/\n  a : Nat",
                vec![(56, g), (4, f)],
            ),
            (
                "/-- lean-manual://f x -/ class S where\n  /-- lean-manual://g x -/\n  a : Nat",
                vec![(45, g), (4, f)],
            ),
            (
                "/-- lean-manual://f x -/ class inductive S where\n  /-- lean-manual://g x -/\n  | a",
                vec![(4, f), (55, g)],
            ),
            (
                "structure S where\n  /-- lean-manual://g x -/\n  a : Nat",
                vec![(24, g)],
            ),
            (
                "/-- lean-manual://f x -/ macro \"foo\" : term => `(1)",
                vec![(4, f), (4, f)],
            ),
            (
                "/-- lean-manual://f x -/ notation \"foo\" => 1",
                vec![(4, f)],
            ),
            (
                "/-- see [](lean-manual://f) -/ add_decl_doc owned",
                vec![(11, f)],
            ),
            // What a guard expects is not documentation, but what it guards has its own.
            (
                "/-- lean-manual://f x -/ #guard_msgs in /-- lean-manual://g x -/ def x := 1",
                vec![(44, g)],
            ),
            ("/-! lean-manual://f x -/", Vec::new()),
            ("def x := \"lean-manual://f \"", Vec::new()),
            ("/-- nothing -/ def x := 1", Vec::new()),
        ] {
            let found = refused_documentation_links(command.as_bytes());
            let found: Vec<_> = (found.iter())
                .map(|(at, message)| (at.0, message.as_str()))
                .collect();
            assert_eq!(found, links, "{command}");
        }
    }

    #[test]
    fn a_token_the_table_lacks_refuses_its_own_command_and_no_other() {
        // `#'` is BitVec's scoped notation (so `#` lexes under Init and refuses syntactically,
        // matching v4.32.0 `unexpected token '#'`) while `✓` is in no table (lexical refusal).
        // Each command holding one is kept whole and refused where it is parsed; surrounding
        // commands partition and parse cleanly.
        for (bad, expect_lexical) in [
            ("theorem t : x#'lt = 1 := rfl", false),
            ("def ok : Nat := ✓", true),
        ] {
            let source = format!("def a : Nat := 1\n{bad}\ndef b : Nat := 2\n");
            let commands = partition(source.as_bytes()).unwrap();
            assert_eq!(commands.len(), 3, "{source}");
            assert_eq!(commands[1].1, format!("{bad}\n").as_bytes(), "{source}");
            let err = crate::parse_source_command(commands[1].1).expect_err(&source);
            if expect_lexical {
                assert!(
                    matches!(err, NatDefinitionParseError::Lexical { .. }),
                    "{source}: {err:?}"
                );
            } else {
                assert!(
                    matches!(err, NatDefinitionParseError::GeneratedParser { .. }),
                    "{source}: {err:?}"
                );
            }
            assert!(
                crate::parse_source_command(commands[2].1).is_ok(),
                "{source}"
            );
        }
        // A refusal that runs on past its command still refuses the whole source.
        for bad in [
            "def s := \"open\ndef b : Nat := 2\n",
            "def c := /- open\ndef b := 2\n",
        ] {
            assert!(partition(bad.as_bytes()).is_err(), "{bad}");
            // Unless the caller goes on after it.
            let kept = partition_broken(bad.as_bytes()).unwrap();
            assert!(
                bad.starts_with(std::str::from_utf8(kept[0].1).unwrap()),
                "{bad}"
            );
            let whole: usize = kept.iter().map(|(_, text)| text.len()).sum();
            assert_eq!(whole, bad.len(), "{bad}");
        }
        // A text without such a command is divided the same way by both.
        let whole = b"def a := 1\n#eval a +\ntheorem b : a = 1 := rfl\n";
        assert_eq!(partition_broken(whole).unwrap(), partition(whole).unwrap());
    }

    #[test]
    fn command_quot_hint_text_strips_leading_and_trailing_trivia_with_normalized_newlines() {
        assert_eq!(
            command_quot_hint_text(b"  -- leading\r\n  /- block -/\r\n").unwrap(),
            None
        );
        assert_eq!(
            command_quot_hint_text(
                b"-- head\r\n/- pre -/\r\nopen Sub in\r\nmk_def fromOpenIn  -- tail\r\n"
            )
            .unwrap()
            .as_deref(),
            Some("open Sub in\nmk_def fromOpenIn")
        );
        assert_eq!(
            command_quot_hint_text(b"/-- doc -/\r\ndef f : Nat := 1 -- comment\n")
                .unwrap()
                .as_deref(),
            Some("/-- doc -/\ndef f : Nat := 1")
        );
    }
}
