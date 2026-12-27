//! The pin's syntax extensions in the production parser (bead `franken_lean-z8j.1.10`, stages 3
//! and 4 of its plan, imported syntax extensions and source-level syntax commands; measured by
//! frontier A of `fln-pin-syntax-corpus-7b5b`).
//!
//! ## What is interpreted
//!
//! Every `syntax`, `notation`, `infix` and `macro` declaration compiles to a `ParserDescr`
//! constant, which the pin turns into a parser with `compileParserDescr`
//! (`Lean/Parser/Extension.lean`). Two sources supply them here:
//!
//! - **Imported modules.** `scripts/extract/gen_grammar_census.lean` evaluates the description
//!   of every declaration an Init or Std module makes and prints it (census rows `syntax-descr`,
//!   beside the `syntax-decl` row giving its category, priority and scope).
//! - **The file being parsed.** [`FileGrammar::declare`] translates a `syntax`, `notation` or
//!   mixfix command's tree into its description as the pin's elaborator does (`elabSyntax`,
//!   `toParserDescr` and `mkNameFromParserSyntax` in `Lean/Elab/Syntax.lean`, `elabNotation` in
//!   `Lean/Elab/Notation.lean`, `expandMixfix` in `Lean/Elab/Mixfix.lean`). The census is that
//!   translation's oracle: for an Init or Std file, every declaration it registers must be the
//!   census row of the same module and name.
//!
//! The descriptions run inside the hand-written parser ([`tactic`], [`infix`]), so a notation is
//! available because it was declared, not because it was transcribed.
//!
//! ## Which extensions are active
//!
//! As at the pin (`Lean/ScopedEnvExtension.lean`, `Lean/Elab/Open.lean`,
//! `Lean/Elab/BuiltinCommand.lean`):
//! - a `global` entry is active in every file whose import closure contains its module, and in
//!   the declaring file after its declaration;
//! - a `scoped` entry for namespace `N` is active only where `N` is activated: by `namespace`
//!   (`namespace A.B` activates `A`, then `A.B`), by `open N`, `open scoped N` and
//!   `open N hiding …` (not `open N (x)`), and by `open N in` for one command. A `section` or
//!   `namespace` scope restores the activation at its `end`;
//! - a `local` entry is active to the end of the declaring section or namespace.
//!
//! `open X` resolves `X` as `resolveNamespace` does (`Lean/ResolveName.lean`): the innermost
//! prefix `P` of the current namespace with `P.X` a namespace, then each earlier simple `open N`
//! with `N.X` a namespace. "A namespace" is decided among the namespaces that carry scoped
//! syntax, because the census does not record every namespace of the environment: where a
//! namespace without scoped syntax would shadow one that has it, this activates the latter. The
//! error can only add notation, never lose any.
//!
//! ## What is not interpreted yet
//!
//! - Leading `term` syntax, trailing syntax that is not an infix operator, and every category
//!   but `term` and `tactic`: such a declaration is registered but not run.
//! - Combinators outside [`Run::parse`]'s cases: a declaration using one fails as a candidate,
//!   so the parser refuses where it refused before.
//! - `macro` and `declare_syntax_cat` commands, which the hand parser does not read, and a
//!   `syntax` naming a hand-written `Parser` declaration: [`FileGrammar::declare`] refuses them.
//! - Ambiguous tactic or command parsers. Leading terms and equal-binding-power
//!   prefix/infix notations preserve their tied readings as `choice` nodes.
//!
//! Production does not enter a grammar yet: [`with_grammar`] is how a caller that knows a
//! file's imports and scopes (the frontier harness) parses under them, and without it every
//! function here answers as the implicit-`Init` table does.

use crate::build::Leaves;
use crate::command_scope::ScopeCommand;
use crate::reference_tokens::{GRAMMAR_CENSUS, UnknownModule, production_table, reference_census};
use crate::{DefinitionGrammar, null_node};
use fln_core::name::{LeafView, Name};
use fln_core::options::DataValue;
use fln_syntax::literal::{LiteralKind, decode_string};
use fln_syntax::run::{Event, LexRun, lex_run_from};
use fln_syntax::source::{BytePos, ByteSpan, SourceInfo, SourceText};
use fln_syntax::token::{LexedToken, TokenKind, TokenTable};
use fln_syntax::tree::{Preresolved, Syntax};
use fln_syntax::view::SourceView;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

mod artifacts;
mod atoms;
pub use atoms::is_kind as is_atomic_macro_kind;
mod categories;
pub(crate) use categories::{category_for_quotation, parse_category_quotation};
pub(crate) use commands::command_quotation;
mod commands;
mod generated;
pub(crate) use generated::{quoted_builtin_operand, with_parse_errors};
mod local_rules;
mod macro_body;
mod scoped_expansions;
mod threads;
use threads::{MacroScopes, RecentCommands};
/// Scalar coercions erased while normalizing a macro command. Callers
/// exporting that program must bind these pairs to the actual source scope's
/// selected coercion behavior, just as they bind its monadic operations.
pub fn scalar_macro_coercions(
    command: &Syntax,
    builtin: &dyn Fn(&Name) -> Option<MacroBuiltin>,
) -> Result<Vec<(Name, Name)>, &'static str> {
    Ok(scalar_macro_coercion_requirements(command, builtin)?.conversions)
}

/// Source-scope coercions used by the pin's scalar quotation expansion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarMacroCoercions {
    pub conversions: Vec<(Name, Name)>,
    /// Literal categories coerced from Name to SyntaxNodeKinds by generated
    /// TSyntax.mk or TSyntax.raw applications. This includes zero-capture quotes.
    pub kind_literals: Vec<Name>,
    /// Final macro_rules values coerced from TSyntax to raw Syntax. Direct
    /// macro declarations instead generate an explicit TSyntax.raw application.
    pub raw_results: Vec<Name>,
    /// A captured keyword is injected into a quoted rawStx slot.
    pub raw_input: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MacroRuleRegistration {
    pub key: Name,
    pub clauses: usize,
    pub uses_scalar_coercions: bool,
    pub uses_raw_coercions: bool,
}

pub fn scalar_macro_coercion_requirements(
    command: &Syntax,
    builtin: &dyn Fn(&Name) -> Option<MacroBuiltin>,
) -> Result<ScalarMacroCoercions, &'static str> {
    Ok(macro_body::macro_command_requirements(None, command, builtin)?.0)
}

/// The declaration head of a mixfix or scalar application notation. For
/// notation, each operand must occur once as a direct argument. Argument
/// order need not match parser order, as in membership notation.
pub fn notation_application_head(command: &Syntax) -> Option<&Name> {
    let [_, _, _, _, _, _, _, items, _, rhs] = node_args(command)? else {
        return None;
    };
    if kind_is(command, &["Lean", "Parser", "Command", "mixfix"]) {
        return match rhs {
            Syntax::Ident { val, .. } => Some(val),
            _ => None,
        };
    }
    if !kind_is(command, &["Lean", "Parser", "Command", "notation"])
        || !kind_is(rhs, &["Lean", "Parser", "Term", "app"])
    {
        return None;
    }
    let [Syntax::Ident { val: head, .. }, args] = node_args(rhs)? else {
        return None;
    };
    let mut operands = notation_operands(items)?;
    if operands.contains(head) {
        return None;
    }
    for arg in null_args(args)? {
        let Syntax::Ident { val, .. } = arg else {
            return None;
        };
        if !operands.remove(val) {
            return None;
        }
    }
    operands.is_empty().then_some(head)
}

fn notation_operands(items: &Syntax) -> Option<BTreeSet<&Name>> {
    let mut operands = BTreeSet::new();
    for item in null_args(items)? {
        if kind_is(item, &["Lean", "Parser", "Command", "identPrec"]) {
            let Syntax::Ident { val, .. } = node_args(item)?.first()? else {
                return None;
            };
            if !operands.insert(val) {
                return None;
            }
        }
    }
    (!operands.is_empty()).then_some(operands)
}

impl FileGrammar {
    /// A composition quotes the earlier operators' syntax, including the
    /// parentheses. Do not expand it here: their dispatch belongs to the use.
    /// Every leaf must be a distinct operand, with no new free identifiers.
    pub fn is_notation_composition(
        &self,
        command: &Syntax,
        exported: impl Fn(&Name) -> bool,
    ) -> bool {
        if !kind_is(command, &["Lean", "Parser", "Command", "notation"]) {
            return false;
        }
        let Some([_, _, _, _, _, _, _, items, _, rhs]) = node_args(command) else {
            return false;
        };
        let Some(mut operands) = notation_operands(items) else {
            return false;
        };
        let rules = self.active_template_rules();
        let mut pending = vec![rhs];
        let mut has_operator = false;
        while let Some(term) = pending.pop() {
            match term {
                Syntax::Ident { val, .. } if operands.remove(val) => {}
                Syntax::Node { args, .. }
                    if kind_is(term, &["Lean", "Parser", "Term", "paren"]) =>
                {
                    let [_, body, _] = args.as_slice() else {
                        return false;
                    };
                    pending.push(body);
                }
                Syntax::Node { kind, args, .. } => {
                    let Some(rule) = rules.get(kind) else {
                        return false;
                    };
                    if !rule.is_notation() || !rule.fallbacks.is_empty() || !exported(kind) {
                        return false;
                    }
                    has_operator = true;
                    // Both mixfix and identPrec record direct operands in
                    // parser order. Consume each path exactly once.
                    let mut variables = rule.variables.iter().peekable();
                    for (index, arg) in args.iter().enumerate() {
                        if variables
                            .next_if(|(path, _)| path.as_slice() == [index])
                            .is_some()
                        {
                            pending.push(arg);
                        } else if !matches!(arg, Syntax::Atom { .. }) {
                            return false;
                        }
                    }
                    if variables.next().is_some() {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        has_operator && operands.is_empty()
    }
}

impl FileGrammar {
    /// Validate conversions in the declaration's parser scope and retain the pin's
    /// grouping of standalone macro_rules alternatives by first occurrence of their kind.
    pub fn macro_command_requirements(
        &self,
        command: &Syntax,
        builtin: &dyn Fn(&Name) -> Option<MacroBuiltin>,
    ) -> Result<(ScalarMacroCoercions, Vec<MacroRuleRegistration>), &'static str> {
        macro_body::macro_command_requirements(Some(self), command, builtin)
    }
}
mod macro_rules;
mod modules;
mod pattern_choices;
mod quotation;
mod scoped_rules;
pub use scoped_rules::{TemplateClauseOrder, TemplateSnapshot};
mod template_dispatch;
mod unexpanders;
pub use artifacts::{ImportedSyntaxEntry, ImportedSyntaxModule};
pub use modules::NativeSyntaxModule;
pub use template_dispatch::TemplateExpansionError;
pub use unexpanders::{Notations, Unexpander, UnexpanderItem};

/// A `ParserDescr` (`Init/Prelude.lean`, `inductive ParserDescr`), one variant per constructor,
/// fields in declaration order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Descr {
    /// A parser alias with no argument (`ident`, `num`, `ppSpace`, `colGt`, …).
    Const(Name),
    /// A one-argument alias (`optional`, `many`, `group`, `atomic`, …).
    Unary(Name, Box<Descr>),
    /// A two-argument alias: `andthen` (juxtaposition) and `orelse` (`<|>`).
    Binary(Name, Box<Descr>, Box<Descr>),
    Node {
        kind: Name,
        prec: u32,
        body: Box<Descr>,
    },
    TrailingNode {
        kind: Name,
        prec: u32,
        lhs_prec: u32,
        body: Box<Descr>,
    },
    Symbol(String),
    NonReservedSymbol(String, bool),
    Cat(Name, u32),
    Parser(Name),
    NodeWithAntiquot(String, Name, Box<Descr>),
    SepBy {
        item: Box<Descr>,
        separator: String,
        parser: Box<Descr>,
        trailing: bool,
        at_least_one: bool,
    },
    UnicodeSymbol(String, String, bool),
}

/// Why a `syntax-descr` field is not a description.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DescrError(pub &'static str);

/// Descriptions nest no deeper than this; the census's deepest is far shallower.
const MAX_DESCR_DEPTH: usize = 64;
const MAX_SYNTAX_NAME_ATTEMPTS: usize = 65_536;

enum Atom<'a> {
    Open,
    Close,
    Word(&'a str),
    Text(String),
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    fn skip_spaces(&mut self) {
        while self.text[self.at..].starts_with(' ') {
            self.at += 1;
        }
    }

    fn next(&mut self) -> Result<Atom<'a>, DescrError> {
        self.skip_spaces();
        let rest = &self.text[self.at..];
        let Some(first) = rest.chars().next() else {
            return Err(DescrError("the description ends early"));
        };
        match first {
            '(' => {
                self.at += 1;
                Ok(Atom::Open)
            }
            ')' => {
                self.at += 1;
                Ok(Atom::Close)
            }
            '"' => {
                let (text, used) = json_string(rest)?;
                self.at += used;
                Ok(Atom::Text(text))
            }
            _ => {
                let used = rest.find([' ', '(', ')']).unwrap_or(rest.len());
                self.at += used;
                Ok(Atom::Word(&rest[..used]))
            }
        }
    }

    fn text(&mut self) -> Result<String, DescrError> {
        match self.next()? {
            Atom::Text(text) => Ok(text),
            _ => Err(DescrError("expected a string")),
        }
    }

    fn name(&mut self) -> Result<Name, DescrError> {
        rendered_name(&self.text()?).ok_or(DescrError("expected a name"))
    }

    fn number(&mut self) -> Result<u32, DescrError> {
        match self.next()? {
            Atom::Word(word) => word.parse().map_err(|_| DescrError("expected a number")),
            _ => Err(DescrError("expected a number")),
        }
    }

    fn flag(&mut self) -> Result<bool, DescrError> {
        match self.next()? {
            Atom::Word("true") => Ok(true),
            Atom::Word("false") => Ok(false),
            _ => Err(DescrError("expected true or false")),
        }
    }

    fn close(&mut self) -> Result<(), DescrError> {
        match self.next()? {
            Atom::Close => Ok(()),
            _ => Err(DescrError("expected `)`")),
        }
    }

    fn descr(&mut self, depth: usize) -> Result<Descr, DescrError> {
        if depth > MAX_DESCR_DEPTH {
            return Err(DescrError("the description nests too deeply"));
        }
        if !matches!(self.next()?, Atom::Open) {
            return Err(DescrError("expected `(`"));
        }
        let Atom::Word(constructor) = self.next()? else {
            return Err(DescrError("expected a constructor"));
        };
        let descr = match constructor {
            "const" => Descr::Const(self.name()?),
            "unary" => Descr::Unary(self.name()?, Box::new(self.descr(depth + 1)?)),
            "binary" => {
                let name = self.name()?;
                let left = self.descr(depth + 1)?;
                Descr::Binary(name, Box::new(left), Box::new(self.descr(depth + 1)?))
            }
            "node" => Descr::Node {
                kind: self.name()?,
                prec: self.number()?,
                body: Box::new(self.descr(depth + 1)?),
            },
            "trailingNode" => Descr::TrailingNode {
                kind: self.name()?,
                prec: self.number()?,
                lhs_prec: self.number()?,
                body: Box::new(self.descr(depth + 1)?),
            },
            "symbol" => Descr::Symbol(self.text()?),
            "nonReservedSymbol" => Descr::NonReservedSymbol(self.text()?, self.flag()?),
            "cat" => Descr::Cat(self.name()?, self.number()?),
            "parser" => Descr::Parser(self.name()?),
            "nodeWithAntiquot" => {
                let label = self.text()?;
                let kind = self.name()?;
                Descr::NodeWithAntiquot(label, kind, Box::new(self.descr(depth + 1)?))
            }
            "sepBy" | "sepBy1" => {
                let item = self.descr(depth + 1)?;
                let separator = self.text()?;
                let parser = self.descr(depth + 1)?;
                Descr::SepBy {
                    item: Box::new(item),
                    separator,
                    parser: Box::new(parser),
                    trailing: self.flag()?,
                    at_least_one: constructor == "sepBy1",
                }
            }
            "unicodeSymbol" => Descr::UnicodeSymbol(self.text()?, self.text()?, self.flag()?),
            _ => return Err(DescrError("unknown constructor")),
        };
        self.close()?;
        Ok(descr)
    }
}

/// A JSON string at the start of `text`: its value and the bytes it used.
fn json_string(text: &str) -> Result<(String, usize), DescrError> {
    let mut out = String::new();
    let mut chars = text.char_indices().skip(1);
    while let Some((at, c)) = chars.next() {
        match c {
            '"' => return Ok((out, at + 1)),
            '\\' => match chars.next().map(|(_, c)| c) {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('/') => out.push('/'),
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some('b') => out.push('\u{8}'),
                Some('f') => out.push('\u{c}'),
                Some('u') => {
                    let hex: String = (0..4)
                        .filter_map(|_| chars.next().map(|(_, c)| c))
                        .collect();
                    let code = u32::from_str_radix(&hex, 16)
                        .map_err(|_| DescrError("a \\u escape needs four hex digits"))?;
                    out.push(
                        char::from_u32(code).ok_or(DescrError("a \\u escape is a surrogate"))?,
                    );
                }
                _ => return Err(DescrError("an unknown string escape")),
            },
            c => out.push(c),
        }
    }
    Err(DescrError("an unterminated string"))
}

impl Descr {
    /// A choice of named syntax abbreviations has no enclosing syntax node.
    /// Logical data uses constant references, executable data their expansions.
    pub fn is_parser_choice(&self, expanded: bool) -> bool {
        if !matches!(self, Self::Binary(..)) {
            return false;
        }
        let mut pending = vec![self];
        while let Some(item) = pending.pop() {
            match item {
                Self::Binary(op, left, right) if simple(op).as_deref() == Some("orelse") => {
                    pending.push(right);
                    pending.push(left);
                }
                Self::Parser(name) if !expanded && !name.is_anonymous() => {}
                Self::NodeWithAntiquot(_, kind, _) if expanded && !kind.is_anonymous() => {}
                _ => return false,
            }
        }
        true
    }

    /// Parse one description as `gen_grammar_census.lean`'s `descrRepr` prints it.
    pub fn parse(text: &str) -> Result<Descr, DescrError> {
        let mut reader = Reader { text, at: 0 };
        let descr = reader.descr(0)?;
        reader.skip_spaces();
        if reader.at != text.len() {
            return Err(DescrError("text after the description"));
        }
        Ok(descr)
    }

    /// The tokens the compiled parser adds to the token table (`ParserInfo.collectTokens`):
    /// every symbol, both spellings of a unicode symbol, and never a non-reserved symbol.
    fn collect_tokens(&self, out: &mut BTreeSet<String>) {
        let mut pending = vec![self];
        while let Some(descr) = pending.pop() {
            match descr {
                Descr::Symbol(text) => {
                    out.insert(text.trim().to_string());
                }
                Descr::UnicodeSymbol(text, ascii, _) => {
                    out.insert(text.trim().to_string());
                    out.insert(ascii.trim().to_string());
                }
                Descr::Unary(_, body)
                | Descr::Node { body, .. }
                | Descr::TrailingNode { body, .. }
                | Descr::NodeWithAntiquot(_, _, body) => pending.push(body),
                Descr::Binary(_, left, right) => {
                    pending.push(left);
                    pending.push(right);
                }
                Descr::SepBy { item, parser, .. } => {
                    pending.push(item);
                    pending.push(parser);
                }
                Descr::Const(_)
                | Descr::NonReservedSymbol(..)
                | Descr::Cat(..)
                | Descr::Parser(_) => {}
            }
        }
    }
}

impl std::fmt::Display for Descr {
    /// The census's own spelling (`descrRepr` in `gen_grammar_census.lean`).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let quote = |text: &str| {
            let mut out = String::from("\"");
            for c in text.chars() {
                match c {
                    '"' => out.push_str("\\\""),
                    '\\' => out.push_str("\\\\"),
                    '\n' => out.push_str("\\n"),
                    c => out.push(c),
                }
            }
            out.push('"');
            out
        };
        let name = |name: &Name| quote(&name.to_display_string());
        match self {
            Descr::Const(alias) => write!(f, "(const {})", name(alias)),
            Descr::Unary(alias, body) => write!(f, "(unary {} {body})", name(alias)),
            Descr::Binary(alias, left, right) => {
                write!(f, "(binary {} {left} {right})", name(alias))
            }
            Descr::Node { kind, prec, body } => write!(f, "(node {} {prec} {body})", name(kind)),
            Descr::TrailingNode {
                kind,
                prec,
                lhs_prec,
                body,
            } => write!(f, "(trailingNode {} {prec} {lhs_prec} {body})", name(kind)),
            Descr::Symbol(text) => write!(f, "(symbol {})", quote(text)),
            Descr::NonReservedSymbol(text, ident) => {
                write!(f, "(nonReservedSymbol {} {ident})", quote(text))
            }
            Descr::Cat(category, rbp) => write!(f, "(cat {} {rbp})", name(category)),
            Descr::Parser(decl) => write!(f, "(parser {})", name(decl)),
            Descr::NodeWithAntiquot(label, kind, body) => {
                write!(
                    f,
                    "(nodeWithAntiquot {} {} {body})",
                    quote(label),
                    name(kind)
                )
            }
            Descr::SepBy {
                item,
                separator,
                parser,
                trailing,
                at_least_one,
            } => write!(
                f,
                "({} {item} {} {parser} {trailing})",
                if *at_least_one { "sepBy1" } else { "sepBy" },
                quote(separator)
            ),
            Descr::UnicodeSymbol(text, ascii, preserve) => {
                write!(
                    f,
                    "(unicodeSymbol {} {} {preserve})",
                    quote(text),
                    quote(ascii)
                )
            }
        }
    }
}

/// A name as `Name.toString` prints it: components joined by `.`, a component that needs it
/// escaped in `«»`.
pub fn rendered_name(text: &str) -> Option<Name> {
    let mut name = Name::anonymous();
    let mut rest = text;
    loop {
        let component;
        let escaped_component = rest.starts_with('«');
        if let Some(escaped) = rest.strip_prefix('«') {
            let close = escaped.find('»')?;
            component = &escaped[..close];
            rest = &escaped[close + '»'.len_utf8()..];
        } else {
            let end = rest.find('.').unwrap_or(rest.len());
            component = &rest[..end];
            rest = &rest[end..];
        }
        if component.is_empty() {
            return None;
        }
        // `Name.toString` prints a numeric component as its digits, and escapes a string one
        // that reads as digits (`«0»`), so unescaped digits are a number.
        name = match component.parse::<u64>() {
            Ok(number) if !escaped_component && component.bytes().all(|b| b.is_ascii_digit()) => {
                Name::num(name, number)
            }
            _ => Name::str(name, component),
        };
        if rest.is_empty() {
            return Some(name);
        }
        rest = rest.strip_prefix('.')?;
    }
}

fn components(name: &Name) -> Vec<String> {
    let mut out = Vec::new();
    let mut cursor = name.clone();
    while !cursor.is_anonymous() {
        out.push(match cursor.leaf_view() {
            LeafView::Str(component) => component.to_string(),
            LeafView::Num(component) => component.to_string(),
            LeafView::Anonymous => break,
        });
        cursor = cursor.parent();
    }
    out.reverse();
    out
}

fn simple(name: &Name) -> Option<String> {
    match components(name).as_slice() {
        [only] => Some(only.clone()),
        _ => None,
    }
}

/// `LeadingIdentBehavior` (`Lean/Parser/Basic.lean`): whether a category reads an identifier that
/// spells one of its productions' first atoms as that production.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IdentBehavior {
    Default,
    Symbol,
    Both,
}

/// One syntax declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyntaxDecl {
    pub module: Name,
    pub decl: Name,
    /// `None` for a syntax abbreviation (`syntax x := …`), which is referenced, never run.
    pub category: Option<Name>,
    pub leading: bool,
    pub priority: u32,
    /// `None` for a `global` entry, the activating namespace for a `scoped` one.
    pub scope: Option<Name>,
    pub descr: Descr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AliasInfo {
    arity: usize,
    /// `stackSz?`: the nodes the parser pushes, `None` for the sum of its arguments'.
    stack: Option<usize>,
    auto_group: bool,
}

/// The census rows this module reads: syntax declarations with their descriptions, the parser
/// aliases, and the categories.
#[derive(Debug, Clone)]
pub struct ExtensionCensus {
    builtin_kinds: BTreeSet<Name>,
    decls: Vec<Arc<SyntaxDecl>>,
    aliases: BTreeMap<String, AliasInfo>,
    /// Actual declaration backing each registered alias; not source visibility.
    pub(crate) alias_declarations: BTreeMap<String, Name>,
    /// Builtin categories, and categories declared by a module (`None` for builtin).
    categories: BTreeMap<Name, (IdentBehavior, Option<Name>)>,
}

/// Why the census's syntax rows are unusable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtensionCensusError {
    pub line: usize,
    pub reason: String,
}

fn behavior(text: &str) -> Option<IdentBehavior> {
    match text {
        "default" => Some(IdentBehavior::Default),
        "symbol" => Some(IdentBehavior::Symbol),
        "both" => Some(IdentBehavior::Both),
        _ => None,
    }
}

type DeclaredRow = (usize, Name, Option<Name>, bool, u32, Option<Name>);

impl ExtensionCensus {
    pub fn parse(text: &str) -> Result<ExtensionCensus, ExtensionCensusError> {
        let mut declared: BTreeMap<Name, DeclaredRow> = BTreeMap::new();
        let mut descrs: BTreeMap<Name, (usize, Descr)> = BTreeMap::new();
        let mut aliases = BTreeMap::new();
        let mut alias_declarations = BTreeMap::new();
        let mut categories = BTreeMap::new();
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        let mut builtin_kinds = BTreeSet::new();
        // Most of the work, and each row's is its own.
        let described = text.lines().filter_map(|row| {
            let mut fields = row.strip_prefix("syntax-descr\t")?.split('\t').skip(2);
            fields.next().filter(|_| fields.next().is_none())
        });
        let mut described = crate::shares::read_rows(described, 32, Descr::parse).into_iter();
        for (index, row) in text.lines().enumerate() {
            let line = index + 1;
            let fail = |reason: &str| ExtensionCensusError {
                line,
                reason: reason.to_string(),
            };
            let fields: Vec<&str> = row.split('\t').collect();
            match fields.as_slice() {
                [
                    "count",
                    what @ ("init-std-syntax-descrs" | "parser-aliases" | "builtin-node-kinds"),
                    n,
                ] => {
                    counts.insert(what, n.parse().map_err(|_| fail("a count is a numeral"))?);
                }
                ["builtin-node-kind", name] => {
                    let kind = rendered_name(name).ok_or_else(|| fail("builtin syntax kind"))?;
                    if !builtin_kinds.insert(kind) {
                        return Err(fail("a builtin syntax kind appears twice"));
                    }
                }
                [
                    "syntax-decl",
                    module,
                    decl,
                    category,
                    position,
                    priority,
                    _,
                    _,
                    scope,
                    _,
                ] => {
                    if *position == "parser-attribute" {
                        continue;
                    }
                    let module = rendered_name(module).ok_or_else(|| fail("module name"))?;
                    let decl = rendered_name(decl).ok_or_else(|| fail("declaration name"))?;
                    let category = match *category {
                        "-" => None,
                        category => Some(rendered_name(category).ok_or_else(|| fail("category"))?),
                    };
                    let priority = match priority.strip_prefix("prio=") {
                        Some("-") => 0,
                        Some(n) => n.parse().map_err(|_| fail("a priority is a numeral"))?,
                        None => return Err(fail("a syntax-decl row gives prio=")),
                    };
                    let scope = match *scope {
                        "global" | "-" => None,
                        scope => Some(
                            scope
                                .strip_prefix("scoped:")
                                .and_then(rendered_name)
                                .ok_or_else(|| fail("a scope is global or scoped:<ns>"))?,
                        ),
                    };
                    let leading = *position != "trailing";
                    if declared
                        .insert(
                            decl.clone(),
                            (line, module, category, leading, priority, scope),
                        )
                        .is_some()
                    {
                        return Err(fail("a syntax declaration appears twice"));
                    }
                }
                ["syntax-descr", _, decl, descr] => {
                    let decl = rendered_name(decl).ok_or_else(|| fail("declaration name"))?;
                    let descr = described
                        .next()
                        .unwrap_or_else(|| Descr::parse(descr))
                        .map_err(|DescrError(reason)| fail(reason))?;
                    if descrs.insert(decl, (line, descr)).is_some() {
                        return Err(fail("a syntax description appears twice"));
                    }
                }
                ["parser-alias", name, arity, declaration, stack, group, _] => {
                    let declaration = declaration
                        .strip_prefix("decl=")
                        .and_then(rendered_name)
                        .ok_or_else(|| fail("an alias declaration name"))?;
                    let arity = match *arity {
                        "const" => 0,
                        "unary" => 1,
                        "binary" => 2,
                        _ => return Err(fail("an alias arity is const, unary or binary")),
                    };
                    let stack = match stack.strip_prefix("stack=") {
                        Some("-") => None,
                        Some(n) => Some(n.parse().map_err(|_| fail("a stack size is a numeral"))?),
                        None => return Err(fail("a parser-alias row gives stack=")),
                    };
                    let auto_group = match group.strip_prefix("auto-group=") {
                        Some("true") => true,
                        Some("false") => false,
                        _ => return Err(fail("a parser-alias row gives auto-group=")),
                    };
                    let info = AliasInfo {
                        arity,
                        stack,
                        auto_group,
                    };
                    if aliases.insert((*name).to_string(), info).is_some() {
                        return Err(fail("a parser alias appears twice"));
                    }
                    alias_declarations.insert((*name).to_string(), declaration);
                }
                ["category", name, _, ident_behavior, _] => {
                    let name = rendered_name(name).ok_or_else(|| fail("category name"))?;
                    let ident_behavior =
                        behavior(ident_behavior).ok_or_else(|| fail("behavior"))?;
                    categories.insert(name, (ident_behavior, None));
                }
                ["module-category", module, name, _, ident_behavior, _] => {
                    let module = rendered_name(module).ok_or_else(|| fail("module name"))?;
                    let name = rendered_name(name).ok_or_else(|| fail("category name"))?;
                    let ident_behavior =
                        behavior(ident_behavior).ok_or_else(|| fail("behavior"))?;
                    categories.insert(name, (ident_behavior, Some(module)));
                }
                [tag, ..]
                    if matches!(
                        *tag,
                        "syntax-decl"
                            | "builtin-node-kind"
                            | "syntax-descr"
                            | "parser-alias"
                            | "category"
                            | "module-category"
                    ) =>
                {
                    return Err(fail("a syntax row has the wrong number of fields"));
                }
                _ => {}
            }
        }
        for (what, found) in [
            ("init-std-syntax-descrs", descrs.len()),
            ("parser-aliases", aliases.len()),
            ("builtin-node-kinds", builtin_kinds.len()),
        ] {
            if counts.get(what) != Some(&found) {
                return Err(ExtensionCensusError {
                    line: 0,
                    reason: format!(
                        "count {what} declares {:?}, rows give {found}",
                        counts.get(what)
                    ),
                });
            }
        }
        let mut decls = Vec::new();
        for (decl, (line, descr)) in descrs {
            let Some((_, module, category, leading, priority, scope)) = declared.remove(&decl)
            else {
                return Err(ExtensionCensusError {
                    line,
                    reason: "a description without its syntax-decl row".to_string(),
                });
            };
            decls.push(Arc::new(SyntaxDecl {
                module,
                decl,
                category,
                leading,
                priority,
                scope,
                descr,
            }));
        }
        if let Some((_, (line, ..))) = declared.into_iter().next() {
            return Err(ExtensionCensusError {
                line,
                reason: "a syntax declaration without its description".to_string(),
            });
        }
        Ok(ExtensionCensus {
            builtin_kinds,
            decls,
            aliases,
            alias_declarations,
            categories,
        })
    }

    pub fn decls(&self) -> &[Arc<SyntaxDecl>] {
        &self.decls
    }
}

/// The checked-in census's syntax rows, parsed once.
pub fn extension_census() -> &'static ExtensionCensus {
    static CENSUS: OnceLock<ExtensionCensus> = OnceLock::new();
    CENSUS.get_or_init(|| {
        ExtensionCensus::parse(GRAMMAR_CENSUS).unwrap_or_else(|error| {
            panic!("invariant: contracts/REFERENCE_GRAMMAR_CENSUS.txt's syntax rows are unusable: {error:?}")
        })
    })
}

/// A trailing term operator with one symbol and an optional right operand.
/// Copy, so the bounded term parser's operator stack can
/// hold it; `id` indexes the active grammar's kinds for the symbol (several when several such
/// declarations are active, as two namespaces' `~m` are under `namespace Std.DTreeMap.Raw`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ExtensionInfix {
    pub(crate) id: u32,
    pub(crate) prec: u8,
    pub(crate) lhs_prec: u16,
    /// A postfix parser completes immediately after its symbol.
    pub(crate) rhs_prec: Option<u16>,
}

impl ExtensionInfix {
    /// `infixr:p`: the left operand binds tighter, the right one admits the operator again.
    pub(crate) const fn is_right_associative(self) -> bool {
        self.lhs_prec == self.prec as u16 + 1
            && matches!(self.rhs_prec, Some(p) if p == self.prec as u16)
    }

    /// `infix:p`: neither operand admits the operator.
    pub(crate) const fn is_non_associative(self) -> bool {
        self.lhs_prec == self.prec as u16 + 1
            && matches!(self.rhs_prec, Some(p) if p == self.prec as u16 + 1)
    }
}

/// The scalar Pratt parser handles a single symbol followed by either
/// a term at a given minimum or no right operand. Share the shape check
/// with the artifact reader so every admitted operator can be dispatched.
fn trailing_operator(body: &Descr) -> Option<(&Descr, Option<u32>)> {
    let (symbol, rhs) = match body {
        Descr::Binary(alias, left, right) if simple(alias).as_deref() == Some("andthen") => {
            let Descr::Cat(category, minimum) = right.as_ref() else {
                return None;
            };
            if simple(category).as_deref() != Some("term") {
                return None;
            }
            (left.as_ref(), Some(*minimum))
        }
        symbol => (symbol, None),
    };
    matches!(symbol, Descr::Symbol(_) | Descr::UnicodeSymbol(..)).then_some((symbol, rhs))
}

/// The macro probe, scope selector and declaration parser read the same
/// command in succession. Share only its unexpanded tree, within the exact
/// immutable grammar (including doc options) that recognized it.
struct LastCommand {
    view: SourceView,
    max_steps: usize,
    parsed: crate::builtin_interpreter::CompletedCommand,
}

impl std::fmt::Debug for LastCommand {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Keep source bytes and potentially deep VM trees out of grammar dumps.
        f.debug_struct("LastCommand").finish_non_exhaustive()
    }
}

/// The complete variable inputs to `generated_interpreter` with the reference
/// base and census aliases, plus the VM's doc options. Keep the Arcs alive:
/// neither a recycled address nor an equal set in a different order matches.
struct CommandGrammar {
    decls: Vec<Arc<SyntaxDecl>>,
    tokens: TokenTable,
    behaviors: BTreeMap<Name, IdentBehavior>,
    quotations: Option<BTreeSet<Name>>,
    docs: DocOptions,
}

impl CommandGrammar {
    fn of(grammar: &ActiveGrammar) -> Self {
        Self {
            decls: grammar.command_declarations().to_vec(),
            tokens: grammar.table.clone(),
            behaviors: grammar.command_category_behaviors.clone(),
            quotations: grammar.command_quot_categories.clone(),
            docs: grammar.docs,
        }
    }

    fn matches(&self, grammar: &ActiveGrammar) -> bool {
        let decls = grammar.command_declarations();
        self.docs == grammar.docs
            && self.decls.len() == decls.len()
            && self.decls.iter().zip(decls).all(|(a, b)| Arc::ptr_eq(a, b))
            && self.behaviors == grammar.command_category_behaviors
            && self.quotations == grammar.command_quot_categories
            && self.tokens == grammar.table
    }
}

/// How much a history keeps. What does not fit is parsed again.
#[derive(Clone, Copy)]
struct HistoryLimits {
    commands: usize,
    bytes: usize,
    nodes: usize,
    /// Of the texts whose division into commands is kept, and of the ranges.
    partitions: usize,
}

impl HistoryLimits {
    /// Many builds can run at once, each with a history of its own.
    const BUILD: Self = Self {
        commands: 512,
        bytes: 64 * 1024,
        nodes: 16 * 1024,
        partitions: 128 * 1024,
    };
    const FILE: Self = Self {
        commands: 16 * 1024,
        bytes: 4 * 1024 * 1024,
        nodes: 256 * 1024,
        partitions: 8 * 1024 * 1024,
    };
}

/// A command that has been parsed without an error, and what that cost.
struct CommandTree {
    view: SourceView,
    max_steps: usize,
    syntax: Syntax,
    epilogue: ByteSpan,
    steps: usize,
}

/// The commands parsed with one grammar, by their normalized text.
struct GrammarTrees {
    grammar: CommandGrammar,
    commands: Mutex<HashMap<String, Arc<CommandTree>>>,
}

/// The commands of one file, for all threads that read it. A file is read more than once: its
/// syntax is checked as a whole, then each command is elaborated, and threads that go ahead of
/// that read it too. The tree of a command depends on nothing but its text, the grammar and the
/// limit on steps, so it does not matter who has parsed it. Whoever takes a tree from here is
/// charged the steps that parsing takes.
#[derive(Default)]
struct FileTrees {
    /// As a rule there is one. Opening a namespace seldom changes the grammar.
    grammars: Mutex<Vec<Arc<GrammarTrees>>>,
    commands: AtomicUsize,
    bytes: AtomicUsize,
    nodes: AtomicUsize,
}

impl FileTrees {
    /// A file that goes on declaring syntax has a new grammar after each declaration, and a
    /// command is seldom read with an old one again.
    const GRAMMARS: usize = 8;

    fn of(&self, grammar: &ActiveGrammar) -> Arc<GrammarTrees> {
        let mut grammars = self.grammars.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(known) = grammars
            .iter()
            .rfind(|known| known.grammar.matches(grammar))
        {
            return Arc::clone(known);
        }
        if grammars.len() == Self::GRAMMARS {
            grammars.remove(0);
        }
        let new = Arc::new(GrammarTrees {
            grammar: CommandGrammar::of(grammar),
            commands: Mutex::default(),
        });
        grammars.push(Arc::clone(&new));
        new
    }

    /// Whether there is room for one more command. It is taken if so.
    fn has_room(&self, bytes: usize, nodes: usize) -> bool {
        let most = HistoryLimits::FILE;
        let wants = [
            (&self.commands, 1, most.commands),
            (&self.bytes, bytes, most.bytes),
            (&self.nodes, nodes, most.nodes),
        ];
        // What a refused command has taken stays taken: the file is over the limit anyway.
        wants
            .into_iter()
            .all(|(taken, more, most)| taken.fetch_add(more, Ordering::Relaxed) + more <= most)
    }
}

/// One thread's way into the [`FileTrees`].
struct FileReader {
    trees: Arc<FileTrees>,
    /// The grammar that this thread asked with last. The weak link keeps the address from being
    /// used again.
    current: Option<(std::sync::Weak<ActiveGrammar>, Arc<GrammarTrees>)>,
}

impl FileReader {
    fn trees_of(&mut self, grammar: &Arc<ActiveGrammar>) -> &GrammarTrees {
        let asked = Arc::downgrade(grammar);
        let known = self.current.take().filter(|(last, _)| last.ptr_eq(&asked));
        let (_, trees) = self
            .current
            .insert(known.unwrap_or_else(|| (asked, self.trees.of(grammar))));
        trees
    }

    fn lookup(
        &mut self,
        grammar: &Arc<ActiveGrammar>,
        view: &SourceView,
        max_steps: usize,
    ) -> Option<Arc<CommandTree>> {
        let commands = &self.trees_of(grammar).commands;
        let commands = commands.lock().unwrap_or_else(PoisonError::into_inner);
        // The text has no line ends in it as they were, and those have a part in the tree.
        let tree = commands.get(view.normalized().as_str())?;
        (tree.max_steps == max_steps && tree.view == *view).then(|| Arc::clone(tree))
    }

    fn remember(&mut self, grammar: &Arc<ActiveGrammar>, nodes: usize, tree: CommandTree) {
        if !self.trees.has_room(tree.view.original_len_bytes(), nodes) {
            return;
        }
        let text = tree.view.normalized().as_str().to_owned();
        let commands = &self.trees_of(grammar).commands;
        let mut commands = commands.lock().unwrap_or_else(PoisonError::into_inner);
        commands.entry(text).or_insert_with(|| Arc::new(tree));
    }
}

/// The commands that this thread and others have parsed of the file they are reading.
#[derive(Clone)]
pub struct FileHistory(Option<Arc<FileTrees>>);

impl Default for FileHistory {
    /// The history of a file that nobody has read yet.
    fn default() -> Self {
        Self(Some(Arc::default()))
    }
}

impl FileHistory {
    /// Whether another command would be kept. What no version of the file has any more stays, so
    /// that the history of a file that keeps changing fills up.
    pub fn has_room(&self) -> bool {
        self.0.as_ref().is_some_and(|trees| {
            let most = HistoryLimits::FILE;
            trees.commands.load(Ordering::Relaxed) < most.commands
                && trees.bytes.load(Ordering::Relaxed) < most.bytes
                && trees.nodes.load(Ordering::Relaxed) < most.nodes
        })
    }

    /// The history of the file that this thread reads. It is empty, and stays so, unless the
    /// thread is in [`with_file_history`].
    pub fn of_this_thread() -> Self {
        Self(COMMAND_HISTORY.with_borrow(|slot| {
            let reader = slot.as_ref()?.file.as_ref()?;
            Some(Arc::clone(&reader.trees))
        }))
    }

    /// Run `work` on this thread as one of those that read the file.
    pub fn enter<R>(&self, work: impl FnOnce() -> R) -> R {
        match &self.0 {
            Some(trees) => with_history(CommandHistory::of_file(Arc::clone(trees)), work),
            None => work(),
        }
    }
}

struct CommandHistory {
    most: HistoryLimits,
    /// In the history of one file, its commands are here and not in `commands`.
    file: Option<FileReader>,
    current: std::sync::Weak<ActiveGrammar>,
    grammar: Option<CommandGrammar>,
    commands: BTreeMap<String, Rc<LastCommand>>,
    bytes: usize,
    nodes: usize,
    // Slicing reads a different, smaller set of grammar inputs than command
    // parsing. Keep original byte ranges across changes of the VM grammar.
    partitions: BTreeMap<Box<[u8]>, Box<[Range<usize>]>>,
    partition_bytes: usize,
}

impl CommandHistory {
    fn of_file(trees: Arc<FileTrees>) -> Self {
        Self {
            file: Some(FileReader {
                trees,
                current: None,
            }),
            ..Self::new(HistoryLimits::FILE)
        }
    }

    fn new(most: HistoryLimits) -> Self {
        Self {
            most,
            file: None,
            current: std::sync::Weak::new(),
            grammar: None,
            commands: BTreeMap::new(),
            bytes: 0,
            nodes: 0,
            partitions: BTreeMap::new(),
            partition_bytes: 0,
        }
    }

    fn lookup(
        &mut self,
        grammar: &Arc<ActiveGrammar>,
        view: &SourceView,
        max_steps: usize,
    ) -> Option<Rc<LastCommand>> {
        if self.file.is_some() {
            return None;
        }
        // Compare tables once per activation. A weak link keeps the allocation
        // identity unique without retaining its interpreter or macro expander.
        let current = Arc::downgrade(grammar);
        if !self.current.ptr_eq(&current) {
            if !self
                .grammar
                .as_ref()
                .is_some_and(|key| key.matches(grammar))
            {
                self.grammar = Some(CommandGrammar::of(grammar));
                self.commands.clear();
                self.bytes = 0;
                self.nodes = 0;
            }
            self.current = current;
        }
        // Normalized text locates a candidate. The original CRLF map and
        // exact step limit still have to agree before any reuse.
        let command = self.commands.get(view.normalized().as_str())?;
        (command.max_steps == max_steps && command.view == *view).then(|| Rc::clone(command))
    }

    fn remember(&mut self, grammar: &Arc<ActiveGrammar>, command: &Rc<LastCommand>) {
        let bytes = command.view.original_len_bytes();
        let nodes = command.parsed.tree_nodes();
        if self.file.is_some()
            || self.commands.len() >= self.most.commands
            || self.bytes + bytes > self.most.bytes
            || self.nodes + nodes > self.most.nodes
            || !self.current.ptr_eq(&Arc::downgrade(grammar))
        {
            return;
        }
        // Keep the first value for each normalized spelling. A scan beyond
        // capacity cannot evict the whole prefix before the next pass.
        let text = command.view.normalized().as_str().to_owned();
        if let std::collections::btree_map::Entry::Vacant(slot) = self.commands.entry(text) {
            slot.insert(Rc::clone(command));
            self.bytes += bytes;
            self.nodes += nodes;
        }
    }
}

thread_local! {
    static COMMAND_HISTORY: RefCell<Option<Box<CommandHistory>>> = const { RefCell::new(None) };
}

/// Ask the history of the file that this thread reads, if there is one.
fn in_file_history<R>(ask: impl FnOnce(&mut FileReader) -> Option<R>) -> Option<R> {
    COMMAND_HISTORY.with_borrow_mut(|slot| ask(slot.as_mut()?.file.as_mut()?))
}

/// Within a synchronous build, share successful unexpanded commands across
/// repeated reads under the same census grammar. Nested builds have independent
/// histories. Nothing is installed on other workers or kept after this call.
pub fn with_command_history<R>(build: impl FnOnce() -> R) -> R {
    with_history(CommandHistory::new(HistoryLimits::BUILD), build)
}

/// [`with_command_history`] for a process that checks one file: its syntax is checked as a whole
/// before its imports are admitted, and then each command is read once more to be elaborated.
/// Other threads can take part ([`FileHistory`]).
pub fn with_file_history<R>(check: impl FnOnce() -> R) -> R {
    with_history(CommandHistory::of_file(Arc::default()), check)
}

fn with_history<R>(history: CommandHistory, build: impl FnOnce() -> R) -> R {
    struct Restore(Option<Box<CommandHistory>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            COMMAND_HISTORY.with(|slot| slot.replace(self.0.take()));
        }
    }
    let _restore = Restore(COMMAND_HISTORY.with(|slot| slot.replace(Some(Box::new(history)))));
    build()
}

type PartitionResult<'a> = Result<Vec<(BytePos, &'a [u8])>, crate::DefinitionParseError>;

/// Reuse only the standalone partitioner's lexical world. In particular a
/// scoped command head can be a boundary even when its parser is inactive.
/// Interpolation can only change a run starting at a double quote. Source
/// declarations add their own heads deterministically from these same bytes.
pub(crate) fn partition_with_history<'a>(
    source: &'a [u8],
    split: impl FnOnce() -> PartitionResult<'a>,
) -> PartitionResult<'a> {
    let Some(most) =
        COMMAND_HISTORY.with_borrow(|slot| slot.as_ref().map(|history| history.most.partitions))
    else {
        return split();
    };
    // For small bodies the full token trie comparison can cost more than
    // splitting. The floor also bounds the number of retained files.
    if !(4096..=most).contains(&source.len())
        || active().is_some_and(|grammar| {
            grammar.partition_table.is_some()
                || !grammar.partition_commands.is_empty()
                || !grammar.commands.is_empty()
                || (!grammar.interpolated.is_empty() && source.contains(&b'"'))
                || &grammar.table != production_table()
        })
    {
        return split();
    }
    if let Some(commands) = COMMAND_HISTORY.with_borrow(|slot| {
        let ranges = slot.as_ref()?.partitions.get(source)?;
        Some(
            ranges
                .iter()
                .map(|range| (BytePos(range.start), &source[range.clone()]))
                .collect(),
        )
    }) {
        return Ok(commands);
    }
    // Never retain a refusal or borrow the history across a parser call.
    // The last range can end at #exit before the end of the keyed input.
    let commands = split()?;
    COMMAND_HISTORY.with_borrow_mut(|slot| {
        let bytes = source.len() + commands.len() * size_of::<Range<usize>>();
        if let Some(history) = slot
            && history.partition_bytes + bytes <= most
        {
            let ranges = commands
                .iter()
                .map(|(start, bytes)| start.0..start.0 + bytes.len())
                .collect();
            history.partitions.insert(source.into(), ranges);
            history.partition_bytes += bytes;
        }
    });
    Ok(commands)
}

/// The grammar one command is parsed under: its token table and the active declarations. Threads
/// can share it.
#[derive(Debug)]
pub struct ActiveGrammar {
    recent_commands: RecentCommands,
    census_only: bool,
    /// Lazily compiled exact builtin combinators plus this scope's descriptors.
    generated: OnceLock<
        Result<
            Arc<crate::builtin_interpreter::BuiltinInterpreter>,
            crate::builtin_interpreter::CompileError,
        >,
    >,
    /// Full command declarations for the unified registry engine when
    /// `own_syntax_only()` omits Init notations from `decls`.
    command_decls: Option<Vec<Arc<SyntaxDecl>>>,
    /// Category behaviors for `generated_interpreter` (includes Init categories
    /// under `own_syntax_only()`).
    command_category_behaviors: BTreeMap<Name, IdentBehavior>,
    /// Categories eligible for synthesized `<cat>.quot` parsers when
    /// `own_syntax_only()` is active (excludes artifact-only categories without
    /// an explicit quotation parser row).
    command_quot_categories: Option<BTreeSet<Name>>,
    category_behaviors: BTreeMap<Name, IdentBehavior>,
    table: TokenTable,
    /// Scoped artifact command heads are recognized only while slicing a file,
    /// before scope directives run. This never installs a parser or token into
    /// the active command grammar.
    partition_table: Option<TokenTable>,
    partition_commands: BTreeSet<String>,
    /// Categories introduced by native source, never guessed from a node kind.
    source_categories: BTreeSet<Name>,
    /// Categories whose quotation parser is supplied by the native source
    /// grammar or an explicit validated artifact parser row. An artifact
    /// category or token row alone does not register that parser.
    source_quotation_categories: BTreeSet<Name>,
    category_decls: BTreeMap<Name, Vec<usize>>,
    decls: Vec<Arc<SyntaxDecl>>,
    infix: BTreeMap<String, ExtensionInfix>,
    /// Each [`ExtensionInfix`]'s node kinds, the most recently added parser first.
    infix_kinds: Vec<Vec<Name>>,
    /// The infix symbols every active declaration of which outranks the default priority: on a
    /// builtin operator's token (`infix:65 (priority := high) "+" => f`), the pin's parser keeps
    /// only the higher-priority reading of the same input, so the builtin one is not read.
    overriding: BTreeSet<String>,
    /// Leading `tactic` declarations by the text of their first atom, highest priority first.
    tactics: BTreeMap<String, Vec<usize>>,
    /// Leading `term` declarations with a bounded endpoint, including closed
    /// productions below `lead`. Open-ended descriptions require `lead` or
    /// above; their final term obeys its own operand precedence. Each selected
    /// node still obeys the enclosing minimum and application precedence.
    terms: BTreeMap<String, Vec<usize>>,
    /// The atoms an `interpolatedStr` follows (`syntax "s!" interpolatedStr(term) : term`): the
    /// string after one is read by `interpolatedStrFn`, not as one string literal.
    interpolated: BTreeSet<String>,
    /// Every active declaration's node kind.
    kinds: BTreeSet<Name>,
    /// Explicit artifact kind rows, separate from parser activation: a kind
    /// registration alone must never enable a hand-written parser alternative.
    artifact_kinds: BTreeSet<Name>,
    /// Leading `term` declarations of the prefix shape `node k p (andthen (symbol s) (cat term
    /// q))` (`notation:25 "⊢ₛ " p:25`): by symbol, the kinds, operand precedence
    /// `q`, and the leading parser's own precedence `p`.
    prefixes: BTreeMap<String, (Vec<Name>, u8, u32)>,
    /// Leading `attr` declarations by the text of their first atom.
    attrs: BTreeMap<String, Vec<usize>>,
    /// Leading `command` declarations by the text of their first atom.
    commands: BTreeMap<String, Vec<usize>>,
    /// Whether the imports' syntax is entered (see [`FileGrammar::own_syntax_only`]): only then
    /// does a census declaration missing here mean the file lacks it.
    imports_entered: bool,
    /// The node kinds the header's import closure declares, entered or not; `None` where this
    /// is no file's grammar, which then has Init's. See [`declares_kind`].
    closure_kinds: Option<Arc<BTreeSet<Name>>>,
    /// The file's notation expansion, when built from a [`FileGrammar`].
    expander: Option<Expander>,
    /// The doc-comment options in effect.
    docs: DocOptions,
}

impl ActiveGrammar {
    pub(crate) fn doc_options(&self) -> DocOptions {
        self.docs
    }

    /// [`FileGrammar::visit_syntax_uses`] in the scope this grammar is for, on any thread.
    pub fn visit_syntax_uses(
        &self,
        syntax: &Syntax,
        visit: impl FnMut(&Syntax, Option<&Syntax>, Option<&Syntax>) -> bool,
    ) -> Result<(), &'static str> {
        self.expander
            .as_ref()
            .ok_or("syntax uses in a grammar of no file")?
            .visit_uses(syntax, visit)
    }

    /// Run `work` as a rehearsal with this grammar in effect, on any thread, as if `last` were the
    /// last macro scope taken: what it expands takes no scope from the file, whose next expansion
    /// is numbered as if `work` had not run. Also the last scope as `work` left it. If that is not
    /// `last`, the result has numbers in it that a later run repeats only from the same start.
    pub fn rehearse<R>(self: &Arc<Self>, last: u64, work: impl FnOnce() -> R) -> (R, u64) {
        let work = || with_grammar(self, work);
        match &self.expander {
            Some(expander) => expander.expansions.rehearse(last, work),
            None => (work(), last),
        }
    }

    fn command_declarations(&self) -> &[Arc<SyntaxDecl>] {
        self.command_decls.as_deref().unwrap_or(&self.decls)
    }

    fn matches_init_prefix(&self) -> bool {
        let ptrs = default_own_syntax_init_ptrs();
        let decls = self.command_declarations();
        !ptrs.is_empty()
            && decls.len() >= ptrs.len()
            && decls
                .iter()
                .zip(ptrs)
                .all(|(d, &ptr)| Arc::as_ptr(d) as usize == ptr)
    }

    fn remember_command(&self, command: Rc<LastCommand>) {
        // Interleaved declaration shapes can repeat after several commands.
        // Keep at most 4096 nodes and 16 KiB across the whole window. A
        // larger command can occupy the original single slot by itself.
        const WINDOW: usize = 8;
        let small = |c: &LastCommand| {
            c.view.original_len_bytes() <= u128::BITS as usize
                && c.parsed.tree_nodes() <= 4096 / WINDOW
        };
        self.recent_commands.update(|recent| {
            if !small(&command) || recent.last().is_some_and(|last| !small(last)) {
                recent.clear();
            } else if recent.len() == WINDOW {
                recent.remove(0);
            }
            recent.push(command);
        });
    }

    fn replay_command(
        &self,
        interp: &crate::builtin_interpreter::BuiltinInterpreter,
        view: &SourceView,
        max_steps: usize,
    ) -> Option<crate::builtin_interpreter::CompletedCommand> {
        self.recent_commands
            .list()
            .iter()
            .rev()
            .filter(|c| c.max_steps == max_steps)
            .find_map(|c| c.parsed.replay_rename(interp, &c.view, view))
    }

    /// The tree of a command, what follows it, and the steps that parsing it takes.
    fn command_tree(
        self: &Arc<Self>,
        view: &SourceView,
        max_steps: usize,
        file: Option<&FileGrammar>,
    ) -> Result<(Syntax, ByteSpan, usize), crate::NatDefinitionParseError> {
        // A live FileGrammar has a part in what is parsed.
        let is_kept = file.is_none() && view.original_len_bytes() <= 16 * 1024;
        if is_kept
            && let Some(tree) = in_file_history(|reader| reader.lookup(self, view, max_steps))
        {
            return Ok((tree.syntax.clone(), tree.epilogue, tree.steps));
        }
        let parsed = self.parse_command(view, max_steps, file)?;
        let (syntax, epilogue, steps) = parsed.materialize();
        let nodes = parsed.tree_nodes();
        if is_kept && nodes <= 4096 {
            in_file_history(|reader| {
                let tree = CommandTree {
                    view: view.clone(),
                    max_steps,
                    syntax: syntax.clone(),
                    epilogue,
                    steps,
                };
                reader.remember(self, nodes, tree);
                Some(())
            });
        }
        Ok((syntax, epilogue, steps))
    }

    fn parse_command(
        self: &Arc<Self>,
        view: &SourceView,
        max_steps: usize,
        file: Option<&FileGrammar>,
    ) -> Result<crate::builtin_interpreter::CompletedCommand, crate::NatDefinitionParseError> {
        // A live FileGrammar additionally resolves names in dynamic quotations
        // and nested opens. Neither read nor populate this slot on that path.
        if file.is_none()
            && let Some(last) = self.recent_commands.last()
            && last.max_steps == max_steps
            && last.view == *view
        {
            return Ok(last.parsed.clone());
        }
        let retain = file.is_none() && view.original_len_bytes() <= 16 * 1024;
        if retain
            && self.census_only
            && let Some(command) =
                COMMAND_HISTORY.with_borrow_mut(|slot| slot.as_mut()?.lookup(self, view, max_steps))
        {
            let parsed = command.parsed.clone();
            self.remember_command(command);
            return Ok(parsed);
        }
        let interp = self
            .generated_interpreter(crate::builtin_interpreter::reference_builtin_interpreter())
            .map_err(|error| crate::NatDefinitionParseError::GeneratedParser {
                at: view.to_original(BytePos(0)),
                error: crate::builtin_interpreter::ParserFailure::Description(error),
            })?;
        let replay = if retain {
            self.replay_command(&interp, view, max_steps)
        } else {
            None
        };
        let parsed = match replay {
            Some(parsed) => parsed,
            None => interp.parse_single_command_in(view, self.docs, max_steps, file)?,
        };
        // These ceilings only limit retention. Large commands still parse and
        // materialize under the same VM limits, without retaining their DAG.
        if retain && parsed.tree_nodes() <= 4096 {
            let command = Rc::new(LastCommand {
                view: view.clone(),
                max_steps,
                parsed: parsed.clone(),
            });
            if self.census_only {
                COMMAND_HISTORY.with_borrow_mut(|slot| {
                    if let Some(history) = slot {
                        history.remember(self, &command);
                    }
                });
            }
            self.remember_command(command);
        }
        Ok(parsed)
    }

    pub(crate) fn generated_interpreter(
        &self,
        base: &crate::builtin_interpreter::BuiltinInterpreter,
    ) -> Result<
        Arc<crate::builtin_interpreter::BuiltinInterpreter>,
        crate::builtin_interpreter::CompileError,
    > {
        let census = extension_census();
        let decls = self.command_declarations();
        let behaviors = &self.command_category_behaviors;
        let quot_cats = self.command_quot_categories.as_ref();
        if std::ptr::eq(
            base,
            crate::builtin_interpreter::reference_builtin_interpreter(),
        ) {
            return self
                .generated
                .get_or_init(|| {
                    // Only initialize the full ~600-decl Init base interpreter
                    // when `decls` actually starts with that exact `Arc` pointer
                    // prefix; `prelude` files with a smaller subset skip the
                    // ~150 ms compilation of the full Init base entirely.
                    let (interpreter, delta) = if self.matches_init_prefix() {
                        match default_own_syntax_init_base() {
                            Some((ptrs, interpreter))
                                if decls.len() >= ptrs.len()
                                    && decls
                                        .iter()
                                        .zip(ptrs)
                                        .all(|(d, &ptr)| Arc::as_ptr(d) as usize == ptr) =>
                            {
                                (interpreter, &decls[ptrs.len()..])
                            }
                            _ => (base, decls),
                        }
                    } else {
                        (base, decls)
                    };
                    interpreter
                        .with_active_descriptions(
                            &self.table,
                            delta,
                            behaviors,
                            &census.alias_declarations,
                            quot_cats,
                        )
                        .map(Arc::new)
                })
                .clone();
        }
        base.with_active_descriptions(
            &self.table,
            decls,
            behaviors,
            &census.alias_declarations,
            quot_cats,
        )
        .map(Arc::new)
    }
}

/// Fast (<1 ms) `Arc<SyntaxDecl>` pointer prefix of `FileGrammar::new(false, &[], None).own_syntax_only()`
/// without compiling the full ~600-decl `Init` interpreter. Used to skip
/// `default_own_syntax_init_base()` on `prelude` files whose declaration prefix
/// cannot match full `Init`.
fn default_own_syntax_init_ptrs() -> &'static [usize] {
    static PTRS: OnceLock<Vec<usize>> = OnceLock::new();
    PTRS.get_or_init(|| {
        let fg = FileGrammar::new(false, &[], None)
            .expect("invariant: the grammar census describes Init")
            .own_syntax_only();
        let grammar = fg.grammar();
        let decls = grammar.command_decls.as_deref().unwrap_or(&grammar.decls);
        decls.iter().map(|d| Arc::as_ptr(d) as usize).collect()
    })
}

/// Cached `Init` (`own_syntax_only`) base interpreter + exact `Arc<SyntaxDecl>`
/// pointer prefix so per-file grammars (`FileGrammar::declare`, `import_artifact`,
/// etc.) only compile and index their delta declarations instead of rebuilding
/// all ~600 `Init` census declarations on every mutation.
type OwnSyntaxBase = (Vec<usize>, crate::builtin_interpreter::BuiltinInterpreter);
static OWN_SYNTAX_BASE: OnceLock<Option<OwnSyntaxBase>> = OnceLock::new();

fn own_syntax_worker() -> std::thread::Builder {
    std::thread::Builder::new()
        .name("fln-default-own-init-base".to_owned())
        .stack_size(8 * 1024 * 1024)
}

fn compile_own_syntax_base() -> OwnSyntaxBase {
    let fg = FileGrammar::new(false, &[], None)
        .expect("invariant: the grammar census describes Init")
        .own_syntax_only();
    let grammar = fg.grammar();
    let decls = grammar.command_declarations();
    let ptrs = decls.iter().map(|d| Arc::as_ptr(d) as usize).collect();
    let census = extension_census();
    let interp = crate::builtin_interpreter::reference_builtin_interpreter()
        .with_active_descriptions(
            &grammar.table,
            decls,
            &grammar.command_category_behaviors,
            &census.alias_declarations,
            grammar.command_quot_categories.as_ref(),
        )
        .expect("invariant: default own-syntax Init base compiles");
    (ptrs, interp)
}

/// Use one spare worker to compile the active grammar's exact Init prefix
/// during partition. A cold builtin interpreter needs its own worker, so
/// leave that case to ordinary lazy initialization.
pub fn with_own_syntax_warmup<T>(partition: impl FnOnce() -> T) -> T {
    if OWN_SYNTAX_BASE.get().is_some()
        || !crate::builtin_interpreter::builtin_interpreter_ready()
        || !active().is_some_and(|grammar| grammar.matches_init_prefix())
    {
        return partition();
    }
    // Scope classification can itself request the interpreter. Give the
    // worker the initialization slot first so that lookup waits for the
    // same compilation instead of spawning a second helper.
    let started = std::sync::Once::new();
    std::thread::scope(|scope| {
        let worker = own_syntax_worker().spawn_scoped(scope, || {
            OWN_SYNTAX_BASE.get_or_init(|| {
                started.call_once(|| {});
                Some(compile_own_syntax_base())
            });
            // Another parser may already have initialized the base.
            started.call_once(|| {});
        });
        if worker.is_ok() {
            started.wait();
        } else {
            // As on demand, use full declarations after a refused spawn.
            // A concurrent initializer keeps its result if it got there first.
            OWN_SYNTAX_BASE.get_or_init(|| None);
        }
        partition()
    })
}

fn default_own_syntax_init_base() -> Option<&'static OwnSyntaxBase> {
    // Only the prefix cache needs this extra worker. If the OS refuses it,
    // use the full declaration path for this process, just like a prefix miss.
    // Avoid retrying the spawn for every grammar under resource pressure.
    let base = OWN_SYNTAX_BASE.get_or_init(|| {
        let worker = own_syntax_worker().spawn(compile_own_syntax_base).ok()?;
        Some(
            worker
                .join()
                .expect("default own-syntax Init base thread panicked"),
        )
    });
    base.as_ref()
}

/// Cached implicit-`Init` unified registry interpreter for standalone command
/// parses when no [`with_grammar`] scope is active.
pub(crate) fn default_init_interpreter() -> &'static crate::builtin_interpreter::BuiltinInterpreter
{
    static DEFAULT: OnceLock<crate::builtin_interpreter::BuiltinInterpreter> = OnceLock::new();
    DEFAULT.get_or_init(|| {
        std::thread::Builder::new()
            .name("fln-default-init-grammar".to_owned())
            .stack_size(8 * 1024 * 1024)
            .spawn(|| {
                let fg = FileGrammar::new(false, &[], None)
                    .expect("invariant: the grammar census describes Init");
                let grammar = fg.grammar();
                let census = extension_census();
                crate::builtin_interpreter::reference_builtin_interpreter()
                    .with_active_descriptions(
                        &grammar.table,
                        grammar.command_decls.as_deref().unwrap_or(&grammar.decls),
                        &grammar.command_category_behaviors,
                        &census.alias_declarations,
                        grammar.command_quot_categories.as_ref(),
                    )
                    .expect("invariant: default Init registry interpreter compiles")
            })
            .expect("spawn default Init interpreter init thread")
            .join()
            .expect("default Init interpreter init thread panicked")
    })
}

/// Parse one complete top-level command through the active unified registry
/// interpreter (`with_grammar` if active, otherwise implicit `Init`).
pub(crate) fn parse_active_command(
    view: &SourceView,
) -> Result<(Syntax, ByteSpan), crate::NatDefinitionParseError> {
    parse_command_in(view, None)
}

pub(crate) fn parse_command_in(
    view: &SourceView,
    file: Option<&FileGrammar>,
) -> Result<(Syntax, ByteSpan), crate::NatDefinitionParseError> {
    let max_steps = generated::remaining_steps();
    let (syntax, epilogue, steps) = if let Some(grammar) = active() {
        grammar.command_tree(view, max_steps, file)?
    } else {
        default_init_interpreter().parse_single_command(view, DocOptions::default(), max_steps)?
    };
    // Replay charges the successful VM run in full, including nested budgets.
    generated::charge_steps(steps);
    Ok((syntax, epilogue))
}

/// [`BuiltinInterpreter::next_command`](crate::builtin_interpreter::BuiltinInterpreter) with the
/// grammar in effect. `from` counts bytes of the original text.
pub(crate) fn next_active_command(
    view: &SourceView,
    from: BytePos,
    file: Option<&FileGrammar>,
) -> Result<crate::builtin_interpreter::NextCommand, crate::NatDefinitionParseError> {
    // The first half of a line end that is one byte in the view is no place of the view.
    let start = view
        .from_original(from)
        .or_else(|| view.from_original(BytePos(from.0 + 1)))
        .unwrap_or(BytePos(view.normalized().len_bytes()));
    let max_steps = generated::remaining_steps();
    let (next, steps) = match active() {
        Some(grammar) => grammar
            .generated_interpreter(crate::builtin_interpreter::reference_builtin_interpreter())
            .map_err(|error| crate::NatDefinitionParseError::GeneratedParser {
                at: from,
                error: crate::builtin_interpreter::ParserFailure::Description(error),
            })?
            .next_command(view, start, grammar.docs, max_steps, file)?,
        None => default_init_interpreter().next_command(
            view,
            start,
            DocOptions::default(),
            max_steps,
            file,
        )?,
    };
    generated::charge_steps(steps);
    Ok(next)
}

/// The options that change how a doc comment parses (`Lean.Doc.Parser.ifVerso`,
/// `ifVersoModuleDocs`): `doc.verso`, and `doc.verso.module` for a module doc where it is set.
/// `set_option … in` does not change them for the command after it: the pin parses that command
/// before the option is set (the pin keeps its doc plain, 2026-10-09).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct DocOptions {
    verso: bool,
    verso_module: Option<bool>,
}

impl DocOptions {
    /// Whether a doc comment's body (`/--`), or a module doc's (`/-!`), is read as Verso.
    pub fn verso(self, module_doc: bool) -> bool {
        match self.verso_module {
            Some(verso) if module_doc => verso,
            _ => self.verso,
        }
    }
}

/// The doc-comment options of the grammar in effect; none set outside one.
pub(crate) fn doc_options() -> DocOptions {
    active().map_or_else(DocOptions::default, |grammar| grammar.docs)
}

impl ActiveGrammar {
    fn new(
        tokens: BTreeSet<String>,
        decls: Vec<Arc<SyntaxDecl>>,
        source_categories: BTreeSet<Name>,
    ) -> ActiveGrammar {
        let mut operators: BTreeMap<String, Vec<(ExtensionInfix, Name, u32)>> = BTreeMap::new();
        let mut tactics: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut terms: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut attrs: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut commands: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut interpolated = BTreeSet::new();
        let kinds = decls
            .iter()
            .filter_map(|decl| match &decl.descr {
                Descr::Node { kind, .. } | Descr::TrailingNode { kind, .. } => Some(kind.clone()),
                _ => None,
            })
            .collect();
        let term = Name::from_components(["term"]);
        let tactic = Name::from_components(["tactic"]);
        let attr = Name::from_components(["attr"]);
        let command = Name::from_components(["command"]);
        let mut prefixes: BTreeMap<String, Vec<(Name, u8, u32, u32)>> = BTreeMap::new();
        for decl in &decls {
            if let (Some(category), true, Descr::Node { kind, prec, body }) =
                (&decl.category, decl.leading, &decl.descr)
                && *category == term
                && let Descr::Binary(andthen, left, right) = body.as_ref()
                && simple(andthen).as_deref() == Some("andthen")
                && let (Descr::Symbol(head), Descr::Cat(operand, rbp)) =
                    (left.as_ref(), right.as_ref())
                && *operand == term
                && *rbp < 256
                && !builtin_tokens().contains(head.trim())
            {
                prefixes.entry(head.trim().to_string()).or_default().push((
                    kind.clone(),
                    *rbp as u8,
                    *prec,
                    decl.priority,
                ));
            }
        }
        // Equal binding powers read the same operand. The highest-priority
        // readings survive longestMatchFn, in reverse registration order.
        // Different binding powers still require independent Pratt parses.
        let prefixes = prefixes
            .into_iter()
            .filter_map(|(symbol, entries)| {
                let (_, operand, leading, _) = entries[0];
                if entries
                    .iter()
                    .any(|(_, rbp, prec, _)| (*rbp, *prec) != (operand, leading))
                {
                    return None;
                }
                let priority = entries.iter().map(|(_, _, _, priority)| *priority).max()?;
                let kinds = entries
                    .into_iter()
                    .rev()
                    .filter_map(|(kind, _, _, prio)| (prio == priority).then_some(kind))
                    .collect();
                Some((symbol, (kinds, operand, leading)))
            })
            .collect();
        for (index, decl) in decls.iter().enumerate() {
            if let (Some(category), true, Descr::Node { body, .. }) =
                (&decl.category, decl.leading, &decl.descr)
                && *category == term
                && let Descr::Binary(andthen, left, right) = body.as_ref()
                && simple(andthen).as_deref() == Some("andthen")
                && let (Descr::Symbol(head), Descr::Unary(alias, _)) =
                    (left.as_ref(), right.as_ref())
                && simple(alias).as_deref() == Some("interpolatedStr")
            {
                interpolated.insert(head.trim().to_string());
            }
            match (&decl.category, decl.leading, &decl.descr) {
                (
                    Some(category),
                    false,
                    Descr::TrailingNode {
                        kind,
                        prec,
                        lhs_prec,
                        body,
                    },
                ) if *category == term && *prec < 256 => {
                    let Some((left, rhs_prec)) = trailing_operator(body) else {
                        continue;
                    };
                    // The operator's spellings: one symbol, or both of a unicode one
                    // (`unicode(" ≤ ", " <= ")`), each the same notation.
                    let spellings = match left {
                        Descr::Symbol(symbol) => vec![symbol.trim().to_string()],
                        Descr::UnicodeSymbol(text, ascii, _) => {
                            vec![text.trim().to_string(), ascii.trim().to_string()]
                        }
                        _ => continue,
                    };
                    for spelling in spellings {
                        if rhs_prec.is_none() && builtin_tokens().contains(spelling.as_str()) {
                            continue;
                        }
                        operators.entry(spelling).or_default().push((
                            ExtensionInfix {
                                id: 0,
                                prec: *prec as u8,
                                lhs_prec: (*lhs_prec).min(u32::from(u16::MAX)) as u16,
                                rhs_prec: rhs_prec.map(|p| p.min(u32::from(u16::MAX)) as u16),
                            },
                            kind.clone(),
                            decl.priority,
                        ));
                    }
                }
                (Some(category), true, descr) if *category == tactic => {
                    for head in heads(descr, 0) {
                        tactics.entry(head).or_default().push(index);
                    }
                }
                (Some(category), true, descr) if *category == attr => {
                    for head in heads(descr, 0) {
                        attrs.entry(head).or_default().push(index);
                    }
                }
                (Some(category), true, descr) if *category == command => {
                    for head in heads(descr, 0) {
                        commands.entry(head).or_default().push(index);
                    }
                }
                (Some(category), true, descr @ Descr::Node { prec, body, .. })
                    if *category == term
                        && leading_description_supported(*prec, body, &source_categories) =>
                {
                    // A named syntax abbreviation keeps `lead` as the default precedence even
                    // when its resolved description ends in an atom (`elabSyntax`). Its node
                    // still obeys the separate application and category precedence checks.
                    // A head that is a builtin token may also start a builtin term parser
                    // (`{` the structure instance, beside `«term{_}»`), which the pin runs too and
                    // which is not run here: such a notation is left to the hand grammar.
                    for head in heads(descr, 0) {
                        if !builtin_tokens().contains(head.as_str()) {
                            terms.entry(head).or_default().push(index);
                        }
                    }
                }
                _ => {}
            }
        }
        for candidates in tactics.values_mut() {
            candidates.sort_by_key(|&index| std::cmp::Reverse(decls[index].priority));
        }
        // Operators sharing a symbol and precedences read the same input, and the pin's
        // `longestMatchFn` keeps every one: a `choice` node whose alternatives come in the
        // trailing table's order, the most recently added first (`addTrailingParser` conses).
        // Different precedences would parse differently, which is not built here.
        let mut infix = BTreeMap::new();
        let mut infix_kinds = Vec::new();
        let mut overriding = BTreeSet::new();
        for (symbol, entries) in operators {
            let (first, _, _) = entries[0];
            if entries.iter().any(|(entry, _, _)| {
                (entry.prec, entry.lhs_prec, entry.rhs_prec)
                    != (first.prec, first.lhs_prec, first.rhs_prec)
            }) {
                continue;
            }
            // Equal binding powers consume the same input, so the pin keeps
            // only the highest parser priority. Lower-priority readings must
            // never be offered to elaboration as fallback alternatives.
            let priority = entries
                .iter()
                .map(|(_, _, priority)| *priority)
                .max()
                .expect("an operator has a declaration");
            let entries: Vec<_> = entries
                .into_iter()
                .filter(|(_, _, prio)| *prio == priority)
                .collect();
            if priority > DEFAULT_PRIORITY {
                overriding.insert(symbol.clone());
            }
            infix.insert(
                symbol,
                ExtensionInfix {
                    id: infix_kinds.len() as u32,
                    ..first
                },
            );
            infix_kinds.push(entries.into_iter().rev().map(|(_, kind, _)| kind).collect());
        }
        let mut category_decls: BTreeMap<Name, Vec<usize>> = BTreeMap::new();
        for (index, decl) in decls.iter().enumerate() {
            if let Some(category) = &decl.category {
                category_decls
                    .entry(category.clone())
                    .or_default()
                    .push(index);
            }
        }
        let behaviors: BTreeMap<Name, IdentBehavior> = extension_census()
            .categories
            .iter()
            .map(|(name, (behavior, _))| (name.clone(), *behavior))
            .collect();
        ActiveGrammar {
            recent_commands: RecentCommands::default(),
            census_only: false,
            generated: OnceLock::new(),
            command_decls: None,
            command_category_behaviors: behaviors.clone(),
            command_quot_categories: None,
            category_behaviors: behaviors,
            category_decls,
            table: TokenTable::from_tokens(tokens),
            partition_table: None,
            partition_commands: BTreeSet::new(),
            source_categories,
            source_quotation_categories: BTreeSet::new(),
            decls,
            infix,
            infix_kinds,
            overriding,
            tactics,
            terms,
            interpolated,
            kinds,
            artifact_kinds: BTreeSet::new(),
            prefixes,
            attrs,
            commands,
            imports_entered: true,
            closure_kinds: None,
            expander: None,
            docs: DocOptions::default(),
        }
    }

    pub fn table(&self) -> &TokenTable {
        &self.table
    }

    /// Whether an explicit artifact kind row is active in this lexical scope.
    /// This is registration metadata, not evidence of an installed parser.
    pub fn is_registered_artifact_kind(&self, kind: &Name) -> bool {
        self.artifact_kinds.contains(kind)
    }
}

/// Known first atoms, whether input may be omitted, and whether the atoms cover
/// every possible start. Native dispatch retains useful known alternatives;
/// artifact admission additionally requires complete, supported dispatch.
#[derive(Default)]
struct DescriptionHeads {
    atoms: Vec<String>,
    nullable: bool,
    complete: bool,
}

fn description_heads(descr: &Descr, depth: usize, allow_non_reserved: bool) -> DescriptionHeads {
    if depth > MAX_DESCR_DEPTH {
        return DescriptionHeads::default();
    }
    let atom = |atoms, complete| DescriptionHeads {
        atoms,
        nullable: false,
        complete,
    };
    let empty = || DescriptionHeads {
        atoms: Vec::new(),
        nullable: true,
        complete: true,
    };
    let child = |body| description_heads(body, depth + 1, allow_non_reserved);
    match descr {
        Descr::Symbol(text) => atom(vec![text.trim().to_string()], true),
        Descr::NonReservedSymbol(text, include_ident) => atom(
            vec![text.trim().to_string()],
            allow_non_reserved && !*include_ident,
        ),
        Descr::UnicodeSymbol(text, ascii, _) => atom(
            vec![text.trim().to_string(), ascii.trim().to_string()],
            true,
        ),
        Descr::Const(name) => match simple(name).as_deref() {
            Some(alias)
                if no_input(alias) || matches!(alias, "noWs" | "ws" | "linebreak" | "lineEq") =>
            {
                empty()
            }
            _ => DescriptionHeads::default(),
        },
        Descr::Node { body, .. } | Descr::NodeWithAntiquot(_, _, body) => child(body),
        Descr::Unary(name, body) if input_wrapper(name) => child(body),
        Descr::Unary(name, body) => match simple(name).as_deref() {
            Some("optional" | "many") => {
                let mut first = child(body);
                first.nullable = true;
                first
            }
            Some("many1") => child(body),
            // Lean's lookahead preserves its operand's first-token metadata.
            // Rewinding successful input does not make it an empty dispatch
            // prefix, and failures may still consume the operand's input.
            Some("lookahead") => child(body),
            Some("notFollowedBy") => empty(),
            _ => DescriptionHeads::default(),
        },
        Descr::Binary(name, left, right) => match simple(name).as_deref() {
            Some("andthen") => {
                let mut first = child(left);
                if first.nullable {
                    let next = child(right);
                    first.atoms.extend(next.atoms);
                    first.nullable = next.nullable;
                    first.complete &= next.complete;
                }
                first
            }
            Some("orelse") => {
                let mut first = child(left);
                let next = child(right);
                first.atoms.extend(next.atoms);
                first.nullable |= next.nullable;
                first.complete &= next.complete;
                first
            }
            _ => DescriptionHeads::default(),
        },
        Descr::SepBy {
            item, at_least_one, ..
        } => {
            let mut first = child(item);
            // A nullable element can expose separator input too; it is not a
            // complete dispatch description, and admission rejects it later.
            first.complete &= !first.nullable;
            first.nullable |= !*at_least_one;
            first
        }
        _ => DescriptionHeads::default(),
    }
}

/// The atoms a description can start with, including nullable prefixes.
fn heads(descr: &Descr, depth: usize) -> Vec<String> {
    description_heads(descr, depth, true).atoms
}

/// The builtin token table (`builtinTokenTable`): every token some builtin parser reads.
fn builtin_tokens() -> &'static BTreeSet<&'static str> {
    static TOKENS: OnceLock<BTreeSet<&'static str>> = OnceLock::new();
    TOKENS.get_or_init(|| reference_census().builtin_tokens().collect())
}

/// `andthen (symbol s) (cat term q)` with `q` at `arg` or above (`prefix:max "√" => f`, which
/// `expandMixfix` makes `notation:max "√" arg:max`): its operand is one argument, so it reads as an
/// atom does.
fn symbol_then_argument(body: &Descr) -> bool {
    matches!(body, Descr::Binary(andthen, left, right)
        if simple(andthen).as_deref() == Some("andthen")
            && matches!(left.as_ref(), Descr::Symbol(_))
            && matches!(right.as_ref(), Descr::Cat(category, prec)
                if simple(category).as_deref() == Some("term") && *prec >= 1023))
}

/// Description routing is shared with artifact admission and shared-head
/// compatibility. Every optional endpoint needs both its present and absent
/// readings accounted for before the declaration reaches this route.
fn leading_description_supported(
    precedence: u32,
    body: &Descr,
    source_categories: &BTreeSet<Name>,
) -> bool {
    ends_with_atom(body, 0, source_categories)
        || (precedence >= LEAD_PREC
            && (ends_with_term(body, 0)
                || symbol_then_argument(body)
                || ends_with_optional_term(body, 0, source_categories)))
}

/// Whether every input `descr` reads has an atom-bounded endpoint. An argument-
/// precedence term has the same boundary: `Run::term_end` reads one complete
/// atom or bracketed term, not the remaining enclosing expression. A registered
/// custom category owns its endpoint too: its bounded Pratt reader returns the
/// consumed position before the enclosing term resumes application or operators.
fn ends_with_atom(descr: &Descr, depth: usize, source_categories: &BTreeSet<Name>) -> bool {
    if depth > MAX_DESCR_DEPTH {
        return false;
    }
    match descr {
        Descr::Symbol(_) | Descr::NonReservedSymbol(..) | Descr::UnicodeSymbol(..) => true,
        // Token parsers have a bounded endpoint too, including their complete
        // antiquotation when quoted. They do not greedily consume a trailing
        // term. Keep the enclosing node's precedence/application checks.
        Descr::Const(name) => matches!(
            simple(name).as_deref(),
            Some("ident" | "num" | "str" | "char" | "scientific" | "name")
        ),
        // This applies to the final argument of a whole sequence, not just
        // `symbol_then_argument`'s one-argument spelling. Without it a valid
        // two-argument macro is registered but never offered to the parser.
        Descr::Cat(category, prec) => {
            source_categories.contains(category)
                || (simple(category).as_deref() == Some("term") && *prec >= 1023)
        }
        Descr::Node { body, .. } | Descr::NodeWithAntiquot(_, _, body) => {
            ends_with_atom(body, depth + 1, source_categories)
        }
        Descr::Unary(name, body) if input_wrapper(name) => {
            ends_with_atom(body, depth + 1, source_categories)
        }
        // An interpolated string ends with its closing chunk.
        Descr::Unary(name, _) if simple(name).as_deref() == Some("interpolatedStr") => true,
        Descr::Binary(name, left, right) => match simple(name).as_deref() {
            Some("andthen") => ends_with_atom(right, depth + 1, source_categories),
            Some("orelse") => {
                ends_with_atom(left, depth + 1, source_categories)
                    && ends_with_atom(right, depth + 1, source_categories)
            }
            _ => false,
        },
        _ => false,
    }
}

/// A leading syntax with a final term owns that term through the enclosing
/// expression's end (for example `bodyFn x => x + 1`). `Run` still applies its
/// category precedence and delimiter boundaries, including a closing `)`.
fn ends_with_term(descr: &Descr, depth: usize) -> bool {
    if depth > MAX_DESCR_DEPTH {
        return false;
    }
    match descr {
        Descr::Cat(category, _) => simple(category).as_deref() == Some("term"),
        Descr::Node { body, .. } | Descr::NodeWithAntiquot(_, _, body) => {
            ends_with_term(body, depth + 1)
        }
        Descr::Unary(name, body) if input_wrapper(name) => ends_with_term(body, depth + 1),
        Descr::Binary(name, left, right) => match simple(name).as_deref() {
            Some("andthen") => ends_with_term(right, depth + 1),
            Some("orelse") => ends_with_term(left, depth + 1) && ends_with_term(right, depth + 1),
            _ => false,
        },
        _ => false,
    }
}

/// A mandatory atom-bounded prefix can end immediately or read an optional
/// term-ending tail, as in `"body!" ("with " term)?`. The present case owns the
/// remaining expression just like `ends_with_term`, so this route requires
/// `lead` precedence. Do not make `optional` an endpoint-preserving wrapper:
/// `term ("done")?` has an open endpoint when the final token is absent.
fn ends_with_optional_term(
    descr: &Descr,
    depth: usize,
    source_categories: &BTreeSet<Name>,
) -> bool {
    if depth > MAX_DESCR_DEPTH {
        return false;
    }
    match descr {
        Descr::Node { body, .. } | Descr::NodeWithAntiquot(_, _, body) => {
            ends_with_optional_term(body, depth + 1, source_categories)
        }
        Descr::Unary(name, body) if input_wrapper(name) => {
            ends_with_optional_term(body, depth + 1, source_categories)
        }
        Descr::Binary(name, left, right) if simple(name).as_deref() == Some("andthen") => {
            (ends_with_atom(left, depth + 1, source_categories)
                && matches!(right.as_ref(), Descr::Unary(alias, body)
                    if simple(alias).as_deref() == Some("optional")
                        && ends_with_term(body, depth + 2)))
                || ends_with_optional_term(right, depth + 1, source_categories)
        }
        _ => false,
    }
}

/// Wrappers that preserve the input's head and endpoint. Unlike a transparent
/// alias, `group` still produces its own syntax node in `Run::unary`.
fn input_wrapper(name: &Name) -> bool {
    transparent(name) || simple(name).as_deref() == Some("group")
}

/// The one-argument aliases that only shape pretty-printing, positions or backtracking: their
/// argument's syntax is theirs, unchanged.
fn transparent(name: &Name) -> bool {
    matches!(
        simple(name).as_deref(),
        Some(
            "atomic"
                | "patternIgnore"
                | "ppGroup"
                | "ppIndent"
                | "ppDedent"
                | "ppDedentIfGrouped"
                | "ppRealFill"
                | "ppRealGroup"
                | "withPosition"
                | "withoutPosition"
                | "withoutForbidden"
        )
    )
}

/// What one scope's trailing and leading tables hold beyond the imported global entries, in the
/// order it was added: the pin's tables are lists that `addParser` conses onto, so when several
/// parsers read the same input, the order of `choice`'s alternatives is this order reversed.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Trail {
    /// `activateScoped ns`: the imported entries for `ns`, then the file's own declared before
    /// this activation (indices below the count).
    Namespace(Name, usize, usize),
    /// A declaration of this file, added where it was declared.
    Decl(usize),
}

#[derive(Debug, Clone)]
pub(crate) struct FileScope {
    namespace: Name,
    trail: Vec<Trail>,
    opens: Vec<Name>,
    open_exclusions: BTreeMap<usize, BTreeSet<Name>>,
    docs: DocOptions,
}

/// The scopes that a command of a file is in ([`FileGrammar::scopes_after`]).
pub struct FileScopes(Vec<FileScope>);

/// How many scopes a `section` or an `end` of this name opens or closes.
fn scopes_of(name: Option<&Name>) -> usize {
    name.map_or(1, |name| components(name).len().max(1))
}

impl FileScope {
    fn excludes(&self, position: usize, name: &Name) -> bool {
        self.open_exclusions
            .get(&position)
            .is_some_and(|names| names.contains(name))
    }

    fn is_active(&self, namespace: &Name) -> bool {
        self.trail
            .iter()
            .any(|entry| matches!(entry, Trail::Namespace(active, ..) if active == namespace))
    }
}

/// A parser declaration is invalid, or uses syntax the native grammar cannot translate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GrammarDeclarationError {
    DuplicateCategory(Name),
    NameSearchLimit { limit: usize },
    Unsupported(&'static str),
}

impl From<&'static str> for GrammarDeclarationError {
    fn from(feature: &'static str) -> Self {
        Self::Unsupported(feature)
    }
}

/// One file's syntax state: what its imports declare, what it has declared so far, and which
/// scoped namespaces its commands have activated.
pub struct FileGrammar {
    module: Option<Name>,
    base_tokens: BTreeSet<String>,
    imported: Vec<Arc<SyntaxDecl>>,
    /// Native source imports have both descriptions and expansions. They remain
    /// active when `own_syntax_only` omits the census's expansion-less parsers.
    native_imported: Vec<Arc<SyntaxDecl>>,
    native_scoped: BTreeMap<Name, Vec<Arc<SyntaxDecl>>>,
    native_abbreviations: BTreeSet<Name>,
    native_categories: BTreeSet<Name>,
    /// Receipt-bound artifact descriptions and their independently journaled
    /// tokens/kinds. These are never census entries or native source exports.
    artifact: artifacts::ArtifactGrammar,
    /// Inherited suffix length per native syntax kind. Source registrations
    /// prepend to it; exports retain only the file's own prefix, so diamond
    /// imports do not replay a dependency's macros as new registrations.
    native_rule_counts: BTreeMap<Name, usize>,
    /// Earlier physical parser keys with a checked source projection and no
    /// compiled macro registrations in the imported closure. Their parser
    /// rows are installed separately in the ordinary artifact journal order.
    artifact_macro_keys: BTreeMap<Name, Arc<SyntaxDecl>>,
    scoped: BTreeMap<Name, Vec<Arc<SyntaxDecl>>>,
    scoped_tokens: BTreeMap<Name, BTreeSet<String>>,
    /// The file's own `scoped` declarations, by namespace, indices into `declared`.
    scoped_declared: BTreeMap<Name, Vec<usize>>,
    categories: BTreeMap<Name, IdentBehavior>,
    abbreviations: BTreeMap<Name, Descr>,
    /// Declaration names taken by an imported or earlier syntax declaration (`elabSyntax`'s
    /// fresh-name loop checks the environment for them).
    constants: BTreeSet<Name>,
    declared: Vec<Arc<SyntaxDecl>>,
    // Unlike nodeWithAntiquot, an expanded choice carries no owner name.
    // Keep the original references for declarations that used one.
    choice_sources: BTreeMap<Name, (Arc<SyntaxDecl>, Descr)>,
    local_declared: BTreeSet<Name>,
    declared_categories: BTreeMap<Name, IdentBehavior>,
    native_export_refusal: Option<&'static str>,
    /// Tokens declared other than by a parser: a declared category's quotation opener.
    declared_tokens: BTreeSet<String>,
    /// Bumped by every declaration, so a cached grammar never outlives one.
    generation: usize,
    /// What the file's notations expand to, by node kind.
    rules: Arc<BTreeMap<Name, Arc<NotationRule>>>,
    /// Clause-aligned scope depths for kinds with local registrations. Global
    /// and imported clauses have no depth and survive closing a local scope.
    local_rule_depths: BTreeMap<Name, Vec<Option<usize>>>,
    /// Clause-aligned namespace visibility and registration epochs.
    rule_scopes: BTreeMap<Name, Vec<scoped_rules::RuleScope>>,
    /// Syntax kinds dispatched by an explicitly bound imported MacroM registry.
    /// This does not install parsers or authorize an executable macro body.
    runtime_macro_kinds: BTreeSet<Name>,
    runtime_macro_namespaces: BTreeSet<Name>,
    initial_macro_scopes: BTreeSet<Name>,
    /// Imported string interpolation whose native expansion is implemented below. The syntax
    /// still comes from the census and is available only through its declaring module.
    interpolation_kinds: Arc<BTreeSet<Name>>,
    /// Imported `scoped syntax` declarations whose native expansion is implemented in
    /// `scoped_expansions`. Activated on `open` / `namespace` and gated on admitted modules.
    scoped_expansion_kinds: Arc<BTreeSet<Name>>,
    /// Expansions made so far, shared with every grammar built from this file: each takes the
    /// next macro scope.
    expansions: MacroScopes,
    /// Whether the imports' syntax is entered, or only the file's own ([`Self::own_syntax_only`]).
    imports_entered: bool,
    /// The node kinds the import closure declares, whether or not they are entered.
    closure_kinds: Arc<BTreeSet<Name>>,
    scopes: Vec<FileScope>,
    cache: RefCell<GrammarCache>,
}

/// Grammars already built, by the trail and the declaration generation they were built for.
type GrammarCache = BTreeMap<(Vec<Trail>, DocOptions, usize), Arc<ActiveGrammar>>;

impl Clone for FileGrammar {
    /// Snapshot declarations, lexical scopes and hygiene independently. Cached
    /// active grammars contain expanders bound to the original scope counter,
    /// so the snapshot rebuilds those derived views on demand.
    fn clone(&self) -> Self {
        Self {
            module: self.module.clone(),
            base_tokens: self.base_tokens.clone(),
            imported: self.imported.clone(),
            native_imported: self.native_imported.clone(),
            native_scoped: self.native_scoped.clone(),
            native_abbreviations: self.native_abbreviations.clone(),
            native_categories: self.native_categories.clone(),
            artifact: self.artifact.clone(),
            native_rule_counts: self.native_rule_counts.clone(),
            artifact_macro_keys: self.artifact_macro_keys.clone(),
            scoped: self.scoped.clone(),
            scoped_tokens: self.scoped_tokens.clone(),
            scoped_declared: self.scoped_declared.clone(),
            categories: self.categories.clone(),
            abbreviations: self.abbreviations.clone(),
            constants: self.constants.clone(),
            declared: self.declared.clone(),
            choice_sources: self.choice_sources.clone(),
            local_declared: self.local_declared.clone(),
            declared_categories: self.declared_categories.clone(),
            native_export_refusal: self.native_export_refusal,
            declared_tokens: self.declared_tokens.clone(),
            generation: self.generation,
            rules: Arc::clone(&self.rules),
            local_rule_depths: self.local_rule_depths.clone(),
            rule_scopes: self.rule_scopes.clone(),
            runtime_macro_kinds: self.runtime_macro_kinds.clone(),
            runtime_macro_namespaces: self.runtime_macro_namespaces.clone(),
            initial_macro_scopes: self.initial_macro_scopes.clone(),
            interpolation_kinds: Arc::clone(&self.interpolation_kinds),
            scoped_expansion_kinds: Arc::clone(&self.scoped_expansion_kinds),
            expansions: MacroScopes::taken(self.expansions.get()),
            imports_entered: self.imports_entered,
            closure_kinds: Arc::clone(&self.closure_kinds),
            scopes: self.scopes.clone(),
            cache: RefCell::new(BTreeMap::new()),
        }
    }
}

/// Only the census projection can be shared across files. Cloning gives each
/// file its own editable collections while retaining the census declarations
/// in order and the immutable kind sets.
#[derive(Clone)]
struct CensusGrammar {
    base_tokens: BTreeSet<String>,
    imported: Vec<Arc<SyntaxDecl>>,
    scoped: BTreeMap<Name, Vec<Arc<SyntaxDecl>>>,
    scoped_tokens: BTreeMap<Name, BTreeSet<String>>,
    categories: BTreeMap<Name, IdentBehavior>,
    abbreviations: BTreeMap<Name, Descr>,
    constants: BTreeSet<Name>,
    interpolation_kinds: Arc<BTreeSet<Name>>,
    scoped_expansion_kinds: Arc<BTreeSet<Name>>,
    closure_kinds: Arc<BTreeSet<Name>>,
}

impl CensusGrammar {
    fn for_header(prelude: bool, imports: &[Name]) -> Result<Self, UnknownModule> {
        if prelude || !reference_census().within_init(imports) {
            return Self::build(prelude, imports);
        }
        // One fixed closure, including when all user imports were filtered
        // out by new_with_census_imports. Never retain a caller's module.
        static INIT: OnceLock<Result<CensusGrammar, UnknownModule>> = OnceLock::new();
        INIT.get_or_init(|| Self::build(false, &[])).clone()
    }

    fn build(prelude: bool, imports: &[Name]) -> Result<Self, UnknownModule> {
        let tokens = reference_census();
        let closure = tokens.closure(prelude, imports)?;
        let census = extension_census();
        let mut imported = Vec::new();
        let mut scoped: BTreeMap<Name, Vec<Arc<SyntaxDecl>>> = BTreeMap::new();
        let mut scoped_tokens: BTreeMap<Name, BTreeSet<String>> = BTreeMap::new();
        let mut abbreviations = BTreeMap::new();
        let mut constants = BTreeSet::new();
        for decl in &census.decls {
            if !closure.contains(&decl.module) {
                continue;
            }
            constants.insert(decl.decl.clone());
            if decl.category.is_none() {
                abbreviations.insert(decl.decl.clone(), decl.descr.clone());
                continue;
            }
            match &decl.scope {
                None => imported.push(Arc::clone(decl)),
                Some(namespace) => {
                    scoped
                        .entry(namespace.clone())
                        .or_default()
                        .push(Arc::clone(decl));
                    scoped_tokens.entry(namespace.clone()).or_default().extend(
                        tokens
                            .scoped_tokens(&decl.module, namespace)
                            .map(str::to_string),
                    );
                }
            }
        }
        let categories = census
            .categories
            .iter()
            .filter(|(_, (_, module))| {
                module
                    .as_ref()
                    .is_none_or(|module| closure.contains(module))
            })
            .map(|(name, (ident_behavior, _))| (name.clone(), *ident_behavior))
            .collect();
        let interpolation_kinds = imported
            .iter()
            .filter(|decl| {
                decl.module == Name::from_components(["Init", "Data", "ToString", "Macro"])
                    && decl.decl == Name::from_components(["termS!_"])
            })
            .filter_map(|decl| match &decl.descr {
                Descr::Node { kind, .. } => Some(kind.clone()),
                _ => None,
            })
            .collect();
        let scoped_expansion_kinds = scoped
            .values()
            .flatten()
            .filter(|decl| scoped_expansions::is_supported(&decl.module, &decl.decl))
            .map(|decl| decl.decl.clone())
            .collect();
        // A syntax declaration's name is its node kind, leading (`node`) or trailing
        // (`trailingNode`, as `xs[i]`'s is).
        let closure_kinds = imported
            .iter()
            .chain(scoped.values().flatten())
            .map(|decl| decl.decl.clone())
            .collect();
        Ok(Self {
            base_tokens: tokens.tokens_for(prelude, imports)?,
            imported,
            scoped,
            scoped_tokens,
            categories,
            abbreviations,
            constants,
            interpolation_kinds: Arc::new(interpolation_kinds),
            scoped_expansion_kinds: Arc::new(scoped_expansion_kinds),
            closure_kinds: Arc::new(closure_kinds),
        })
    }
}

impl FileGrammar {
    /// The state at the top of a file with this header. `module`, the file's own module name,
    /// names its `local` syntax (`mkPrivateName`); without it a `local` declaration is refused.
    pub fn new(
        prelude: bool,
        imports: &[Name],
        module: Option<Name>,
    ) -> Result<FileGrammar, UnknownModule> {
        let census = CensusGrammar::for_header(prelude, imports)?;
        Ok(FileGrammar {
            module,
            base_tokens: census.base_tokens,
            imported: census.imported,
            native_imported: Vec::new(),
            native_scoped: BTreeMap::new(),
            native_abbreviations: BTreeSet::new(),
            native_categories: BTreeSet::new(),
            artifact: artifacts::ArtifactGrammar::default(),
            native_rule_counts: BTreeMap::new(),
            artifact_macro_keys: BTreeMap::new(),
            scoped: census.scoped,
            scoped_tokens: census.scoped_tokens,
            scoped_declared: BTreeMap::new(),
            categories: census.categories,
            abbreviations: census.abbreviations,
            constants: census.constants,
            declared: Vec::new(),
            choice_sources: BTreeMap::new(),
            local_declared: BTreeSet::new(),
            declared_categories: BTreeMap::new(),
            native_export_refusal: None,
            declared_tokens: BTreeSet::new(),
            generation: 0,
            rules: Arc::new(BTreeMap::new()),
            local_rule_depths: BTreeMap::new(),
            rule_scopes: BTreeMap::new(),
            runtime_macro_kinds: BTreeSet::new(),
            runtime_macro_namespaces: BTreeSet::new(),
            initial_macro_scopes: BTreeSet::new(),
            interpolation_kinds: census.interpolation_kinds,
            scoped_expansion_kinds: census.scoped_expansion_kinds,
            expansions: MacroScopes::taken(0),
            imports_entered: true,
            closure_kinds: census.closure_kinds,
            scopes: vec![FileScope {
                namespace: Name::anonymous(),
                trail: Vec::new(),
                opens: Vec::new(),
                open_exclusions: BTreeMap::new(),
                docs: DocOptions::default(),
            }],
            cache: RefCell::new(BTreeMap::new()),
        })
    }

    /// Like [`Self::new`], keeping every import that appears in the checked-in `Init`/`Std`
    /// grammar census and ignoring non-census (user/external) imports whose parser journals
    /// arrive separately via [`Self::import_artifact`] or [`Self::import_native`].
    pub fn new_with_census_imports(
        prelude: bool,
        imports: &[Name],
        module: Option<Name>,
    ) -> FileGrammar {
        let census = reference_census();
        let known: Vec<Name> = imports
            .iter()
            .filter(|import| census.contains_module(import))
            .cloned()
            .collect();
        Self::new(prelude, &known, module)
            .expect("invariant: filtered imports are all described by the grammar census")
    }

    /// This state with only the file's own declarations entered, over the import closure's
    /// token table, together with imported syntax having a native expansion and imported
    /// `scoped syntax` activated by `open` / `namespace`. Unscoped Init notations such as
    /// `«term{}»` remain absent so `{}` stays a structure instance rather than a `choice`.
    pub fn own_syntax_only(mut self) -> FileGrammar {
        self.imports_entered = false;
        self.cache.borrow_mut().clear();
        self
    }

    /// Keep native expansions of artifact syntax only when their declaring module was
    /// actually admitted. Production source paths may begin with the wider Init token table
    /// for preflight parsing; those tokens alone do not authorize an imported macro.
    /// Native source declarations and their recorded templates are unaffected.
    pub fn retain_imported_expansions(&mut self, admitted: impl Fn(&Name) -> bool) {
        self.interpolation_kinds = Arc::new(
            self.imported
                .iter()
                .filter(|decl| admitted(&decl.module))
                .filter_map(|decl| match &decl.descr {
                    Descr::Node { kind, .. } if self.interpolation_kinds.contains(kind) => {
                        Some(kind.clone())
                    }
                    _ => None,
                })
                .collect(),
        );
        self.scoped_expansion_kinds = Arc::new(
            self.scoped
                .values()
                .flatten()
                .filter(|decl| {
                    admitted(&decl.module) && self.scoped_expansion_kinds.contains(&decl.decl)
                })
                .map(|decl| decl.decl.clone())
                .collect(),
        );
        self.cache.borrow_mut().clear();
    }

    fn top(&self) -> &FileScope {
        self.scopes.last().expect("the file scope is never popped")
    }

    fn top_mut(&mut self) -> &mut FileScope {
        self.scopes
            .last_mut()
            .expect("the file scope is never popped")
    }

    /// The declarations this file has registered so far, in order.
    pub fn declared(&self) -> &[Arc<SyntaxDecl>] {
        &self.declared
    }

    /// The pin's checkSyntaxNodeKindAtNamespaces consults parser kinds, never
    /// arbitrary constants or open namespaces. Check a local parser's private
    /// spelling before falling back to the enclosing namespace.
    pub fn resolve_syntax_kind(&self, name: &Name) -> Option<Name> {
        let grammar = self.grammar();
        let registered = |kind: &Name| {
            grammar.kinds.contains(kind)
                || grammar.is_registered_artifact_kind(kind)
                || extension_census().builtin_kinds.contains(kind)
        };
        let mut namespace = self.top().namespace.clone();
        loop {
            let kind = namespace.append_core(name);
            if registered(&kind) {
                return Some(kind);
            }
            if let Some(module) = &self.module {
                let private = private_name(module, &kind);
                if registered(&private) {
                    return Some(private);
                }
            }
            if namespace.is_anonymous() {
                return None;
            }
            namespace = namespace.parent();
        }
    }

    /// Tactic evaluation suppresses nested deprecations while executing a
    /// deprecated tactic. A user can give a tactic any name, so use the
    /// active parser category, including scoped and imported declarations.
    pub fn tactic_kinds(&self) -> BTreeSet<Name> {
        let grammar = self.grammar();
        let mut kinds = BTreeSet::new();
        if let Some(indices) = grammar
            .category_decls
            .get(&Name::from_components(["tactic"]))
        {
            for &index in indices {
                if let Descr::Node { kind, .. } | Descr::TrailingNode { kind, .. } =
                    &grammar.decls[index].descr
                {
                    kinds.insert(kind.clone());
                }
            }
        }
        let namespace = Name::from_components(["Lean", "Parser", "Tactic"]);
        kinds.extend(
            extension_census()
                .builtin_kinds
                .iter()
                .filter(|kind| kind.parent() == namespace)
                .cloned(),
        );
        kinds
    }

    /// Namespace lookup includes parents with no scoped entries of their own.
    /// A simple `open Library Parser` first opens Library, then Library.Parser.
    /// Syntax constants contribute their PARENTS, never their own names: opening
    /// a grammar namespace does not turn a parser declaration into a namespace.
    fn has_grammar_namespace(&self, namespace: &Name) -> bool {
        fn contains(mut candidate: Name, namespace: &Name) -> bool {
            while !candidate.is_anonymous() {
                if candidate == *namespace {
                    return true;
                }
                candidate = candidate.parent();
            }
            false
        }
        self.scoped
            .keys()
            .chain(self.native_scoped.keys())
            .chain(self.artifact.namespaces.iter())
            .chain(self.runtime_macro_namespaces.iter())
            .chain(self.scoped_declared.keys())
            .chain(
                self.rule_scopes
                    .values()
                    .flatten()
                    .filter_map(|scope| scope.namespace.as_ref()),
            )
            .any(|name| contains(name.clone(), namespace))
            || self
                .constants
                .iter()
                .any(|name| contains(name.parent(), namespace))
    }

    /// The grammar-relevant projection of the pin's `resolveNamespace`.
    /// Resolve against the working scope, including every earlier simple open
    /// from THIS command. Scoped-only activation never adds a lookup prefix.
    fn resolve_in(&self, top: &FileScope, name: &Name) -> Vec<Name> {
        let mut out = Vec::new();
        let mut prefix = top.namespace.clone();
        loop {
            let candidate = prefix.append_core(name);
            if self.has_grammar_namespace(&candidate) {
                out.push(candidate);
                break;
            }
            if prefix.is_anonymous() {
                break;
            }
            prefix = prefix.parent();
        }
        for (position, open) in top.opens.iter().enumerate().rev() {
            if top.excludes(position, name) {
                continue;
            }
            let candidate = open.append_core(name);
            if self.has_grammar_namespace(&candidate) {
                out.push(candidate);
            }
        }
        out
    }

    /// `activateScoped`: a namespace already active in the scope adds nothing.
    fn activate_in(&self, scope: &mut FileScope, namespace: Name) {
        if !scope.is_active(&namespace) {
            scope.trail.push(Trail::Namespace(
                namespace,
                self.declared.len(),
                self.generation,
            ));
        }
    }

    fn activate_names_in(&self, scope: &mut FileScope, names: &[Name], simple: bool) {
        for name in names {
            for namespace in self.resolve_in(scope, name) {
                self.activate_in(scope, namespace.clone());
                if simple {
                    // Keep structural names and repeated opens. Selective
                    // opens require exactly one namespace interpretation.
                    scope.opens.push(namespace);
                }
            }
        }
    }

    /// Advance past one scope command, as the pin's elaborator does.
    pub fn apply(&mut self, command: &ScopeCommand) {
        if let ScopeCommand::End(name) = command {
            for _ in 0..scopes_of(name.as_ref()) {
                if self.scopes.len() > 1 {
                    self.scopes.pop();
                    self.expire_local_rules();
                }
            }
            return;
        }
        let mut scopes = std::mem::take(&mut self.scopes);
        self.advance(&mut scopes, command);
        self.scopes = scopes;
    }

    /// The scopes that `commands` lead to from `scopes`, or from where the file is. Nothing of
    /// the file changes: this is for who wants to know how a later command is going to be read.
    pub fn scopes_after(
        &self,
        scopes: Option<&FileScopes>,
        commands: &[ScopeCommand],
    ) -> FileScopes {
        let mut scopes = scopes
            .map_or(&self.scopes, |FileScopes(scopes)| scopes)
            .clone();
        for command in commands {
            self.advance(&mut scopes, command);
        }
        FileScopes(scopes)
    }

    /// The grammar of a command in `scopes`.
    pub fn grammar_in(&self, FileScopes(scopes): &FileScopes) -> Arc<ActiveGrammar> {
        let top = scopes.last().expect("the file scope is never popped");
        self.grammar_for(top.trail.clone(), top.docs)
    }

    fn advance(&self, scopes: &mut Vec<FileScope>, command: &ScopeCommand) {
        let top = scopes.last_mut().expect("the file scope is never popped");
        match command {
            ScopeCommand::Namespace(name) => {
                let mut scope = top.clone();
                for component in components(name) {
                    let namespace = Name::str(scope.namespace.clone(), component);
                    self.activate_in(&mut scope, namespace.clone());
                    scope.namespace = namespace;
                    scopes.push(scope.clone());
                }
            }
            ScopeCommand::Section(name) | ScopeCommand::SectionWithModifiers { name, .. } => {
                let scope = top.clone();
                scopes.extend(std::iter::repeat_n(scope, scopes_of(name.as_ref())));
            }
            ScopeCommand::End(name) => {
                let around = scopes.len().saturating_sub(scopes_of(name.as_ref()));
                scopes.truncate(around.max(1));
            }
            ScopeCommand::Open(names) => self.activate_names_in(top, names, true),
            ScopeCommand::OpenScoped(names) => self.activate_names_in(top, names, false),
            ScopeCommand::OpenHiding { namespace, names } => {
                if let [namespace] = self.resolve_in(top, namespace).as_slice() {
                    self.activate_in(top, namespace.clone());
                    top.open_exclusions
                        .insert(top.opens.len(), names.iter().cloned().collect());
                    top.opens.push(namespace.clone());
                }
            }
            ScopeCommand::SetOption {
                name,
                value: DataValue::OfBool(value),
            } => {
                let docs = &mut top.docs;
                if *name == Name::from_components(["doc", "verso"]) {
                    docs.verso = *value;
                } else if *name == Name::from_components(["doc", "verso", "module"]) {
                    docs.verso_module = Some(*value);
                }
            }
            _ => {}
        }
    }

    /// The grammar the next command is parsed under.
    pub fn grammar(&self) -> Arc<ActiveGrammar> {
        self.grammar_for(self.top().trail.clone(), self.top().docs)
    }

    /// The grammar of the command after `open names in`.
    pub fn grammar_opening(&self, names: &[Name]) -> Arc<ActiveGrammar> {
        let mut scope = self.top().clone();
        self.activate_names_in(&mut scope, names, true);
        self.grammar_for(scope.trail, scope.docs)
    }

    pub(crate) fn scope_snapshot(&self) -> FileScope {
        self.top().clone()
    }

    pub(crate) fn activate_snapshot(
        &self,
        snapshot: &FileScope,
        names: &[Name],
        simple: bool,
    ) -> FileScope {
        let mut next = snapshot.clone();
        self.activate_names_in(&mut next, names, simple);
        next
    }

    pub(crate) fn grammar_for_snapshot(&self, snapshot: &FileScope) -> Arc<ActiveGrammar> {
        self.grammar_for(snapshot.trail.clone(), snapshot.docs)
    }

    pub(crate) fn resolve_abbreviation_in(
        &self,
        snapshot: &FileScope,
        name: &Name,
    ) -> Option<&Descr> {
        let key = self.abbreviation_name(snapshot, name)?;
        self.abbreviations.get(&key)
    }

    fn abbreviation_name(&self, scope: &FileScope, name: &Name) -> Option<Name> {
        self.resolve_name_in(scope, name, |key| self.abbreviations.contains_key(key))
    }

    pub(crate) fn resolve_name_in(
        &self,
        snapshot: &FileScope,
        name: &Name,
        exists: impl Fn(&Name) -> bool,
    ) -> Option<Name> {
        let mut prefix = snapshot.namespace.clone();
        loop {
            let candidate = prefix.append_core(name);
            if exists(&candidate) {
                return Some(candidate);
            }
            if prefix.is_anonymous() {
                break;
            }
            prefix = prefix.parent();
        }
        snapshot
            .opens
            .iter()
            .enumerate()
            .rev()
            .find_map(|(position, open)| {
                if snapshot.excludes(position, name) {
                    return None;
                }
                let candidate = open.append_core(name);
                exists(&candidate).then_some(candidate)
            })
    }

    /// Advance scope and doc-option state directly from a parsed command `Syntax` tree
    /// (`Lean.Parser.Command.{namespace, section, end, open, set_option}`), mirroring
    /// `Lean/Elab/BuiltinCommand.lean` and `Lean/Elab/Open.lean`.
    pub fn apply_command_syntax(&mut self, command: &Syntax) {
        let Syntax::Node { kind, args, .. } = command else {
            return;
        };
        let command_kind = components(kind);
        let parts: Vec<&str> = command_kind.iter().map(String::as_str).collect();
        match parts.as_slice() {
            ["Lean", "Parser", "Command", "namespace"] => {
                if let Some(name) = args.get(1).and_then(ident_name) {
                    self.apply(&ScopeCommand::Namespace(name));
                }
            }
            ["Lean", "Parser", "Command", "section"] => {
                let name = args
                    .get(2)
                    .and_then(null_args)
                    .and_then(|items| items.first())
                    .and_then(ident_name);
                self.apply(&ScopeCommand::Section(name));
            }
            ["Lean", "Parser", "Command", "end"] => {
                let name = args
                    .get(1)
                    .and_then(null_args)
                    .and_then(|items| items.first())
                    .and_then(ident_name);
                self.apply(&ScopeCommand::End(name));
            }
            ["Lean", "Parser", "Command", "open"] => {
                let Some(Syntax::Node {
                    kind: decl_kind,
                    args: decl_args,
                    ..
                }) = args.get(1)
                else {
                    return;
                };
                let dk = components(decl_kind);
                let dparts: Vec<&str> = dk.iter().map(String::as_str).collect();
                match dparts.as_slice() {
                    ["Lean", "Parser", "Command", "openSimple"] => {
                        if let Some(items) = decl_args.first().and_then(null_args) {
                            let names: Vec<Name> = items.iter().filter_map(ident_name).collect();
                            if !names.is_empty() {
                                self.apply(&ScopeCommand::Open(names));
                            }
                        }
                    }
                    ["Lean", "Parser", "Command", "openScoped"] => {
                        if let Some(items) = decl_args.get(1).and_then(null_args) {
                            let names: Vec<Name> = items.iter().filter_map(ident_name).collect();
                            if !names.is_empty() {
                                self.apply(&ScopeCommand::OpenScoped(names));
                            }
                        }
                    }
                    ["Lean", "Parser", "Command", "openHiding"] => {
                        if let Some(namespace) = decl_args.first().and_then(ident_name)
                            && let Some(items) = decl_args.get(2).and_then(null_args)
                            && let Some(names) = items.iter().map(ident_name).collect()
                        {
                            self.apply(&ScopeCommand::OpenHiding { namespace, names });
                        }
                    }
                    _ => {}
                }
            }
            ["Lean", "Parser", "Command", "set_option"] => {
                let Some(opt_name) = args.get(1).and_then(ident_name) else {
                    return;
                };
                let bool_val = match args.get(3) {
                    Some(Syntax::Atom { val, .. }) if val == "true" => Some(true),
                    Some(Syntax::Atom { val, .. }) if val == "false" => Some(false),
                    _ => None,
                };
                if let Some(value) = bool_val {
                    self.apply(&ScopeCommand::SetOption {
                        name: opt_name,
                        value: DataValue::OfBool(value),
                    });
                }
            }
            _ => {}
        }
    }

    fn grammar_for(&self, trail: Vec<Trail>, docs: DocOptions) -> Arc<ActiveGrammar> {
        let key = (trail, docs, self.generation);
        if let Some(grammar) = self.cache.borrow().get(&key) {
            return Arc::clone(grammar);
        }
        let mut tokens = self.base_tokens.clone();
        tokens.extend(self.declared_tokens.iter().cloned());
        tokens.extend(self.artifact.tokens.iter().cloned());
        let mut artifact_kinds = self.artifact.kinds.clone();
        let mut decls = if self.imports_entered {
            self.imported.clone()
        } else {
            self.imported
                .iter()
                .filter(|decl| self.interpolation_kinds.contains(&decl.decl))
                .cloned()
                .collect()
        };
        let non_imported_start = decls.len();
        decls.extend(self.native_imported.iter().cloned());
        decls.extend(self.artifact.imported.iter().cloned());
        let own =
            |index: usize, tokens: &mut BTreeSet<String>, decls: &mut Vec<Arc<SyntaxDecl>>| {
                let decl = &self.declared[index];
                if decl.category.is_some() {
                    decl.descr.collect_tokens(tokens);
                    decls.push(Arc::clone(decl));
                }
            };
        for entry in &key.0 {
            match entry {
                Trail::Namespace(namespace, declared_before, _) => {
                    if let Some(scoped) = self.scoped.get(namespace) {
                        decls.extend(
                            scoped
                                .iter()
                                .filter(|decl| {
                                    !self.artifact.has_scoped_decl(namespace, &decl.decl)
                                })
                                .cloned(),
                        );
                    }
                    if let Some(scoped) = self.scoped_tokens.get(namespace) {
                        tokens.extend(scoped.iter().cloned());
                    }
                    if let Some(scoped) = self.native_scoped.get(namespace) {
                        for decl in scoped {
                            decl.descr.collect_tokens(&mut tokens);
                            decls.push(Arc::clone(decl));
                        }
                    }
                    self.artifact
                        .activate(namespace, &mut tokens, &mut artifact_kinds, &mut decls);
                    for &index in self.scoped_declared.get(namespace).into_iter().flatten() {
                        if index < *declared_before {
                            own(index, &mut tokens, &mut decls);
                        }
                    }
                }
                Trail::Decl(index) => own(*index, &mut tokens, &mut decls),
            }
        }
        // All of these heads came from fully validated artifact descriptions,
        // within the same descriptor and token ceilings. Recognizing their
        // boundaries cannot activate the scoped parser or its macro registry.
        let partition_commands = self.artifact.scoped_command_heads();
        let partition_table = (!partition_commands.is_subset(&tokens)).then(|| {
            let mut partition_tokens = tokens.clone();
            partition_tokens.extend(partition_commands.iter().cloned());
            TokenTable::from_tokens(partition_tokens)
        });
        let artifact_quotations: BTreeSet<_> = decls
            .iter()
            .filter_map(|declaration| self.artifact.quotations.get(&declaration.decl))
            .cloned()
            .collect();
        let source_categories = self
            .native_categories
            .iter()
            .chain(self.artifact.categories.iter())
            .chain(self.declared_categories.keys())
            .cloned()
            .collect();
        let mut grammar = ActiveGrammar::new(tokens, decls, source_categories);
        grammar.partition_table = partition_table;
        grammar.partition_commands = partition_commands;
        // These descriptors register the native quotation route. They must
        // never fall back to generic descriptor execution: that route does
        // not enter quotation depth and could choose a category after a
        // colliding quotation suffix has correctly refused dispatch.
        for candidates in grammar.terms.values_mut() {
            candidates.retain(|&index| {
                !self
                    .artifact
                    .quotations
                    .contains_key(&grammar.decls[index].decl)
            });
        }
        grammar.artifact_kinds = artifact_kinds;
        grammar
            .source_quotation_categories
            .extend(self.native_categories.iter().cloned());
        grammar
            .source_quotation_categories
            .extend(self.declared_categories.keys().cloned());
        grammar
            .source_quotation_categories
            .extend(artifact_quotations);
        grammar.category_behaviors = self
            .categories
            .iter()
            .filter(|(name, _)| {
                self.imports_entered
                    || grammar.source_categories.contains(*name)
                    || crate::builtin_table::reference_builtin_parser_table()
                        .categories
                        .contains_key(*name)
            })
            .map(|(name, behavior)| (name.clone(), *behavior))
            .collect();
        if !self.imports_entered {
            let mut suffix_counts: BTreeMap<String, usize> = BTreeMap::new();
            for cat_name in self.categories.keys() {
                if let LeafView::Str(suffix) = cat_name.leaf_view() {
                    *suffix_counts.entry(suffix.to_owned()).or_default() += 1;
                }
            }
            let is_ambiguous_suffix = |cat_name: &Name| -> bool {
                matches!(cat_name.leaf_view(), LeafView::Str(suffix) if suffix_counts.get(suffix).copied().unwrap_or(0) > 1)
            };
            // The elaborator reads the structure instance `{}` as the empty collection itself.
            let empty_braces = Name::str(Name::anonymous(), "term{}");
            let interp_s = Name::from_components(["termS!_"]);
            let mut cmd_decls: Vec<Arc<SyntaxDecl>> = self
                .imported
                .iter()
                .filter(|decl| {
                    decl.decl != empty_braces
                        && (decl.decl != interp_s || self.interpolation_kinds.contains(&decl.decl))
                })
                .cloned()
                .collect();
            cmd_decls.extend(
                grammar.decls[non_imported_start..]
                    .iter()
                    .filter(|decl| {
                        self.artifact
                            .quotations
                            .get(&decl.decl)
                            .is_none_or(|cat| !is_ambiguous_suffix(cat))
                    })
                    .cloned(),
            );
            grammar.command_decls = Some(cmd_decls);
            grammar.command_category_behaviors = self.categories.clone();
            let quot_cats: BTreeSet<Name> = self
                .categories
                .keys()
                .filter(|name| {
                    !is_ambiguous_suffix(name)
                        && (!self.artifact.categories.contains(*name)
                            || grammar.source_quotation_categories.contains(*name))
                })
                .cloned()
                .collect();
            grammar.command_quot_categories = Some(quot_cats);
        } else {
            grammar.command_category_behaviors = grammar.category_behaviors.clone();
        }
        grammar.imports_entered = self.imports_entered;
        grammar.closure_kinds = Some(Arc::clone(&self.closure_kinds));
        grammar.expander = Some(self.expander_for(&key.0));
        grammar.docs = docs;
        // Only the unextended initial grammar can enter the build history.
        // Generation and trail are eligibility checks, never cache identities.
        grammar.census_only = self.generation == 0 && key.0.is_empty();
        let grammar = Arc::new(grammar);
        self.cache.borrow_mut().insert(key, Arc::clone(&grammar));
        grammar
    }

    /// Register the syntax a `syntax`, syntax abbreviation, `notation` or mixfix command
    /// declares, as the pin's elaborator does. `Ok(None)` for any other command; `Err` names
    /// what is not translated, and nothing is registered then.
    pub fn declare(&mut self, command: &Syntax) -> Result<Option<Arc<SyntaxDecl>>, &'static str> {
        self.declare_with_macro_builtins(command, &|_| None)
    }

    /// Register syntax while resolving a macro body's native operations.
    /// The host identifies the actual resolved declaration, never only its
    /// spelling; lexical macro bindings still shadow that name.
    /// `return`, quotation, and immutable bindings need no name callback.
    pub fn declare_with_macro_builtins(
        &mut self,
        command: &Syntax,
        builtin: &dyn Fn(&Name) -> Option<MacroBuiltin>,
    ) -> Result<Option<Arc<SyntaxDecl>>, &'static str> {
        self.try_declare_with_macro_builtins(command, builtin, &|_| false)
            .map_err(|error| match error {
                GrammarDeclarationError::DuplicateCategory(_) => "parser category already defined",
                GrammarDeclarationError::NameSearchLimit { .. } => {
                    "syntax declaration name search budget"
                }
                GrammarDeclarationError::Unsupported(feature) => feature,
            })
    }

    /// Register a declaration while preserving semantic errors for the source driver.
    /// `is_declared` tests exact constant identities in the current environment,
    /// without namespace resolution or aliases. Anonymous syntax names avoid
    /// both public and current-module private constants, as `elabSyntax` does.
    /// Parser-only callers can supply false: their names are not admission authority.
    pub fn try_declare_with_macro_builtins(
        &mut self,
        command: &Syntax,
        builtin: &dyn Fn(&Name) -> Option<MacroBuiltin>,
        is_declared: &dyn Fn(&Name) -> bool,
    ) -> Result<Option<Arc<SyntaxDecl>>, GrammarDeclarationError> {
        let Syntax::Node { kind, args, .. } = command else {
            return Ok(None);
        };
        let command_kind = components(kind);
        let parts: Vec<&str> = command_kind.iter().map(String::as_str).collect();
        if matches!(
            parts.as_slice(),
            [
                "Lean",
                "Parser",
                "Command",
                "syntax" | "syntaxAbbrev" | "syntaxCat" | "notation" | "mixfix" | "macro"
            ]
        ) && self.expander().rules.iter().any(|(kind, rule)| {
            atoms::is_kind(kind) && rule.cases().any(|case| !case.throws_unsupported)
        }) {
            // The pin elaborates generated parser-description definitions. Their
            // numeric priorities, tokens and helper references also see atom
            // macros; installing our direct descriptor would bypass that code.
            // A chain containing only unsupported outcomes cannot rewrite them.
            return Err("syntax declarations under active atomic macro rules".into());
        }
        let mut rule = None;
        let mut direct_pattern = None;
        let declaration = match parts.as_slice() {
            ["Lean", "Parser", "Command", "syntax"] => {
                let [
                    _,
                    _,
                    attr_kind,
                    _,
                    precedence,
                    name,
                    priority,
                    items,
                    _,
                    category,
                ] = args.as_slice()
                else {
                    return Err("a syntax command's shape".into());
                };
                let items = null_args(items).ok_or("syntax items")?;
                let items = items.iter().map(stx_item).collect::<Result<Vec<_>, _>>()?;
                let category = ident_name(category).ok_or("a syntax category")?;
                Declaration {
                    attr_kind: attr_kind_of(attr_kind)?,
                    precedence: optional_precedence(precedence)?,
                    name: named(name, ident_name)?,
                    priority: named(priority, prio_value)?,
                    items,
                    category,
                }
            }
            ["Lean", "Parser", "Command", "syntaxAbbrev"] => {
                self.generation += 1;
                return Ok(Some(self.declare_abbreviation(args)?));
            }
            ["Lean", "Parser", "Command", "syntaxCat"] => {
                self.declare_category(args)?;
                return Ok(None);
            }
            ["Lean", "Parser", "Command", "notation"] => {
                let [
                    _,
                    _,
                    attr_kind,
                    _,
                    precedence,
                    name,
                    priority,
                    items,
                    _,
                    rhs,
                ] = args.as_slice()
                else {
                    return Err("a notation command's shape".into());
                };
                let items = null_args(items).ok_or("notation items")?;
                // `elabNotation`'s `macro_rules`: each `identPrec` item is the variable its child
                // binds, the right-hand side the template.
                let variables = items
                    .iter()
                    .enumerate()
                    .filter(|(_, item)| kind_is(item, &["Lean", "Parser", "Command", "identPrec"]))
                    .map(|(position, item)| match item {
                        Syntax::Node { args, .. } => args
                            .first()
                            .and_then(ident_name)
                            .map(|name| (vec![position], name))
                            .ok_or("a notation variable"),
                        _ => Err("a notation variable"),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                rule = Some(NotationRule {
                    variables,
                    rhs: rhs.clone(),
                    throws_unsupported: false,
                    prechecked: true,
                    pattern: None,
                    source: None,
                    starts_registration: true,
                    fallbacks: Vec::new(),
                });
                Declaration {
                    attr_kind: attr_kind_of(attr_kind)?,
                    precedence: optional_precedence(precedence)?,
                    name: named(name, ident_name)?,
                    priority: Some(named(priority, prio_value)?.unwrap_or(DEFAULT_PRIORITY)),
                    items: items
                        .iter()
                        .map(notation_item)
                        .collect::<Result<Vec<_>, _>>()?,
                    category: Name::from_components(["term"]),
                }
            }
            ["Lean", "Parser", "Command", "mixfix"] => {
                let [
                    _,
                    _,
                    attr_kind,
                    fixity,
                    precedence,
                    name,
                    priority,
                    op,
                    _,
                    function,
                ] = args.as_slice()
                else {
                    return Err("a mixfix command's shape".into());
                };
                let fixity = match fixity {
                    Syntax::Node { kind, .. } => {
                        components(kind).last().cloned().unwrap_or_default()
                    }
                    _ => return Err("a mixfix keyword".into()),
                };
                let prec = precedence_value(precedence).ok_or("a mixfix precedence")?;
                let op = notation_item(op)?;
                let operand = |prec| StxItem::Cat(Name::from_components(["term"]), Some(prec));
                // `expandMixfix` (`Lean/Elab/Mixfix.lean`): each fixity as the notation it is.
                let items = match fixity.as_str() {
                    "infixl" => vec![operand(prec), op, operand(prec + 1)],
                    "infix" => vec![operand(prec + 1), op, operand(prec + 1)],
                    "infixr" => vec![operand(prec + 1), op, operand(prec)],
                    "prefix" => vec![op, operand(prec)],
                    "postfix" => vec![operand(prec), op],
                    _ => return Err("a mixfix keyword".into()),
                };
                // `expandMixfix`'s notation: `f lhs rhs` (or `f arg`) over the operand children,
                // its variables the macro's own hygienic names.
                let variables: Vec<(Vec<usize>, Name)> = match fixity.as_str() {
                    "prefix" => vec![(vec![1], mixfix_variable("arg"))],
                    "postfix" => vec![(vec![0], mixfix_variable("arg"))],
                    _ => vec![
                        (vec![0], mixfix_variable("lhs")),
                        (vec![2], mixfix_variable("rhs")),
                    ],
                };
                let arguments = variables
                    .iter()
                    .map(|(_, name)| synthetic_ident(name.clone()))
                    .collect();
                rule = Some(NotationRule {
                    rhs: Syntax::node(
                        Name::from_components(["Lean", "Parser", "Term", "app"]),
                        vec![function.clone(), null_node(arguments)],
                    ),
                    variables,
                    throws_unsupported: false,
                    prechecked: true,
                    pattern: None,
                    source: None,
                    starts_registration: true,
                    fallbacks: Vec::new(),
                });
                Declaration {
                    attr_kind: attr_kind_of(attr_kind)?,
                    precedence: Some(prec),
                    name: named(name, ident_name)?,
                    priority: Some(named(priority, prio_value)?.unwrap_or(DEFAULT_PRIORITY)),
                    items,
                    category: Name::from_components(["term"]),
                }
            }
            ["Lean", "Parser", "Command", "macro"] => {
                let [
                    _,
                    _,
                    attr_kind,
                    _,
                    precedence,
                    name,
                    priority,
                    arguments,
                    tail,
                ] = args.as_slice()
                else {
                    return Err("a macro command's shape".into());
                };
                // `elabMacro`: the `syntax` its arguments spell, and a `macro_rules` whose pattern
                // binds each named argument's child.
                let mut items = Vec::new();
                let mut variables = Vec::new();
                for (position, argument) in null_args(arguments)
                    .ok_or("macro arguments")?
                    .iter()
                    .enumerate()
                {
                    let Some([binder, item]) = node_args(argument) else {
                        return Err("a macro argument".into());
                    };
                    let named = if let Some([variable, _]) = null_args(binder) {
                        let variable = ident_name(variable).ok_or("a macro variable")?;
                        variables.push((vec![position], macro_variable(&variable)));
                        true
                    } else {
                        false
                    };
                    items.push(macro_item(stx_item(item)?, named));
                }
                let Some([_, category, _, rhs]) = node_args(tail) else {
                    return Err("a macro's tail".into());
                };
                let category = ident_name(category).ok_or("a macro category")?;
                let template = node_args(rhs)
                    .and_then(|rhs| rhs.first())
                    .ok_or("a macro's right-hand side")?;
                // A template this does not translate leaves the syntax without a rule: its uses
                // reach the elaborator unexpanded and are refused there.
                let translated =
                    macro_body::direct(self, template, &category, &variables, &items, builtin)
                        .and_then(|body| {
                            if body.argument_pattern.is_none() {
                                quotation::capture_kinds::direct(
                                    &body.template,
                                    &variables,
                                    &items,
                                )?;
                            }
                            Ok(body)
                        });
                let mut translated = match translated {
                    Err(reason) if quotation::capture_kinds::registration_error(reason) => {
                        return Err(reason.into());
                    }
                    translated => translated,
                };
                if let Ok(body) = &mut translated {
                    let matched = body.argument_pattern.take();
                    direct_pattern = quotation::capture_kinds::direct_pattern(
                        self,
                        arguments,
                        &variables,
                        &items,
                        matched.is_some(),
                    )?;
                    if let Some((subject, pattern)) = matched {
                        let children = direct_pattern
                            .as_mut()
                            .ok_or("an unsupported macro argument pattern")?;
                        let slot = variables
                            .iter()
                            .find_map(|(path, name)| match path.as_slice() {
                                [index] if name == &subject => Some(*index),
                                _ => None,
                            })
                            .ok_or("an unbound macro pattern subject")?;
                        *children
                            .get_mut(slot)
                            .ok_or("a macro argument outside its pattern")? = pattern;
                        variables = quotation::variables(children)?;
                        quotation::capture_kinds::pattern(&body.template, &variables, children)?;
                    }
                }
                rule = translated.ok().map(|body| NotationRule {
                    variables,
                    rhs: body.template,
                    throws_unsupported: body.throws_unsupported,
                    prechecked: false,
                    pattern: None,
                    source: None,
                    starts_registration: true,
                    fallbacks: Vec::new(),
                });
                Declaration {
                    attr_kind: attr_kind_of(attr_kind)?,
                    precedence: optional_precedence(precedence)?,
                    name: named(name, ident_name)?,
                    priority: named(priority, prio_value)?,
                    items,
                    category,
                }
            }
            ["Lean", "Parser", "Command", "macro_rules"] => {
                self.declare_macro_rules(args, builtin)?;
                return Ok(None);
            }
            _ => return Ok(None),
        };
        if rule.is_none()
            && parts.as_slice() == ["Lean", "Parser", "Command", "macro"]
            && !self.runtime_macro_kinds.is_empty()
        {
            let name = self.syntax_name(&declaration, is_declared)?;
            let full_name = self.top().namespace.append_core(&name);
            let kind = if declaration.attr_kind == AttrKind::Local {
                private_name(
                    self.module
                        .as_ref()
                        .ok_or("a local declaration with no module name")?,
                    &full_name,
                )
            } else {
                full_name
            };
            if self.runtime_macro_kinds.contains(&kind) {
                return Err(
                    "an unsupported macro declaration for an imported runtime syntax kind".into(),
                );
            }
        }
        let local = declaration.attr_kind == AttrKind::Local;
        let decl = self.elab_syntax(declaration, is_declared)?;
        self.generation += 1;
        if let Some(mut rule) = rule {
            if let Some(pattern) = direct_pattern {
                rule.pattern = Some(Syntax::node(decl.decl.clone(), pattern));
            }
            self.rule_scopes.insert(
                decl.decl.clone(),
                vec![scoped_rules::RuleScope {
                    // elabMacro elides `scoped` on the generated macro_rules
                    // registration. Only its parser requires activation; a
                    // surrounding macro may construct this syntax directly.
                    namespace: if parts.as_slice() == ["Lean", "Parser", "Command", "macro"] {
                        None
                    } else {
                        decl.scope.clone()
                    },
                    registered: self.generation,
                }],
            );
            if local {
                self.local_rule_depths
                    .insert(decl.decl.clone(), vec![Some(self.scopes.len())]);
            }
            Arc::make_mut(&mut self.rules).insert(decl.decl.clone(), Arc::new(rule));
        }
        Ok(Some(decl))
    }

    /// Interpret the file's quoted macro registrations without executing MacroM.
    fn declare_macro_rules(
        &mut self,
        args: &[Syntax],
        builtin: &dyn Fn(&Name) -> Option<MacroBuiltin>,
    ) -> Result<(), &'static str> {
        macro_rules::declare(self, args, builtin)
    }

    fn expander(&self) -> Expander {
        self.expander_for(&self.top().trail)
    }

    fn expander_for(&self, trail: &[Trail]) -> Expander {
        Expander {
            rules: self.active_rules(trail),
            interpolation_kinds: Arc::clone(&self.interpolation_kinds),
            scoped_expansion_kinds: Arc::clone(&self.scoped_expansion_kinds),
            expansions: self.expansions.clone(),
            context: self.module.clone().unwrap_or_else(Name::anonymous),
        }
    }

    /// Expand every node of a notation this file declared, as its `macro_rules` would (see
    /// [`Expander::expand`]).
    pub fn expand(&mut self, syntax: &Syntax) -> Result<Syntax, &'static str> {
        self.expander().expand(syntax)
    }

    /// Inspect uses of syntax in a diagnostic pass. A template selects which
    /// operands survive, so walking the call's raw children can both invent
    /// uses and miss generated ones. Never advance real macro scopes here.
    /// The visitor sees the immediate producer and its caller. Returning false
    /// suppresses inspection of this subtree.
    pub fn visit_syntax_uses(
        &self,
        syntax: &Syntax,
        visit: impl FnMut(&Syntax, Option<&Syntax>, Option<&Syntax>) -> bool,
    ) -> Result<(), &'static str> {
        self.expander().visit_uses(syntax, visit)
    }

    /// The number of the last macro scope this file has taken.
    pub fn last_macro_scope(&self) -> u64 {
        self.expansions.get()
    }

    /// Whether a macro scope has been allocated or reserved in this file.
    /// Even a builtin expansion such as string interpolation can advance the
    /// shared counter through an entered grammar.
    pub fn has_allocated_macro_scopes(&self) -> bool {
        self.expansions.get() != 0
    }

    /// Keep subsequent expansions fresh relative to already admitted generated
    /// declarations. Every active grammar shares this counter, and reserving
    /// an older scope never rewinds it.
    pub fn reserve_macro_scopes_through(&mut self, scope: u64) -> Result<(), &'static str> {
        scope.checked_add(1).ok_or("macro scope limit")?;
        self.expansions.set(self.expansions.get().max(scope));
        Ok(())
    }

    /// Take the scopes after `last` again, as when a file is read once more from a command on.
    pub fn return_to_macro_scope(&mut self, last: u64) {
        self.expansions.set(last);
    }

    /// Replace the template of the rule for `kind`: the caller's pre-resolved copy, its
    /// identifiers naming what they named where the notation was declared. `false` when no rule
    /// expands `kind`.
    pub fn set_rule_template(
        &mut self,
        kind: &Name,
        index: usize,
        rhs: Syntax,
        source: Arc<[u8]>,
    ) -> bool {
        let Some(rule) = Arc::make_mut(&mut self.rules).get_mut(kind) else {
            return false;
        };
        let head = Arc::make_mut(rule);
        let rule = if index == 0 {
            head
        } else {
            let Some(rule) = head.fallbacks.get_mut(index - 1) else {
                return false;
            };
            rule
        };
        rule.rhs = rhs;
        rule.source = Some(source);
        self.generation += 1;
        true
    }

    /// The notation rules this file has declared, by node kind.
    pub fn rules(&self) -> impl Iterator<Item = (&Name, &NotationRule)> {
        self.rules.iter().map(|(kind, rule)| (kind, rule.as_ref()))
    }

    /// An immutable view of the quoted rules active at this exact source position.
    /// A mixed MacroM dispatcher may execute one root at a time with
    /// [`NotationRule::expand_root`]; it must not replay [`Self::expand`] over
    /// that dispatcher's completed tree. Scope exits leave older snapshots intact.
    pub fn active_template_rules(&self) -> Arc<BTreeMap<Name, Arc<NotationRule>>> {
        self.active_rules(&self.top().trail)
    }

    /// Bind the exact imported macro inventory before reading source commands.
    /// Kinds need their ordinary parser independently. Namespace anchors let
    /// the grammar retain the same activation chronology as the runtime, even
    /// when a namespace contains macros but no parser declarations.
    pub fn bind_runtime_macros(
        &mut self,
        kinds: impl IntoIterator<Item = Name>,
        namespaces: impl IntoIterator<Item = Name>,
        initially_active: impl IntoIterator<Item = Name>,
    ) {
        self.runtime_macro_kinds.extend(kinds);
        self.runtime_macro_namespaces.extend(namespaces);
        for namespace in initially_active {
            self.initial_macro_scopes.insert(namespace.clone());
            if !self.top().is_active(&namespace) {
                self.top_mut().trail.push(Trail::Namespace(namespace, 0, 0));
            }
        }
    }

    /// Active templates and their lexical precedence in the imported MacroM
    /// registry. Unlike a bare rule map, this preserves source registrations
    /// before/after scoped activation and reports malformed ordering metadata.
    pub fn active_template_snapshot(&self) -> Result<TemplateSnapshot, &'static str> {
        self.template_snapshot(&self.top().trail)
    }

    /// `elabDeclareSyntaxCat`: the category, under the name as written, with its identifier
    /// behavior; its quotation parser `` `(cat| … ) `` (`declareSyntaxCatQuotParser`) brings the
    /// opener's token.
    fn declare_category(&mut self, args: &[Syntax]) -> Result<(), GrammarDeclarationError> {
        let [_, _, name, behavior] = args else {
            return Err("a declare_syntax_cat command's shape".into());
        };
        let name = ident_name(name).ok_or("a category name")?;
        let behavior = match null_args(behavior) {
            Some([]) => IdentBehavior::Default,
            Some([_, _, _, value, _])
                if kind_is(value, &["Lean", "Parser", "Command", "catBehaviorBoth"]) =>
            {
                IdentBehavior::Both
            }
            Some([_, _, _, value, _])
                if kind_is(value, &["Lean", "Parser", "Command", "catBehaviorSymbol"]) =>
            {
                IdentBehavior::Symbol
            }
            _ => return Err("a category behavior".into()),
        };
        let suffix = match name.leaf_view() {
            LeafView::Str(suffix) => suffix.to_string(),
            _ => return Err("a category name".into()),
        };
        // Lean.Parser.addParserCategoryCore checks the full visible category table.
        if self.categories.contains_key(&name) {
            return Err(GrammarDeclarationError::DuplicateCategory(name));
        }
        self.declared_categories.insert(name.clone(), behavior);
        self.categories.insert(name, behavior);
        self.declared_tokens.insert(format!("`({suffix}|"));
        self.generation += 1;
        Ok(())
    }

    fn declare_abbreviation(&mut self, args: &[Syntax]) -> Result<Arc<SyntaxDecl>, &'static str> {
        // `elabSyntaxAbbrev`: `syntax x := items` is the description
        // `nodeWithAntiquot "x" (ns ++ x) items`, with no category.
        let [_, visibility, _, name, _, items] = args else {
            return Err("a syntax abbreviation's shape");
        };
        let name = ident_name(name).ok_or("an abbreviation name")?;
        let items = null_args(items).ok_or("abbreviation items")?;
        let items = items.iter().map(stx_item).collect::<Result<Vec<_>, _>>()?;
        let context = Context {
            category: Name::anonymous(),
            first: true,
            left_recursive: true,
            behavior: IdentBehavior::Default,
        };
        let mut trailing = None;
        let (descr, _) = self.process_seq(&items, &context, &mut trailing)?;
        let decl_name = self.top().namespace.append_core(&name);
        if null_args(visibility).is_some_and(|values| {
            values
                .iter()
                .any(|value| kind_is(value, &["Lean", "Parser", "Command", "private"]))
        }) {
            self.local_declared.insert(decl_name.clone());
        }
        let descr =
            Descr::NodeWithAntiquot(name.to_display_string(), decl_name.clone(), Box::new(descr));
        self.register_abbreviation(decl_name, descr)
    }

    fn register_abbreviation(
        &mut self,
        decl_name: Name,
        descr: Descr,
    ) -> Result<Arc<SyntaxDecl>, &'static str> {
        let decl = self.expand_choice_references(SyntaxDecl {
            module: self.module.clone().unwrap_or_else(Name::anonymous),
            decl: decl_name,
            category: None,
            leading: true,
            priority: 0,
            scope: None,
            descr,
        })?;
        decl.descr.collect_tokens(&mut self.declared_tokens);
        self.abbreviations
            .insert(decl.decl.clone(), decl.descr.clone());
        self.constants.insert(decl.decl.clone());
        self.declared.push(Arc::clone(&decl));
        Ok(decl)
    }

    /// `elabSyntax` (`Lean/Elab/Syntax.lean`).
    fn syntax_name(
        &self,
        declaration: &Declaration,
        is_declared: &dyn Fn(&Name) -> bool,
    ) -> Result<Name, GrammarDeclarationError> {
        let namespace = self.top().namespace.clone();
        match &declaration.name {
            Some(name) => Ok(name.clone()),
            None => {
                // mkNameFromParserSyntax prefixes the last string component. The
                // descriptor still points at the complete category name.
                let prefix = match declaration.category.leaf_view() {
                    LeafView::Str(suffix) => suffix,
                    _ => "",
                };
                let base = format!("{prefix}{}", name_from_items(&declaration.items));
                // The environment callback must not turn a finite source
                // declaration into an unbounded host loop.
                for index in 0..MAX_SYNTAX_NAME_ATTEMPTS {
                    let name = Name::str(
                        Name::anonymous(),
                        if index == 0 {
                            base.clone()
                        } else {
                            format!("{base}_{index}")
                        },
                    );
                    let full = namespace.append_core(&name);
                    let taken = |candidate: &Name| {
                        self.constants.contains(candidate) || is_declared(candidate)
                    };
                    if !taken(&full)
                        && self
                            .module
                            .as_ref()
                            .is_none_or(|module| !taken(&private_name(module, &full)))
                    {
                        return Ok(name);
                    }
                }
                Err(GrammarDeclarationError::NameSearchLimit {
                    limit: MAX_SYNTAX_NAME_ATTEMPTS,
                })
            }
        }
    }

    fn elab_syntax(
        &mut self,
        declaration: Declaration,
        is_declared: &dyn Fn(&Name) -> bool,
    ) -> Result<Arc<SyntaxDecl>, GrammarDeclarationError> {
        let behavior = *self
            .categories
            .get(&declaration.category)
            .ok_or("an unknown syntax category")?;
        let prec = declaration.precedence.unwrap_or_else(|| {
            if atom_like_seq(&declaration.items) {
                MAX_PREC
            } else {
                LEAD_PREC
            }
        });
        let namespace = self.top().namespace.clone();
        let name = self.syntax_name(&declaration, is_declared)?;
        let context = Context {
            category: declaration.category.clone(),
            first: true,
            left_recursive: true,
            behavior,
        };
        let mut trailing = None;
        let (body, _) = self.process_seq(&declaration.items, &context, &mut trailing)?;
        let full_name = namespace.append_core(&name);
        let (kind, scope) = match declaration.attr_kind {
            AttrKind::Global => (full_name.clone(), None),
            AttrKind::Scoped => (full_name.clone(), Some(namespace)),
            AttrKind::Local => {
                let module = self
                    .module
                    .clone()
                    .ok_or("a local declaration with no module name")?;
                let kind = private_name(&module, &full_name);
                self.local_declared.insert(kind.clone());
                (kind, None)
            }
        };
        let descr = match trailing {
            Some(lhs_prec) => Descr::TrailingNode {
                kind: kind.clone(),
                prec,
                lhs_prec,
                body: Box::new(body),
            },
            None => Descr::Node {
                kind: kind.clone(),
                prec,
                body: Box::new(body),
            },
        };
        let decl = self.expand_choice_references(SyntaxDecl {
            module: self.module.clone().unwrap_or_else(Name::anonymous),
            decl: kind,
            category: Some(declaration.category),
            leading: trailing.is_none(),
            priority: declaration.priority.unwrap_or(DEFAULT_PRIORITY),
            scope: scope.clone(),
            descr,
        })?;
        self.constants.insert(full_name);
        let index = self.declared.len();
        self.declared.push(Arc::clone(&decl));
        // `ScopedEnvExtension` (`Lean/ScopedEnvExtension.lean`): a global entry joins every
        // state on the scope stack, a local one the current state, and a scoped one every state
        // where its namespace is active (`addScopedEntry`) and every later activation of it.
        match scope {
            Some(namespace) => {
                for scope in &mut self.scopes {
                    if scope.is_active(&namespace) {
                        scope.trail.push(Trail::Decl(index));
                    }
                }
                self.scoped_declared
                    .entry(namespace)
                    .or_default()
                    .push(index);
            }
            None if declaration.attr_kind == AttrKind::Local => {
                self.top_mut().trail.push(Trail::Decl(index));
            }
            None => {
                for scope in &mut self.scopes {
                    scope.trail.push(Trail::Decl(index));
                }
            }
        }
        Ok(decl)
    }

    /// `toParserDescr.processSeq`: a sequence, left-recursive when its first item is the
    /// category itself.
    fn process_seq(
        &self,
        items: &[StxItem],
        context: &Context,
        trailing: &mut Option<u32>,
    ) -> Result<(Descr, usize), &'static str> {
        let mut parts = Vec::new();
        let mut rest = items;
        if context.first
            && let Some(StxItem::Cat(name, prec)) = items.first()
            && *name == context.category
        {
            if !context.left_recursive || items.len() == 1 {
                return Err("left-recursive syntax the pin refuses");
            }
            *trailing = Some(prec.unwrap_or(0));
            rest = &items[1..];
            let nested = context.nested();
            for item in rest {
                parts.push(self.process(item, &nested, trailing)?);
            }
            return parser_seq(parts);
        }
        for (index, item) in rest.iter().enumerate() {
            let mut item_context = context.clone();
            item_context.first = context.first && index == 0;
            parts.push(self.process(item, &item_context, trailing)?);
        }
        parser_seq(parts)
    }

    fn process(
        &self,
        item: &StxItem,
        context: &Context,
        trailing: &mut Option<u32>,
    ) -> Result<(Descr, usize), &'static str> {
        match item {
            StxItem::Paren(items) => self.process_seq(items, context, trailing),
            StxItem::Atom(text) => {
                valid_atom(text)?;
                // `processAtom`: in a category whose identifiers can name productions, the first
                // atom is non-reserved.
                if context.behavior != IdentBehavior::Default && context.first {
                    Ok((Descr::NonReservedSymbol(text.clone(), false), 1))
                } else {
                    Ok((Descr::Symbol(text.clone()), 1))
                }
            }
            StxItem::NonReserved(text) => {
                valid_atom(text)?;
                Ok((Descr::NonReservedSymbol(text.clone(), false), 1))
            }
            StxItem::Unicode(text, ascii, preserve) => {
                valid_atom(text)?;
                valid_atom(ascii)?;
                Ok((
                    Descr::UnicodeSymbol(text.clone(), ascii.clone(), *preserve),
                    1,
                ))
            }
            StxItem::Cat(name, prec) => self.process_name(name, *prec, context),
            StxItem::Unary(alias, items) => {
                self.process_alias(alias, &[StxItem::Paren(items.clone())], trailing)
            }
            StxItem::Binary(alias, left, right) => self.process_alias(
                alias,
                &[StxItem::Paren(left.clone()), StxItem::Paren(right.clone())],
                trailing,
            ),
            StxItem::SepBy {
                items,
                separator,
                printed,
                trailing: allow_trailing,
                at_least_one,
            } => {
                let nested = context.nested();
                let item = ensure_unary(self.process_seq(items, &nested, trailing)?);
                let parser = match printed {
                    None => Descr::Symbol(separator.clone()),
                    Some(printed) => ensure_unary(self.process_seq(printed, &nested, trailing)?),
                };
                Ok((
                    Descr::SepBy {
                        item: Box::new(item),
                        separator: separator.clone(),
                        parser: Box::new(parser),
                        trailing: *allow_trailing,
                        at_least_one: *at_least_one,
                    },
                    1,
                ))
            }
            // The `stx` macros of `Init/Notation.lean`, expanded as `toParserDescr` expands them.
            StxItem::Postfix(postfix, operand) => {
                let operand = vec![operand.as_ref().clone()];
                let alias = |name: &str| Name::from_components([name]);
                let expanded = match postfix.as_str() {
                    "*" => StxItem::Unary(alias("many"), operand),
                    "+" => StxItem::Unary(alias("many1"), operand),
                    "?" => StxItem::Unary(alias("optional"), operand),
                    ",*" | ",+" | ",*,?" | ",+,?" => StxItem::SepBy {
                        items: operand,
                        separator: ",".to_string(),
                        printed: Some(vec![StxItem::Atom(", ".to_string())]),
                        trailing: postfix.ends_with(",?"),
                        at_least_one: postfix.starts_with(",+"),
                    },
                    _ => return Err("an unknown stx postfix"),
                };
                self.process(&expanded, context, trailing)
            }
            StxItem::OrElse(left, right) => self.process(
                &StxItem::Binary(
                    Name::from_components(["orelse"]),
                    vec![left.as_ref().clone()],
                    vec![right.as_ref().clone()],
                ),
                context,
                trailing,
            ),
            StxItem::Not(operand) => self.process(
                &StxItem::Unary(
                    Name::from_components(["notFollowedBy"]),
                    vec![operand.as_ref().clone()],
                ),
                context,
                trailing,
            ),
        }
    }

    /// `processNullaryOrCat`: a category, a syntax abbreviation, or an alias. A name that resolves to
    /// a hand-written `Parser` declaration (`ParserDescr.parser`) is not known here: the census
    /// records no such declarations, so one that shares an alias's name reads as the alias.
    fn process_name(
        &self,
        name: &Name,
        prec: Option<u32>,
        context: &Context,
    ) -> Result<(Descr, usize), &'static str> {
        if self.categories.contains_key(name) {
            if context.first && *name == context.category {
                return Err("left-recursive syntax the pin refuses");
            }
            return Ok((Descr::Cat(name.clone(), prec.unwrap_or(0)), 1));
        }
        if prec.is_some() {
            return Err("a precedence on a parser that is not a category");
        }
        // `resolveParserNameCore`: scope-aware declarations before aliases, which are global.
        if let Some(key) = self.abbreviation_name(self.top(), name) {
            let descr = &self.abbreviations[&key];
            if descr.is_parser_choice(true) {
                return Ok((Descr::Parser(key), 1));
            }
            return Ok((descr.clone(), 1));
        }
        if let Some(alias) = simple(name)
            && extension_census().aliases.contains_key(&alias)
        {
            return self.process_alias(name, &[], &mut None);
        }
        Err("a parser declaration that is neither a category, an alias nor a syntax abbreviation")
    }

    /// A syntax abbreviation `name` resolves to from the current namespace and `open`s.
    fn abbreviation(&self, name: &Name) -> Option<&Descr> {
        self.resolve_abbreviation_in(self.top(), name)
    }

    /// `processAlias`.
    fn process_alias(
        &self,
        alias: &Name,
        args: &[StxItem],
        trailing: &mut Option<u32>,
    ) -> Result<(Descr, usize), &'static str> {
        let alias_name = simple(alias).ok_or("a dotted parser alias")?;
        let info = *extension_census()
            .aliases
            .get(&alias_name)
            .ok_or("an unknown parser alias")?;
        if info.arity != args.len() {
            return Err("a parser alias applied to the wrong number of arguments");
        }
        let nested = Context {
            category: Name::anonymous(),
            first: false,
            left_recursive: false,
            behavior: IdentBehavior::Default,
        };
        let mut processed = Vec::new();
        for arg in args {
            let (descr, stack) = self.process(arg, &nested, trailing)?;
            // `orelse` wraps a lone string in its own node (lean4#1275).
            let lone = match arg {
                StxItem::Paren(items) => match items.as_slice() {
                    [StxItem::Atom(text) | StxItem::NonReserved(text)] => Some(text.clone()),
                    _ => None,
                },
                _ => None,
            };
            match lone.filter(|_| alias_name == "orelse") {
                Some(text) => processed.push((
                    Descr::NodeWithAntiquot(
                        text.clone(),
                        Name::str(Name::from_components(["token"]), text),
                        Box::new(descr),
                    ),
                    1,
                )),
                None => processed.push((descr, stack)),
            }
        }
        let (args, stack): (Vec<Descr>, usize) = match info.stack {
            Some(stack) if info.auto_group => {
                (processed.into_iter().map(ensure_unary).collect(), stack)
            }
            Some(stack) => (
                processed.into_iter().map(|(descr, _)| descr).collect(),
                stack,
            ),
            None => {
                let stack = processed.iter().map(|(_, stack)| stack).sum();
                (
                    processed.into_iter().map(|(descr, _)| descr).collect(),
                    stack,
                )
            }
        };
        let mut args = args.into_iter();
        let descr = match (args.next(), args.next()) {
            (None, _) => Descr::Const(alias.clone()),
            (Some(only), None) => Descr::Unary(alias.clone(), Box::new(only)),
            (Some(left), Some(right)) => {
                Descr::Binary(alias.clone(), Box::new(left), Box::new(right))
            }
        };
        Ok((descr, stack))
    }
}

/// The expansion of a file's notations, shared by the [`FileGrammar`] and every
/// [`ActiveGrammar`] built from it, so a caller that only enters a grammar can expand too.
#[derive(Debug, Clone)]
pub struct Expander {
    rules: Arc<BTreeMap<Name, Arc<NotationRule>>>,
    interpolation_kinds: Arc<BTreeSet<Name>>,
    scoped_expansion_kinds: Arc<BTreeSet<Name>>,
    expansions: MacroScopes,
    context: Name,
}

impl Expander {
    /// [`FileGrammar::visit_syntax_uses`].
    fn visit_uses(
        &self,
        syntax: &Syntax,
        mut visit: impl FnMut(&Syntax, Option<&Syntax>, Option<&Syntax>) -> bool,
    ) -> Result<(), &'static str> {
        fn walk(
            expander: &Expander,
            syntax: &Syntax,
            stack: (Option<&Syntax>, Option<&Syntax>),
            depth: usize,
            remaining: &mut usize,
            visit: &mut impl FnMut(&Syntax, Option<&Syntax>, Option<&Syntax>) -> bool,
        ) -> Result<(), &'static str> {
            if depth > MAX_EXPANSION_DEPTH {
                return Err("syntax use expansion depth past the budget");
            }
            let mut pending = vec![(syntax, stack)];
            while let Some((node, stack)) = pending.pop() {
                *remaining = remaining
                    .checked_sub(1)
                    .ok_or("syntax use traversal past the budget")?;
                let Syntax::Node { kind, args, .. } = node else {
                    continue;
                };
                if !visit(node, stack.0, stack.1) || is_quotation_node(kind) {
                    continue;
                }
                if let Some(rule) = expander.rules.get(kind) {
                    let reference = quotation::templates::quotation_span(
                        std::slice::from_ref(node),
                        false,
                        &mut 0,
                    )
                    .map_err(|_| "syntax use reference past the budget")?
                    .unwrap_or(SourceInfo::None);
                    let scope = expander
                        .expansions
                        .get()
                        .checked_add(1)
                        .ok_or("syntax use macro scopes past the budget")?;
                    expander.expansions.set(scope);
                    // The ordinary expansion path retains definition spans for
                    // diagnostics on templates. Only expand_root marks quoted
                    // leaves synthetic while preserving captured input spans.
                    if let Some(expanded) = rule
                        .expand_root(node, &expander.context, scope, reference)
                        .map_err(|error| match error {
                            TemplateExpansionError::Invalid(reason) => reason,
                            TemplateExpansionError::Limit(_) => {
                                "syntax use template past the budget"
                            }
                        })?
                    {
                        walk(
                            expander,
                            &expanded,
                            (Some(node), stack.0),
                            depth + 1,
                            remaining,
                            visit,
                        )?;
                        continue;
                    }
                }
                // The pin expands parentheses as a macro. Keep its caller
                // context for the enclosed term even when no template runs.
                let next = if kind.leaf_view() == LeafView::Str("paren")
                    && *kind == crate::parser_kind(&["Term", "paren"])
                {
                    (Some(node), stack.0)
                } else {
                    stack
                };
                pending.extend(args.iter().rev().map(|arg| (arg, next)));
            }
            Ok(())
        }
        let expander = Self {
            expansions: MacroScopes::taken(self.expansions.get()),
            ..self.clone()
        };
        let mut remaining = 1 << 20;
        walk(
            &expander,
            syntax,
            (None, None),
            0,
            &mut remaining,
            &mut visit,
        )
    }

    /// Expand every node of a notation this file declared, as its `macro_rules` would: the
    /// template with the node's children in place of its variables, and every other identifier
    /// of the template given a fresh macro scope (`Name.addMacroScope`), so it refers to what the
    /// declaration referred to rather than to a binder at the use. Notation inside an expansion
    /// is expanded too, to a bounded depth.
    pub fn expand(&self, syntax: &Syntax) -> Result<Syntax, &'static str> {
        if self.rules.is_empty()
            && self.interpolation_kinds.is_empty()
            && self.scoped_expansion_kinds.is_empty()
            && !contains_debug_trace(syntax)
        {
            return Ok(if pattern_choices::contains(syntax) {
                pattern_choices::resolve(syntax)
            } else {
                syntax.clone()
            });
        }
        let mut expanded = self.expand_at(syntax, 0)?;
        atoms::anchor_preresolved(&mut expanded)?;
        if pattern_choices::contains(&expanded) {
            expanded = pattern_choices::resolve(&expanded);
        }
        Ok(expanded)
    }

    fn expand_at(&self, syntax: &Syntax, depth: usize) -> Result<Syntax, &'static str> {
        if depth > MAX_EXPANSION_DEPTH {
            return Err("notation expands past the expansion depth");
        }
        // A macro sees the original syntax of its arguments, not their expansions.
        // Ordinary (non-macro) children are still walked on an explicit stack.
        // Inside syntax quotations (`quot_depth > 0`), macros never expand quoted
        // template syntax; only nested antiquotation expressions (`$(e)`) step
        // back out by one quotation level.
        enum Task<'a> {
            Visit(&'a Syntax, atoms::Position, usize),
            Build(fln_syntax::source::SourceInfo, &'a Name, usize, usize),
        }
        let atom_rules = self.rules.keys().any(atoms::is_kind);
        // The rule table is fixed for this walk. Each occurrence still matches
        // its own operands and allocates its own macro scopes.
        let ident_rule = self.rules.get(&Name::from_components(["ident"]));
        let debug_trace = crate::parser_kind(&["Term", "dbgTrace"]);
        let mut tasks = vec![Task::Visit(syntax, atoms::Position::Term, 0)];
        let mut built: Vec<Syntax> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(syntax, _, quot_depth) if quot_depth > 0 => match syntax {
                    Syntax::Node { info, kind, args } => {
                        if is_quotation_node(kind) {
                            tasks.push(Task::Build(*info, kind, args.len(), quot_depth));
                            tasks.extend(args.iter().rev().map(|child| {
                                Task::Visit(child, atoms::Position::Term, quot_depth + 1)
                            }));
                        } else if *kind == Name::from_components(["antiquotNestedExpr"])
                            && args.len() == 3
                        {
                            tasks.push(Task::Build(*info, kind, 3, quot_depth));
                            tasks.push(Task::Visit(&args[2], atoms::Position::Term, quot_depth));
                            tasks.push(Task::Visit(
                                &args[1],
                                atoms::Position::Term,
                                quot_depth - 1,
                            ));
                            tasks.push(Task::Visit(&args[0], atoms::Position::Term, quot_depth));
                        } else {
                            tasks.push(Task::Build(*info, kind, args.len(), quot_depth));
                            tasks.extend(args.iter().rev().map(|child| {
                                Task::Visit(child, atoms::Position::Term, quot_depth)
                            }));
                        }
                    }
                    leaf => built.push(leaf.clone()),
                },
                Task::Visit(Syntax::Node { info, kind, args }, _, 0) if is_quotation_node(kind) => {
                    tasks.push(Task::Build(*info, kind, args.len(), 0));
                    tasks.extend(
                        args.iter()
                            .rev()
                            .map(|child| Task::Visit(child, atoms::Position::Term, 1)),
                    );
                }
                Task::Visit(syntax, position, 0)
                    if atom_rules
                        && (position == atoms::Position::Raw
                            || syntax.kind().is_some_and(atoms::raw_node)
                            || (matches!(
                                position,
                                atoms::Position::Binder | atoms::Position::AppHead
                            ) && matches!(syntax, Syntax::Ident { .. }))) =>
                {
                    built.push(syntax.clone());
                }
                Task::Visit(syntax @ Syntax::Ident { .. }, _, 0) => {
                    let args = std::slice::from_ref(syntax);
                    let mut expansion = None;
                    if let Some(rule) = ident_rule {
                        expansion = self.expand_rule(rule, args)?;
                    }
                    built.push(match expansion {
                        Some(expansion) => self.expand_at(&expansion, depth + 1)?,
                        None => syntax.clone(),
                    });
                }
                Task::Visit(syntax @ Syntax::Node { info, kind, args }, position, 0) => {
                    if let Some(rule) = self.rules.get(kind) {
                        let operands = if atoms::is_kind(kind) {
                            std::slice::from_ref(syntax)
                        } else {
                            args
                        };
                        if let Some(expansion) = self.expand_rule(rule, operands)? {
                            built.push(self.expand_at(&expansion, depth + 1)?);
                            continue;
                        }
                        if !atoms::is_kind(kind) {
                            return Err("no matching quoted macro rule");
                        }
                    }
                    if ident_rule.is_some()
                        && let Some(expansion) = atoms::field_abbreviation(syntax)
                    {
                        built.push(self.expand_at(&expansion, depth + 1)?);
                        continue;
                    }
                    if self.interpolation_kinds.contains(kind) {
                        let expansion = self.expand_interpolation(args)?;
                        built.push(self.expand_at(&expansion, depth + 1)?);
                        continue;
                    }
                    if self.scoped_expansion_kinds.contains(kind)
                        && let Some(expansion) = self.expand_scoped(kind, args)?
                    {
                        built.push(self.expand_at(&expansion, depth + 1)?);
                        continue;
                    }
                    tasks.push(Task::Build(*info, kind, args.len(), 0));
                    tasks.extend(args.iter().enumerate().rev().map(|(index, child)| {
                        let position = if atom_rules {
                            atoms::child(kind, index, position)
                        } else {
                            atoms::Position::Term
                        };
                        Task::Visit(child, position, 0)
                    }));
                }
                Task::Visit(leaf, _, _) => built.push(leaf.clone()),
                Task::Build(info, kind, count, quot_depth) => {
                    let args = built.split_off(built.len() - count);
                    if quot_depth == 0 && kind == &debug_trace {
                        built.push(self.expand_debug_trace(args)?);
                    } else {
                        built.push(Syntax::Node {
                            info,
                            kind: kind.clone(),
                            args,
                        });
                    }
                }
            }
        }
        built.pop().ok_or("an empty expansion")
    }

    /// The pin's builtin expandDbgTrace macro (Lean/Elab/BuiltinNotation.lean).
    /// Children are already expanded by the surrounding heap walk. The anonymous
    /// Unit binder cannot capture a user variable, and globals are resolved at
    /// their original declarations even under local or namespace shadowing.
    fn expand_debug_trace(&self, mut args: Vec<Syntax>) -> Result<Syntax, &'static str> {
        if args.len() != 4 {
            return Err("a dbg_trace syntax shape");
        }
        let body = args.pop().ok_or("a dbg_trace body")?;
        let separator = args.pop().ok_or("a dbg_trace separator")?;
        let argument = args.pop().ok_or("a dbg_trace argument")?;
        let keyword = args.pop().ok_or("a dbg_trace keyword")?;
        if !matches!(&keyword, Syntax::Atom { val, .. } if val == "dbg_trace")
            || !(matches!(&separator, Syntax::Atom { val, .. } if val == ";")
                || matches!(&separator, Syntax::Node { kind, args, .. }
                    if *kind == Name::from_components(["null"]) && args.is_empty()))
        {
            return Err("a dbg_trace keyword or continuation separator");
        }
        let global = |parts: &[&str]| {
            let name = Name::from_components(parts.iter().copied());
            Syntax::Ident {
                info: SourceInfo::None,
                raw_val: ByteSpan::empty_at(BytePos(0)).into(),
                val: Name::from_components(["_root_"]).append_core(&name),
                preresolved: vec![Preresolved::Decl {
                    name,
                    fields: Vec::new(),
                }],
            }
        };
        let app = |function: Syntax, arguments: Vec<Syntax>| {
            Syntax::node(
                crate::parser_kind(&["Term", "app"]),
                vec![function, null_node(arguments)],
            )
        };
        let message = if argument.kind() == Some(&Name::from_components(["interpolatedStrKind"])) {
            self.expand_interpolation(&[Syntax::atom(SourceInfo::None, "s!"), argument])?
        } else {
            app(global(&["ToString", "toString"]), vec![argument])
        };
        let thunk = Syntax::node(
            crate::parser_kind(&["Term", "fun"]),
            vec![
                Syntax::atom(SourceInfo::None, "fun"),
                Syntax::node(
                    crate::parser_kind(&["Term", "basicFun"]),
                    vec![
                        null_node(vec![Syntax::node(
                            crate::parser_kind(&["Term", "hole"]),
                            vec![Syntax::atom(SourceInfo::None, "_")],
                        )]),
                        null_node(Vec::new()),
                        Syntax::atom(SourceInfo::None, "=>"),
                        body,
                    ],
                ),
            ],
        );
        Ok(app(global(&["dbgTrace"]), vec![message, thunk]))
    }

    /// Native `Init.Data.ToString.Macro` expansion, following
    /// `Lean.TSyntax.expandInterpolatedStr{Chunks}` in `Init/Meta/Defs.lean`.
    /// Literal chunks and holes both call the imported `ToString.toString`; `++` then uses
    /// ordinary operator elaboration and instance synthesis. No value is rendered here.
    fn expand_interpolation(&self, args: &[Syntax]) -> Result<Syntax, &'static str> {
        let [
            Syntax::Atom { val: head, .. },
            Syntax::Node {
                kind, args: chunks, ..
            },
        ] = args
        else {
            return Err("a string interpolation's syntax shape");
        };
        if head != "s!" || *kind != Name::from_components(["interpolatedStrKind"]) {
            return Err("a string interpolation's syntax kind");
        }
        let scope = self
            .expansions
            .get()
            .checked_add(1)
            .ok_or("macro scope limit")?;
        self.expansions.set(scope);
        let global = |path: &[&str]| -> Result<Syntax, &'static str> {
            let declaration = Name::from_components(path.iter().copied());
            let absolute = Name::from_components(["_root_"]).append_core(&declaration);
            Ok(Syntax::Ident {
                info: SourceInfo::None,
                raw_val: ByteSpan::empty_at(BytePos(0)).into(),
                val: fln_syntax::hygiene::add_macro_scope(&self.context, &absolute, scope)
                    .map_err(|_| "an interpolation name that cannot take a macro scope")?,
                preresolved: vec![Preresolved::Decl {
                    name: declaration,
                    fields: Vec::new(),
                }],
            })
        };
        let convert = |value: Syntax| -> Result<Syntax, &'static str> {
            Ok(Syntax::node(
                crate::parser_kind(&["Term", "app"]),
                vec![global(&["ToString", "toString"])?, null_node(vec![value])],
            ))
        };
        let mut result = None;
        for chunk in chunks {
            let value = if chunk.kind() == Some(&Name::from_components(["interpolatedStrLitKind"]))
            {
                let literal = interpolation_literal(chunk)?;
                if literal.0.is_empty() {
                    continue;
                }
                literal.1
            } else {
                chunk.clone()
            };
            let value = convert(value)?;
            result = Some(match result {
                None => value,
                Some(previous) => Syntax::node(
                    Name::from_components(["term_++_"]),
                    vec![previous, Syntax::atom(SourceInfo::None, "++"), value],
                ),
            });
        }
        let result = match result {
            Some(result) => result,
            None => convert(Syntax::node(
                Name::from_components(["str"]),
                vec![Syntax::atom(SourceInfo::None, "\"\"")],
            ))?,
        };
        Ok(Syntax::node(
            crate::parser_kind(&["Term", "typeAscription"]),
            vec![
                crate::hygienic_lparen(Syntax::atom(SourceInfo::None, "(")),
                result,
                Syntax::atom(SourceInfo::None, ":"),
                null_node(vec![global(&["String"])?]),
                Syntax::atom(SourceInfo::None, ")"),
            ],
        ))
    }

    /// Every attempted registration receives a fresh scope, including one
    /// which throws unsupported before an older registration succeeds.
    fn expand_rule(
        &self,
        rule: &NotationRule,
        args: &[Syntax],
    ) -> Result<Option<Syntax>, &'static str> {
        let selected = rule.matching_case(args, || {
            let scope = self
                .expansions
                .get()
                .checked_add(1)
                .ok_or("macro scope limit")?;
            self.expansions.set(scope);
            Ok(())
        })?;
        selected
            .map(|selected| {
                quotation::templates::instantiate(
                    selected,
                    args,
                    &self.context,
                    self.expansions.get(),
                )
            })
            .transpose()
    }
}

/// Literal identifier positions with the pin's raw-label semantics.
/// Quotation name resolution and instantiation share this distinction: a label
/// is neither a global reference nor a local binder. Its value expression is.
pub fn raw_identifier_slot(kind: &Name, index: usize) -> bool {
    [
        ("namedArgument", 1),
        ("structInstLVal", 0),
        ("proj", 2),
        ("dotIdent", 1),
        ("pipeProj", 2),
    ]
    .iter()
    .any(|(leaf, slot)| {
        index == *slot && *kind == Name::from_components(["Lean", "Parser", "Term", leaf])
    })
}

/// Native operations accepted by the pure source macro compiler after ordinary
/// source name resolution. User declarations with the same spelling are not
/// implementations of these operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MacroBuiltin {
    Pure,
    ThrowUnsupported,
    WithRef,
    SyntaxIsMissing,
}

/// These nodes quote syntax instead of using the enclosed terms or tactics.
fn is_quotation_node(kind: &Name) -> bool {
    matches!(
        kind.leaf_view(),
        LeafView::Str("quot" | "quotSeq" | "dynamicQuot")
    ) && (*kind == crate::parser_kind(&["Term", "quot"])
        || *kind == crate::parser_kind(&["Term", "quotSeq"])
        || *kind == crate::parser_kind(&["Term", "dynamicQuot"])
        || *kind == crate::parser_kind(&["Tactic", "quot"])
        || *kind == crate::parser_kind(&["Tactic", "quotSeq"])
        || *kind == crate::parser_kind(&["Command", "quot"]))
}

// A numeric root is not a parser kind expressible by a source identifier.
// Keep the capture inside the template so substitution, persistence and
// unused-variable accounting cannot drop the dependency.
fn reference_kind() -> Name {
    Name::str(Name::num(Name::anonymous(), 0), "withRef")
}

fn missing_case_kind() -> Name {
    Name::str(Name::num(Name::anonymous(), 0), "ifMissing")
}

fn raw_input_kind() -> Name {
    Name::str(Name::num(Name::anonymous(), 0), "rawStx")
}

/// Preserve the slot that accepts raw Syntax after stripping the surrounding
/// antiquotation. A plain typed splice cannot consume a captured keyword.
pub fn quotation_raw_input(syntax: &Syntax) -> Result<Option<&Name>, &'static str> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(None);
    };
    if kind.leaf_view() != LeafView::Str("rawStx") || *kind != raw_input_kind() {
        return Ok(None);
    }
    let [Syntax::Ident { val, .. }] = args.as_slice() else {
        return Err("a malformed raw syntax capture");
    };
    Ok(Some(val))
}

/// A terminal choice between two syntax quotations. The capture name stays
/// in the template so that scope resolution and persistence see its use.
pub struct MissingCase<'a> {
    pub variable: &'a Name,
    pub missing: &'a Syntax,
    pub present: &'a Syntax,
}

/// Decode the same checked branch for source expansion and both producers.
pub fn quotation_missing_case(rhs: &Syntax) -> Result<Option<MissingCase<'_>>, &'static str> {
    let Syntax::Node { kind, args, .. } = rhs else {
        return Ok(None);
    };
    if kind.leaf_view() != LeafView::Str("ifMissing") || *kind != missing_case_kind() {
        return Ok(None);
    }
    let [Syntax::Ident { val, .. }, missing, present] = args.as_slice() else {
        return Err("a malformed missing-syntax conditional");
    };
    Ok(Some(MissingCase {
        variable: val,
        missing,
        present,
    }))
}

/// A named `token%$id` binds raw Syntax in a pattern. In a template the
/// token is literal and only its source information comes from the capture.
pub fn token_antiquotation(syntax: &Syntax) -> Result<Option<(&str, &Name)>, &'static str> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(None);
    };
    if kind.leaf_view() != LeafView::Str("token_antiquot") || !kind.parent().is_anonymous() {
        return Ok(None);
    }
    if let [
        Syntax::Atom { val, .. },
        Syntax::Atom { val: percent, .. },
        Syntax::Atom { val: dollar, .. },
        Syntax::Ident { val: name, .. },
    ] = args.as_slice()
        && percent == "%"
        && dollar == "$"
        && !name.is_anonymous()
        && !val.is_empty()
    {
        return Ok(Some((val, name)));
    }
    Err("a token antiquotation without a literal token and a named capture")
}

/// Decode a scoped quotation for expansion and both compiler backends.
/// The first child names a scalar capture, never a literal identifier.
pub fn quotation_reference(syntax: &Syntax) -> Result<Option<(&Name, &Syntax)>, &'static str> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Ok(None);
    };
    if kind.leaf_view() != LeafView::Str("withRef") || *kind != reference_kind() {
        return Ok(None);
    }
    let [Syntax::Ident { val, .. }, body] = args.as_slice() else {
        return Err("a malformed scoped quotation");
    };
    Ok(Some((val, body)))
}

/// What a node of a notation the file declared expands to: `elabNotation`'s `macro_rules` (the
/// right-hand side, each variable standing for the child it binds), or for a mixfix command
/// `expandMixfix`'s notation (`f lhs rhs`, `f arg`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotationRule {
    /// Child-index path from the node's arguments, and the variable it binds.
    pub variables: Vec<(Vec<usize>, Name)>,
    pub rhs: Syntax,
    /// This matched clause throws `Macro.throwUnsupported`, producing no
    /// syntax. Its `rhs` is `Missing`; dispatch skips the remaining clauses of
    /// this registration before trying an older macro registration.
    pub throws_unsupported: bool,
    /// Check names at the definition site for notation and explicitly
    /// prechecked term quotations. Ordinary quotations defer unknown names.
    pub prechecked: bool,
    /// Quoted pattern, including retained MacroArgUtil patterns for direct
    /// sequence arguments. `None` is an unconditional notation/macro template.
    pub pattern: Option<Syntax>,
    /// Source buffer addressed by this clause's quotation spans, after pre-resolution.
    pub source: Option<Arc<[u8]>>,
    /// The first clause of one macro registration. Later clauses in that same
    /// registration share its MacroM scope; a new registration gets a fresh one.
    /// Every complete chain starts with `true`, including after native replay.
    pub starts_registration: bool,
    /// Remaining clauses in execution order. Each entry is a leaf, not another chain.
    pub fallbacks: Vec<NotationRule>,
}

impl NotationRule {
    /// A prechecked macro_rules clause still dispatches on its pattern.
    /// It cannot serve as a notation operator or inherit its reference policy.
    pub fn is_notation(&self) -> bool {
        self.prechecked && self.pattern.is_none()
    }

    pub fn cases(&self) -> impl Iterator<Item = &Self> {
        std::iter::once(self).chain(&self.fallbacks)
    }
}

/// Expansions nest no deeper: a notation whose template reaches itself is refused.
const MAX_EXPANSION_DEPTH: usize = 32;

/// Convert one interpolation chunk (`"before{`, `}between{`, or `}after"`) to an
/// ordinary string literal. `decodeInterpStrLit` additionally accepts `\{`; all other
/// escapes and string gaps retain the ordinary literal decoder's semantics.
fn interpolation_literal(chunk: &Syntax) -> Result<(String, Syntax), &'static str> {
    let Syntax::Node { args, .. } = chunk else {
        return Err("an interpolation literal node");
    };
    let [Syntax::Atom { info, val }] = args.as_slice() else {
        return Err("an interpolation literal atom");
    };
    if !val.starts_with(['"', '}']) || !val.ends_with(['"', '{']) || val.len() < 2 {
        return Err("an interpolation literal's delimiters");
    }
    let mut spelling = String::from("\"");
    let mut chars = val[1..val.len() - 1].chars();
    while let Some(c) = chars.next() {
        if matches!(c, '{' | '"') {
            return Err("an unescaped interpolation delimiter inside a literal chunk");
        }
        if c != '\\' {
            spelling.push(c);
            continue;
        }
        let escaped = chars.next().ok_or("an unfinished interpolation escape")?;
        if escaped != '{' {
            spelling.push('\\');
        }
        spelling.push(escaped);
    }
    spelling.push('"');
    let value = decode_string(&spelling).ok_or("an invalid interpolation escape")?;
    let info = match (info.pos(false), info.end_pos(false)) {
        (Some(pos), Some(end_pos)) => SourceInfo::Synthetic {
            pos,
            end_pos,
            canonical: false,
        },
        _ => SourceInfo::None,
    };
    Ok((
        value,
        Syntax::node(
            Name::from_components(["str"]),
            vec![Syntax::atom(info, spelling)],
        ),
    ))
}

/// `expandMixfix`'s operand names, hygienic in its quotation: they can meet no user name.
fn mixfix_variable(base: &str) -> Name {
    fln_syntax::hygiene::add_macro_scope(
        &Name::from_components(["Lean", "Elab", "Command", "expandMixfix"]),
        &Name::from_components([base]),
        1,
    )
    .expect("invariant: a plain name takes a macro scope")
}

/// `expandMacroArg`'s syntax for one argument (`Lean/Elab/MacroArgUtil.lean`): an unnamed
/// argument is wrapped in `group` to give it arity one (`noWs`, `optConfig`), unless it is a
/// string atom, a repetition, an option or a separated list (the postfix forms are macros for
/// those), or an interpolated string; `withPosition` is looked through.
fn macro_item(item: StxItem, named: bool) -> StxItem {
    match item {
        StxItem::Atom(_)
        | StxItem::NonReserved(_)
        | StxItem::SepBy { .. }
        | StxItem::Postfix(..) => item,
        StxItem::Unary(name, inner)
            if matches!(
                simple(&name).as_deref(),
                Some("optional" | "many" | "many1" | "interpolatedStr")
            ) =>
        {
            StxItem::Unary(name, inner)
        }
        StxItem::Unary(name, mut inner)
            if simple(&name).as_deref() == Some("withPosition") && inner.len() == 1 =>
        {
            let only = inner.remove(0);
            StxItem::Unary(name, vec![macro_item(only, named)])
        }
        item if named => item,
        item => StxItem::Unary(Name::from_components(["group"]), vec![item]),
    }
}

/// A `macro`'s or `macro_rules`' variable `x` (`$x` in its quotations), hygienic: it can meet no
/// name the template or the use writes.
fn macro_variable(base: &Name) -> Name {
    fln_syntax::hygiene::add_macro_scope(
        &Name::from_components(["Lean", "Elab", "Command", "elabMacro"]),
        base,
        1,
    )
    .unwrap_or_else(|_| base.clone())
}

/// Read the pin's three quotation envelopes without erasing the category.
/// Source category quoters have a Term.quot around a `<category>.quot` node
/// (Elab.Syntax.declareSyntaxCatQuotParser); dynamic quoters carry its name.
fn quotation_contents(quotation: &Syntax) -> Option<(Name, &Syntax)> {
    let args = node_args(quotation)?;
    if kind_is(quotation, &["Lean", "Parser", "Term", "dynamicQuot"]) {
        let [_, category, _, contents, _] = args else {
            return None;
        };
        return Some((ident_name(category)?, contents));
    }
    if kind_is(quotation, &["Lean", "Parser", "Tactic", "quot"]) {
        let [_, contents, _] = args else {
            return None;
        };
        return Some((Name::from_components(["tactic"]), contents));
    }
    if kind_is(quotation, &["Lean", "Parser", "Command", "quot"]) {
        let [_, contents, _] = args else {
            return None;
        };
        return Some((Name::from_components(["command"]), contents));
    }
    if !kind_is(quotation, &["Lean", "Parser", "Term", "quot"]) {
        return None;
    }
    match args {
        [_, contents, _] => Some((Name::from_components(["term"]), contents)),
        [Syntax::Node { kind, args, .. }] if kind.leaf_view() == LeafView::Str("quot") => {
            let [_, contents, _] = args.as_slice() else {
                return None;
            };
            Some((kind.parent(), contents))
        }
        _ => None,
    }
}

/// The variable an antiquotation `$x` (any kind, named or not) binds; `None` for anything else
/// (a nested expression `$(e)`, an escaped `$$x`, a splice).
fn antiquotation_name(syntax: &Syntax) -> Option<Name> {
    let syntax = canonical_antiquotation(syntax)?;
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    if components(kind).last().map(String::as_str) != Some("antiquot") {
        return None;
    }
    match args.as_slice() {
        [Syntax::Atom { .. }, escapes, Syntax::Ident { val, .. }, _]
            if null_args(escapes).is_some_and(<[Syntax]>::is_empty) =>
        {
            Some(val.clone())
        }
        [Syntax::Atom { .. }, escapes, Syntax::Atom { val, .. }, _]
            if val == "_" && null_args(escapes).is_some_and(<[Syntax]>::is_empty) =>
        {
            Some(Name::from_components(["_"]))
        }
        _ => None,
    }
}

/// The pin's `isAntiquots` / `getCanonicalAntiquot`: a parser choice among
/// antiquotation kinds captures one syntax value. Binder identifiers produce
/// exactly this choice because both `ident` and `hole` accept anonymous `$x`.
fn canonical_antiquotation(syntax: &Syntax) -> Option<&Syntax> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    if kind.leaf_view() == LeafView::Str("antiquot") {
        return Some(syntax);
    }
    if *kind != Name::from_components(["choice"]) || args.len() > MAX_TEMPLATE_NODES {
        return None;
    }
    let first = args.first()?;
    args.iter()
        .all(|alternative| {
            matches!(alternative, Syntax::Node { kind, .. }
                if kind.leaf_view() == LeafView::Str("antiquot"))
        })
        .then_some(first)
}

/// Template nodes the macro body compiler walks before refusing.
const MAX_TEMPLATE_NODES: usize = 4096;

/// An identifier the template itself supplies: no source position of its own.
fn synthetic_ident(name: Name) -> Syntax {
    Syntax::Ident {
        info: fln_syntax::source::SourceInfo::None,
        raw_val: ByteSpan::empty_at(BytePos(0)).into(),
        val: name,
        preresolved: Vec::new(),
    }
}

const MAX_PREC: u32 = 1024;
const LEAD_PREC: u32 = 1022;
const DEFAULT_PRIORITY: u32 = 1000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AttrKind {
    Global,
    Scoped,
    Local,
}

struct Declaration {
    attr_kind: AttrKind,
    precedence: Option<u32>,
    name: Option<Name>,
    priority: Option<u32>,
    items: Vec<StxItem>,
    category: Name,
}

/// `ToParserDescrContext`.
#[derive(Debug, Clone)]
struct Context {
    category: Name,
    first: bool,
    left_recursive: bool,
    behavior: IdentBehavior,
}

impl Context {
    /// `withNestedParser`.
    fn nested(&self) -> Context {
        Context {
            first: false,
            left_recursive: false,
            ..self.clone()
        }
    }
}

/// One item of a `syntax` command (category `stx`), as its tree spells it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum StxItem {
    Atom(String),
    NonReserved(String),
    Unicode(String, String, bool),
    Cat(Name, Option<u32>),
    Paren(Vec<StxItem>),
    Unary(Name, Vec<StxItem>),
    Binary(Name, Vec<StxItem>, Vec<StxItem>),
    SepBy {
        items: Vec<StxItem>,
        separator: String,
        printed: Option<Vec<StxItem>>,
        trailing: bool,
        at_least_one: bool,
    },
    /// `p*`, `p+`, `p?`, `p,*`, `p,+`, `p,*,?`, `p,+,?`.
    Postfix(String, Box<StxItem>),
    OrElse(Box<StxItem>, Box<StxItem>),
    Not(Box<StxItem>),
}

fn private_name(module: &Name, name: &Name) -> Name {
    // `mkPrivateName`: `_private` ++ the module ++ `0` ++ the name.
    let header = Name::str(Name::anonymous(), "_private").append_core(module);
    Name::num(header, 0).append_core(name)
}

/// `mkParserSeq`: juxtaposition, left-nested.
fn parser_seq(parts: Vec<(Descr, usize)>) -> Result<(Descr, usize), &'static str> {
    let mut parts = parts.into_iter();
    let (mut descr, mut stack) = parts.next().ok_or("an empty syntax sequence")?;
    for (next, size) in parts {
        descr = Descr::Binary(
            Name::from_components(["andthen"]),
            Box::new(descr),
            Box::new(next),
        );
        stack += size;
    }
    Ok((descr, stack))
}

/// `ensureUnaryOutput`.
fn ensure_unary((descr, stack): (Descr, usize)) -> Descr {
    if stack == 1 {
        descr
    } else {
        Descr::Unary(Name::from_components(["group"]), Box::new(descr))
    }
}

/// `isValidAtom`.
fn valid_atom(text: &str) -> Result<(), &'static str> {
    let trimmed = text.trim_matches(|c: char| c.is_ascii_whitespace());
    let mut chars = trimmed.chars();
    let Some(first) = chars.next() else {
        return Err("an empty atom");
    };
    let second = chars.next();
    let valid = (first != '\'' || trimmed.starts_with("''"))
        && first != '"'
        && first != '«'
        && !(first == '`' && second.is_none_or(|c| fln_syntax::token::is_id_first(c) || c == '«'))
        && !first.is_ascii_digit()
        && !trimmed.chars().any(char::is_whitespace);
    if valid {
        Ok(())
    } else {
        Err("an atom the pin refuses")
    }
}

/// `isAtomLikeSyntax` over a sequence.
fn atom_like_seq(items: &[StxItem]) -> bool {
    match (items.first(), items.last()) {
        (Some(first), Some(last)) => atom_like(first) && atom_like(last),
        _ => false,
    }
}

fn atom_like(item: &StxItem) -> bool {
    match item {
        StxItem::Atom(_) => true,
        StxItem::Paren(items) => atom_like_seq(items),
        _ => false,
    }
}

/// `mkNameFromParserSyntax`'s visit, after the category's name: each string atom of the tree
/// trimmed, its whitespace made `_` and capitalized; each category `_`.
fn name_from_items(items: &[StxItem]) -> String {
    let mut out = String::new();
    for item in items {
        name_from_item(item, &mut out);
    }
    out
}

fn push_name_atom(text: &str, out: &mut String) {
    let trimmed = text.trim_matches(|c: char| c.is_ascii_whitespace());
    let mut chars = trimmed.chars();
    if let Some(first) = chars.next() {
        out.push(first.to_ascii_uppercase());
        out.extend(chars.map(|c| if c.is_whitespace() { '_' } else { c }));
    }
}

fn name_from_item(item: &StxItem, out: &mut String) {
    match item {
        StxItem::Atom(text) | StxItem::NonReserved(text) | StxItem::Unicode(text, _, _) => {
            push_name_atom(text, out);
        }
        StxItem::Cat(..) => out.push('_'),
        StxItem::Paren(items) | StxItem::Unary(_, items) => {
            items.iter().for_each(|item| name_from_item(item, out));
        }
        StxItem::Binary(_, left, right) => {
            left.iter()
                .chain(right)
                .for_each(|item| name_from_item(item, out));
        }
        // The tree's string children in order: the items, the separator literal, then the
        // printed separator's items.
        StxItem::SepBy {
            items,
            separator,
            printed,
            ..
        } => {
            items.iter().for_each(|item| name_from_item(item, out));
            push_name_atom(separator, out);
            printed
                .iter()
                .flatten()
                .for_each(|item| name_from_item(item, out));
        }
        StxItem::Postfix(_, operand) | StxItem::Not(operand) => name_from_item(operand, out),
        StxItem::OrElse(left, right) => {
            name_from_item(left, out);
            name_from_item(right, out);
        }
    }
}

fn null_args(syntax: &Syntax) -> Option<&[Syntax]> {
    match syntax {
        Syntax::Node { kind, args, .. } if components(kind) == ["null"] => Some(args),
        _ => None,
    }
}

/// Any node's children.
fn node_args(syntax: &Syntax) -> Option<&[Syntax]> {
    match syntax {
        Syntax::Node { args, .. } => Some(args),
        _ => None,
    }
}

fn kind_is(syntax: &Syntax, path: &[&str]) -> bool {
    matches!(syntax, Syntax::Node { kind, .. } if components(kind) == path)
}

fn ident_name(syntax: &Syntax) -> Option<Name> {
    match syntax {
        Syntax::Ident { val, .. } => Some(val.clone()),
        _ => None,
    }
}

/// A `str` node's value.
fn string_value(syntax: &Syntax) -> Option<String> {
    match syntax {
        Syntax::Node { kind, args, .. } if components(kind) == ["str"] => match args.as_slice() {
            [Syntax::Atom { val, .. }] => decode_string(val),
            _ => None,
        },
        _ => None,
    }
}

fn number_value(syntax: &Syntax) -> Option<u32> {
    match syntax {
        Syntax::Node { kind, args, .. } if components(kind) == ["num"] => match args.as_slice() {
            [Syntax::Atom { val, .. }] => val.parse().ok(),
            _ => None,
        },
        _ => None,
    }
}

fn attr_kind_of(syntax: &Syntax) -> Result<AttrKind, &'static str> {
    let Syntax::Node { args, .. } = syntax else {
        return Err("an attribute kind");
    };
    let [slot] = args.as_slice() else {
        return Err("an attribute kind");
    };
    match null_args(slot) {
        Some([]) => Ok(AttrKind::Global),
        Some([modifier]) if kind_is(modifier, &["Lean", "Parser", "Term", "scoped"]) => {
            Ok(AttrKind::Scoped)
        }
        Some([modifier]) if kind_is(modifier, &["Lean", "Parser", "Term", "local"]) => {
            Ok(AttrKind::Local)
        }
        _ => Err("an attribute kind"),
    }
}

/// `evalPrec` over the `prec` category's builtin forms.
fn prec_value(syntax: &Syntax) -> Option<u32> {
    if let Some(n) = number_value(syntax) {
        return Some(n);
    }
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    let path = components(kind);
    match path
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["precMax"] => Some(1024),
        ["precArg"] => Some(1023),
        ["precLead"] => Some(1022),
        ["precMin"] => Some(10),
        ["precMin1"] => Some(11),
        ["prec(_)"] => prec_value(args.get(1)?),
        ["Lean", "Parser", "Syntax", "addPrec"] => {
            prec_value(args.first()?)?.checked_add(prec_value(args.get(2)?)?)
        }
        ["Lean", "Parser", "Syntax", "subPrec"] => {
            Some(prec_value(args.first()?)?.saturating_sub(prec_value(args.get(2)?)?))
        }
        _ => None,
    }
}

/// `evalPrio` over the `prio` category's builtin forms.
fn prio_value(syntax: &Syntax) -> Option<u32> {
    if let Some(n) = number_value(syntax) {
        return Some(n);
    }
    let Syntax::Node { kind, args, .. } = syntax else {
        return None;
    };
    let path = components(kind);
    match path
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["prioDefault"] => Some(1000),
        ["prioLow"] => Some(100),
        ["prioMid"] => Some(500),
        ["prioHigh"] => Some(10000),
        ["Lean", "Parser", "Syntax", "addPrio"] => {
            prio_value(args.first()?)?.checked_add(prio_value(args.get(2)?)?)
        }
        ["Lean", "Parser", "Syntax", "subPrio"] => {
            Some(prio_value(args.first()?)?.saturating_sub(prio_value(args.get(2)?)?))
        }
        _ => None,
    }
}

/// A `precedence` node (`":" prec`).
fn precedence_value(syntax: &Syntax) -> Option<u32> {
    match syntax {
        Syntax::Node { args, .. } if kind_is(syntax, &["Lean", "Parser", "precedence"]) => {
            prec_value(args.get(1)?)
        }
        _ => None,
    }
}

/// `optPrecedence`: a null node holding a `precedence`, or nothing.
fn optional_precedence(syntax: &Syntax) -> Result<Option<u32>, &'static str> {
    match null_args(syntax) {
        Some([]) => Ok(None),
        Some([precedence]) => precedence_value(precedence)
            .map(Some)
            .ok_or("a precedence this does not evaluate"),
        _ => Err("an optional precedence"),
    }
}

/// `optNamedName` / `optNamedPrio`: `(name := x)` or `(priority := p)`, read by `value`.
fn named<T>(syntax: &Syntax, value: fn(&Syntax) -> Option<T>) -> Result<Option<T>, &'static str> {
    match null_args(syntax) {
        Some([]) => Ok(None),
        Some([Syntax::Node { args, .. }]) => match args.as_slice() {
            [_, _, _, found, _] => value(found).map(Some).ok_or("a named argument's value"),
            _ => Err("a named argument"),
        },
        _ => Err("a named argument"),
    }
}

pub(crate) type PartitionSyntaxHeads = (BTreeSet<String>, bool);

/// Conservative FIRST atoms for a source header's generated `stx` tree.
/// This discovers file boundaries only; declaration admission and parser
/// registration still validate the complete source command.
pub(crate) fn partition_syntax_heads(
    syntax: &Syntax,
) -> Result<Option<PartitionSyntaxHeads>, crate::builtin_interpreter::ParserResourceLimit> {
    // `stx_item` and its consumers recurse. Bound the generated tree before
    // converting it, even though the parser VM itself uses heap frames.
    let mut pending = vec![(syntax, 0_usize)];
    while let Some((node, depth)) = pending.pop() {
        if depth > MAX_DESCR_DEPTH {
            return Err(crate::builtin_interpreter::ParserResourceLimit::Depth);
        }
        if let Syntax::Node { args, .. } = node {
            pending.extend(args.iter().map(|arg| (arg, depth + 1)));
        }
    }
    let Ok(item) = stx_item(syntax) else {
        return Ok(None);
    };
    Ok(partition_item_heads(&item))
}

fn partition_sequence_heads(items: &[StxItem]) -> Option<PartitionSyntaxHeads> {
    let mut heads = BTreeSet::new();
    let mut nullable = true;
    for item in items {
        let (next, empty) = partition_item_heads(item)?;
        if nullable {
            heads.extend(next);
            nullable = empty;
        }
    }
    Some((heads, nullable))
}

fn partition_item_heads(item: &StxItem) -> Option<PartitionSyntaxHeads> {
    let atom = |text: &str| {
        valid_atom(text).ok()?;
        Some(
            text.trim_matches(|c: char| c.is_ascii_whitespace())
                .to_owned(),
        )
    };
    let empty = || (BTreeSet::new(), true);
    let unknown = || (BTreeSet::new(), false);
    Some(match item {
        StxItem::Atom(text) | StxItem::NonReserved(text) => {
            ([atom(text)?].into_iter().collect(), false)
        }
        StxItem::Unicode(text, ascii, _) => {
            ([atom(text)?, atom(ascii)?].into_iter().collect(), false)
        }
        StxItem::Cat(name, None)
            if simple(name).is_some_and(|alias| no_input(&alias) || alias == "noWs") =>
        {
            empty()
        }
        StxItem::Cat(..) => unknown(),
        StxItem::Paren(items) => partition_sequence_heads(items)?,
        StxItem::Unary(name, items) => match simple(name).as_deref() {
            Some("optional" | "many") => {
                let (heads, _) = partition_sequence_heads(items)?;
                (heads, true)
            }
            Some("notFollowedBy") => empty(),
            Some("many1") => partition_sequence_heads(items)?,
            _ if input_wrapper(name) => partition_sequence_heads(items)?,
            _ => unknown(),
        },
        StxItem::Binary(name, left, right) => match simple(name).as_deref() {
            Some("andthen") => {
                let (mut heads, nullable) = partition_sequence_heads(left)?;
                let (next, empty) = partition_sequence_heads(right)?;
                if nullable {
                    heads.extend(next);
                }
                (heads, nullable && empty)
            }
            Some("orelse") => {
                let (mut heads, left_empty) = partition_sequence_heads(left)?;
                let (next, right_empty) = partition_sequence_heads(right)?;
                heads.extend(next);
                (heads, left_empty || right_empty)
            }
            _ => unknown(),
        },
        StxItem::SepBy {
            items,
            separator,
            at_least_one,
            ..
        } => {
            valid_atom(separator).ok()?;
            let (heads, nullable) = partition_sequence_heads(items)?;
            (heads, nullable || !at_least_one)
        }
        StxItem::Postfix(postfix, operand) => {
            let (heads, nullable) = partition_item_heads(operand)?;
            match postfix.as_str() {
                "?" | "*" | ",*" | ",*,?" => (heads, true),
                "+" | ",+" | ",+,?" => (heads, nullable),
                _ => return None,
            }
        }
        StxItem::OrElse(left, right) => {
            let (mut heads, left_empty) = partition_item_heads(left)?;
            let (next, right_empty) = partition_item_heads(right)?;
            heads.extend(next);
            (heads, left_empty || right_empty)
        }
        StxItem::Not(_) => empty(),
    })
}

/// One `stx` tree, as `syntax_decls` builds it.
fn stx_item(syntax: &Syntax) -> Result<StxItem, &'static str> {
    let Syntax::Node { kind, args, .. } = syntax else {
        return Err("an stx item");
    };
    let path = components(kind);
    let path: Vec<&str> = path.iter().map(String::as_str).collect();
    let items = |syntax: &Syntax| -> Result<Vec<StxItem>, &'static str> {
        null_args(syntax)
            .ok_or("an stx sequence")?
            .iter()
            .map(stx_item)
            .collect()
    };
    Ok(match (path.as_slice(), args.as_slice()) {
        (["Lean", "Parser", "Syntax", "atom"], [string]) => {
            StxItem::Atom(string_value(string).ok_or("an atom's string")?)
        }
        (["Lean", "Parser", "Syntax", "nonReserved"], [_, string]) => {
            StxItem::NonReserved(string_value(string).ok_or("an atom's string")?)
        }
        (["Lean", "Parser", "Syntax", "unicodeAtom"], [_, text, _, ascii, preserve, _]) => {
            StxItem::Unicode(
                string_value(text).ok_or("a unicode atom")?,
                string_value(ascii).ok_or("a unicode atom")?,
                null_args(preserve).is_some_and(|args| !args.is_empty()),
            )
        }
        (["Lean", "Parser", "Syntax", "cat"], [name, precedence]) => StxItem::Cat(
            ident_name(name).ok_or("a parser name")?,
            optional_precedence(precedence)?,
        ),
        (["Lean", "Parser", "Syntax", "paren"], [_, inner, _]) => StxItem::Paren(items(inner)?),
        (["Lean", "Parser", "Syntax", "unary"], [name, _, inner, _]) => {
            StxItem::Unary(ident_name(name).ok_or("an alias name")?, items(inner)?)
        }
        (["Lean", "Parser", "Syntax", "binary"], [name, _, left, _, right, _]) => StxItem::Binary(
            ident_name(name).ok_or("an alias name")?,
            items(left)?,
            items(right)?,
        ),
        (
            ["Lean", "Parser", "Syntax", which @ ("sepBy" | "sepBy1")],
            [_, inner, _, separator, printed, trailing, _],
        ) => StxItem::SepBy {
            items: items(inner)?,
            separator: string_value(separator).ok_or("a separator")?,
            printed: match null_args(printed) {
                Some([]) => None,
                Some([_, sequence]) => Some(items(sequence)?),
                _ => return Err("a printed separator"),
            },
            trailing: null_args(trailing).is_some_and(|args| !args.is_empty()),
            at_least_one: *which == "sepBy1",
        },
        ([postfix], [operand, _]) if postfix.starts_with("stx_") && *postfix != "stx_<|>_" => {
            StxItem::Postfix(
                postfix["stx_".len()..].to_string(),
                Box::new(stx_item(operand)?),
            )
        }
        (["stx_<|>_"], [left, _, right]) => {
            StxItem::OrElse(Box::new(stx_item(left)?), Box::new(stx_item(right)?))
        }
        (["stx!_"], [_, operand]) => StxItem::Not(Box::new(stx_item(operand)?)),
        _ => return Err("an stx item this does not translate"),
    })
}

/// `expandNotationItemIntoSyntaxItem`: an identifier becomes `term` at its precedence.
fn notation_item(syntax: &Syntax) -> Result<StxItem, &'static str> {
    if let Some(text) = string_value(syntax) {
        return Ok(StxItem::Atom(text));
    }
    match syntax {
        Syntax::Node { args, .. }
            if kind_is(syntax, &["Lean", "Parser", "Command", "identPrec"]) =>
        {
            let [_, precedence] = args.as_slice() else {
                return Err("a notation item");
            };
            Ok(StxItem::Cat(
                Name::from_components(["term"]),
                optional_precedence(precedence)?,
            ))
        }
        _ if kind_is(syntax, &["Lean", "Parser", "Syntax", "unicodeAtom"]) => stx_item(syntax),
        _ => Err("a notation item"),
    }
}

thread_local! {
    static ACTIVE: RefCell<Vec<Arc<ActiveGrammar>>> = const { RefCell::new(Vec::new()) };
}

struct Entered;

impl Drop for Entered {
    fn drop(&mut self) {
        ACTIVE.with(|active| active.borrow_mut().pop());
    }
}

/// Run `parse` with `grammar` in effect: the lexer uses its table and the parser consults its
/// declarations.
pub fn with_grammar<R>(grammar: &Arc<ActiveGrammar>, parse: impl FnOnce() -> R) -> R {
    ACTIVE.with(|active| active.borrow_mut().push(Arc::clone(grammar)));
    let _entered = Entered;
    parse()
}

/// Run `parse` with no file grammar in effect, whatever the caller entered: the text of a
/// built-in expansion reads the same in every file, and may be kept for the next one.
pub fn without_grammar<R>(parse: impl FnOnce() -> R) -> R {
    struct Suspended(Vec<Arc<ActiveGrammar>>);
    impl Drop for Suspended {
        fn drop(&mut self) {
            ACTIVE.with(|active| *active.borrow_mut() = std::mem::take(&mut self.0));
        }
    }
    let _suspended = Suspended(ACTIVE.with(|active| active.take()));
    parse()
}

fn active() -> Option<Arc<ActiveGrammar>> {
    ACTIVE.with(|active| active.borrow().last().cloned())
}

/// Whether source parsing has selected an explicit file/scope grammar.
pub(crate) fn has_active_grammar() -> bool {
    ACTIVE.with(|active| !active.borrow().is_empty())
}

/// Whether the file's import closure declares `kind`, an `Init` syntax that the term parser
/// reads by hand (`[a, b]` is `Init.Data.List.Notation`'s, `xs[i]` `Init.GetElem`'s). A `prelude`
/// file importing less than its declaring module does not have it, as at the pin. With no file
/// grammar in effect the grammar is Init's, which declares it.
pub(crate) fn declares_kind(kind: &Name) -> bool {
    active().is_none_or(|grammar| {
        grammar
            .closure_kinds
            .as_ref()
            .is_none_or(|kinds| kinds.contains(kind))
    })
}

/// Call `lex` with the token table in effect: the active grammar's, or production's.
pub(crate) fn with_token_table<R>(lex: impl FnOnce(&TokenTable) -> R) -> R {
    match active() {
        Some(grammar) => lex(&grammar.table),
        None => lex(production_table()),
    }
}

/// File slicing may see a scoped artifact command before its opening directive
/// is applied. Its head is recognized here without exposing it to ordinary
/// lexing, parser dispatch or macro activation.
pub(crate) fn with_partition_token_table<R>(lex: impl FnOnce(&TokenTable) -> R) -> R {
    match active() {
        Some(grammar) => lex(grammar.partition_table.as_ref().unwrap_or(&grammar.table)),
        None => lex(production_table()),
    }
}

/// `interpolatedStrFn` (`Lean/Parser/Basic.lean`) for the active grammar: the string after an
/// interpolation head (`s!`) is not one string literal but chunks (`"a{`, `}b{`, `}"`, each a
/// string-literal token here) around terms lexed with the table, each term ending at the `}` that
/// closes its brace. The plain lexer read such a string as one literal, or, with a `"` inside a
/// hole, as several, so the run is re-lexed from the string on. A string this cannot read (no
/// closing quote, a refused token in a hole) is left as the plain lexer read it.
pub(crate) fn interpolate(
    text: &SourceText,
    table: &TokenTable,
    run: LexRun,
) -> Result<LexRun, BytePos> {
    interpolate_at(text, table, run, 0)
}

fn interpolate_at(
    text: &SourceText,
    table: &TokenTable,
    run: LexRun,
    depth: usize,
) -> Result<LexRun, BytePos> {
    let grammar = active();
    if grammar
        .as_ref()
        .is_none_or(|grammar| grammar.interpolated.is_empty())
        && !run.events.iter().any(|event| {
            matches!(event, Event::Token(LexedToken { kind: TokenKind::Symbol(symbol), .. })
                if symbol == "dbg_trace")
        })
    {
        return Ok(run);
    }
    let mut events = Vec::with_capacity(run.events.len());
    let mut pending = run.events.into_iter();
    while let Some(event) = pending.next() {
        let head = matches!(&event, Event::Token(LexedToken { kind: TokenKind::Symbol(symbol), .. })
            if symbol == "dbg_trace"
                || grammar.as_ref().is_some_and(|grammar| grammar.interpolated.contains(symbol.as_str())));
        events.push(event);
        if !head {
            continue;
        }
        let rest = pending.as_slice();
        let is_trivia = |event: &&Event| matches!(event, Event::Trivia(_));
        let trivia = rest.iter().take_while(is_trivia).count();
        let start = match rest.get(trivia) {
            Some(Event::Token(string)) => string.extent.start(),
            Some(Event::Refused { skipped, .. }) => skipped.start(),
            _ => continue,
        };
        if !text.as_str()[start.0..].starts_with('"') {
            continue;
        }
        // Lexical recursion happens before the syntax parser's own guard.
        // Propagate exhaustion immediately instead of retrying the remaining
        // nested strings as plain tokens at every level.
        if depth >= crate::NESTED_TERM_DEPTH {
            return Err(start);
        }
        let Some((chunks, end)) = interpolated_string(text, table, start, depth + 1)? else {
            continue;
        };
        events.extend(pending.by_ref().take(trivia));
        events.extend(chunks);
        pending = lex_run_from(text, table, end).events.into_iter();
    }
    Ok(LexRun { events })
}

/// The builtin diagnostic parser shares the exact chunk and hole reader used
/// by imported interpolation syntax. Reentry through a hole uses the parser's
/// existing host-stack bound, rather than creating an unbounded recursive lane.
pub(crate) fn interpolated_term(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    at: usize,
    end: usize,
) -> Option<(Syntax, usize)> {
    if crate::NESTED_TERMS.with(|open| open.get()) >= crate::NESTED_TERM_DEPTH {
        return None;
    }
    crate::NESTED_TERMS.with(|open| open.set(open.get() + 1));
    let _entered = crate::NestedTerm;
    let (mut items, next) = Run {
        leaves,
        view,
        tokens,
    }
    .interpolated(&Descr::Cat(Name::from_components(["term"]), 0), at, end, 0)?;
    if items.len() != 1 {
        return None;
    }
    Some((items.pop()?, next))
}

/// The events of one interpolated string at `start` (its opening quote), and where it ends.
fn interpolated_string(
    text: &SourceText,
    table: &TokenTable,
    start: BytePos,
    depth: usize,
) -> Result<Option<(Vec<Event>, BytePos)>, BytePos> {
    let mut refusal = None;
    let result = (|| {
        let source = text.as_str();
        let chunk = |from: usize, to: usize| {
            ByteSpan::new(BytePos(from), BytePos(to)).map(|extent| {
                Event::Token(LexedToken {
                    kind: TokenKind::Literal(LiteralKind::Str),
                    extent,
                })
            })
        };
        let mut out = Vec::new();
        let mut chunk_start = start.0;
        let mut at = start.0 + 1;
        loop {
            let c = source[at..].chars().next()?;
            match c {
                '\\' => {
                    at += 1;
                    at += source[at..].chars().next()?.len_utf8();
                }
                '"' => {
                    out.push(chunk(chunk_start, at + 1)?);
                    return Some((out, BytePos(at + 1)));
                }
                '{' => {
                    out.push(chunk(chunk_start, at + 1)?);
                    let mut nesting = 0usize;
                    let mut close = None;
                    let nested = match interpolate_at(
                        text,
                        table,
                        lex_run_from(text, table, BytePos(at + 1)),
                        depth,
                    ) {
                        Ok(run) => run,
                        Err(at) => {
                            refusal = Some(at);
                            return None;
                        }
                    };
                    for event in nested.events {
                        match &event {
                            Event::Refused { .. } => return None,
                            Event::Token(LexedToken {
                                kind: TokenKind::Symbol(symbol),
                                extent,
                            }) if symbol == "}" => {
                                if nesting == 0 {
                                    close = Some(extent.start().0);
                                    break;
                                }
                                nesting -= 1;
                            }
                            Event::Token(LexedToken {
                                kind: TokenKind::Symbol(symbol),
                                ..
                            }) if symbol == "{" => nesting += 1,
                            _ => {}
                        }
                        out.push(event);
                    }
                    chunk_start = close?;
                    at = chunk_start + 1;
                }
                c => at += c.len_utf8(),
            }
        }
    })();
    match refusal {
        Some(at) => Err(at),
        None => Ok(result),
    }
}

fn contains_debug_trace(syntax: &Syntax) -> bool {
    let kind = crate::parser_kind(&["Term", "dbgTrace"]);
    let mut pending = vec![syntax];
    while let Some(node) = pending.pop() {
        if node.kind() == Some(&kind) {
            return true;
        }
        if let Syntax::Node { args, .. } = node {
            pending.extend(args);
        }
    }
    false
}

/// Expand the entered grammar's notations and builtin diagnostic syntax, and settle `{a, b}` in
/// patterns (`pattern_choices`).
/// Builtins remain available to callers without a file grammar; all declaration
/// lookup and type-class synthesis still occur in ordinary elaboration.
pub fn expand_active(syntax: &Syntax) -> Result<Option<Syntax>, &'static str> {
    let builtin = contains_debug_trace(syntax) || pattern_choices::contains(syntax);
    if let Some(grammar) = active()
        && let Some(expander) = &grammar.expander
        && (builtin
            || !expander.rules.is_empty()
            || !expander.interpolation_kinds.is_empty()
            || !expander.scoped_expansion_kinds.is_empty())
    {
        return expander.expand(syntax).map(Some);
    }
    if !builtin {
        return Ok(None);
    }
    Expander {
        rules: Arc::new(BTreeMap::new()),
        interpolation_kinds: Arc::new(BTreeSet::new()),
        scoped_expansion_kinds: Arc::new(BTreeSet::new()),
        expansions: MacroScopes::taken(0),
        context: Name::anonymous(),
    }
    .expand(syntax)
    .map(Some)
}

/// Whether a parsed source command has both an active command parser and a
/// native quoted expansion. Parser or token metadata alone never grants one.
pub fn is_active_command_macro(syntax: &Syntax) -> bool {
    let Some(kind) = syntax.kind() else {
        return false;
    };
    active().is_some_and(|grammar| {
        grammar
            .expander
            .as_ref()
            .is_some_and(|expander| expander.rules.contains_key(kind))
            && grammar
                .commands
                .values()
                .flatten()
                .any(|index| grammar.decls[*index].decl == *kind)
    })
}

/// The active infix declarations spelled `symbol`.
pub(crate) fn infix(symbol: &str) -> Option<ExtensionInfix> {
    active()?.infix.get(symbol).copied()
}

/// A completed postfix still has a left binding power. Parentheses wrap
/// its node and, as for infix results, allow a tighter parser to follow.
pub(crate) fn postfix_precedence(term: &Syntax) -> Option<u16> {
    let Syntax::Node { kind, args, .. } = term else {
        return None;
    };
    let (kind, args) =
        if kind.leaf_view() == LeafView::Str("choice") && kind.parent().is_anonymous() {
            let Syntax::Node { kind, args, .. } = args.first()? else {
                return None;
            };
            (kind, args)
        } else {
            (kind, args)
        };
    let [_, Syntax::Atom { val, .. }] = args.as_slice() else {
        return None;
    };
    let grammar = active()?;
    let operator = grammar.infix.get(val)?;
    (operator.rhs_prec.is_none() && grammar.infix_kinds[operator.id as usize].contains(kind))
        .then_some(u16::from(operator.prec))
}

/// The active infix declarations spelled `symbol` when they outrank the default priority, so
/// that they replace a builtin operator spelled the same.
pub(crate) fn overriding_infix(symbol: &str) -> Option<ExtensionInfix> {
    let grammar = active()?;
    grammar
        .overriding
        .contains(symbol)
        .then(|| grammar.infix.get(symbol).copied())
        .flatten()
}

/// The node an [`ExtensionInfix`] of the active grammar builds over its operands: its kind's, or
/// the `choice` of each active declaration's.
pub(crate) fn infix_node(
    operator: ExtensionInfix,
    left: Syntax,
    atom: Syntax,
    right: Option<Syntax>,
) -> Syntax {
    let grammar =
        active().expect("invariant: an extension operator is built and reduced under one grammar");
    let kinds = &grammar.infix_kinds[operator.id as usize];
    debug_assert_eq!(operator.rhs_prec.is_some(), right.is_some());
    let mut args = vec![left, atom];
    args.extend(right);
    match kinds.as_slice() {
        [kind] => Syntax::node(kind.clone(), args),
        _ => Syntax::node(
            Name::from_components(["choice"]),
            kinds
                .iter()
                .map(|kind| Syntax::node(kind.clone(), args.clone()))
                .collect(),
        ),
    }
}

/// Select the unique highest-priority successful reading of a complete range.
/// All candidates consume the same input, so longestMatchStep compares priority.
/// Tied winners still require a choice node these adapters do not yet build.
#[derive(Default)]
struct UniquePriorityParse {
    reading: Option<(Syntax, u32)>,
    tied: bool,
}

impl UniquePriorityParse {
    fn consider(&mut self, syntax: &Syntax, priority: u32) {
        match self.reading.as_ref().map(|(_, priority)| *priority) {
            Some(best) if best > priority => {}
            Some(best) if best == priority => self.tied = true,
            _ => {
                self.reading = Some((syntax.clone(), priority));
                self.tied = false;
            }
        }
    }

    fn finish(self) -> Option<Syntax> {
        if self.tied {
            None
        } else {
            self.reading.map(|(syntax, _)| syntax)
        }
    }
}

/// A tactic whose first token names an active tactic declaration: the unique
/// highest-priority declaration that reads exactly the complete range.
pub(crate) fn tactic(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    range: Range<usize>,
) -> Option<Syntax> {
    let grammar = active()?;
    let head = token_text(tokens.get(range.start)?)?;
    let candidates = grammar.tactics.get(head.as_str())?;
    let run = Run {
        leaves,
        view,
        tokens,
    };
    if let Some(result) = generated::candidates(&run, candidates, range.start, range.end, 0) {
        let (mut items, next) = result?;
        return (next == range.end && items.len() == 1)
            .then(|| items.pop())
            .flatten();
    }
    let mut parsed = UniquePriorityParse::default();
    for &index in candidates {
        let descr = &grammar.decls[index].descr;
        if let Some((items, end)) = run.parse(descr, range.start, range.end, &Follow::End, 0)
            && end == range.end
            && let [syntax] = items.as_slice()
        {
            parsed.consider(syntax, grammar.decls[index].priority);
        }
    }
    parsed.finish()
}

/// An atom-like term notation of the active grammar at index, read up to end
/// at most. longestMatchFn first picks the longest successful reading, then
/// its highest priority, retaining tied readings as a choice.
pub(crate) fn leading_term(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    index: usize,
    end: usize,
    minimum: u32,
) -> Option<(Syntax, usize)> {
    let grammar = active()?;
    let head = token_text(tokens.get(index)?)?;
    let candidates = grammar.terms.get(head.as_str())?;
    let run = Run {
        leaves,
        view,
        tokens,
    };
    if let Some(result) = generated::candidates(&run, candidates, index, end, minimum) {
        let (mut items, next) = result?;
        return (items.len() == 1)
            .then(|| items.pop().map(|syntax| (syntax, next)))
            .flatten();
    }
    let mut parsed = Vec::new();
    let mut score = None;
    for &candidate in candidates.iter().rev() {
        let decl = &grammar.decls[candidate];
        let descr = &decl.descr;
        if matches!(descr, Descr::Node { prec, .. } if *prec < minimum) {
            continue;
        }
        let Some((items, next)) = run.parse(descr, index, end, &Follow::End, 0) else {
            continue;
        };
        let [syntax] = items.as_slice() else {
            continue;
        };
        let candidate_score = (next, decl.priority);
        match score {
            Some(best) if best > candidate_score => {}
            Some(best) if best == candidate_score => parsed.push(syntax.clone()),
            _ => {
                parsed.clear();
                parsed.push(syntax.clone());
                score = Some(candidate_score);
            }
        }
    }
    let (next, _) = score?;
    let syntax = if parsed.len() == 1 {
        parsed.pop()?
    } else {
        Syntax::node(Name::from_components(["choice"]), parsed)
    };
    Some((syntax, next))
}

/// The prefix notation of the active grammar spelled symbol: its kind and
/// the precedence its operand is read at.
pub(crate) fn prefix(symbol: &str) -> Option<(Name, u8)> {
    active()?.prefixes.get(symbol).map(|(kinds, operand, _)| {
        let kind = if kinds.len() == 1 {
            kinds[0].clone()
        } else {
            Name::from_components(["choice"])
        };
        (kind, *operand)
    })
}

/// Build every retained prefix reading around the same bounded operand.
pub(crate) fn prefix_node(symbol: &str, atom: Syntax, operand: Syntax) -> Option<Syntax> {
    let grammar = active()?;
    let (kinds, _, _) = grammar.prefixes.get(symbol)?;
    let args = vec![atom, operand];
    Some(match kinds.as_slice() {
        [kind] => Syntax::node(kind.clone(), args),
        _ => Syntax::node(
            Name::from_components(["choice"]),
            kinds
                .iter()
                .map(|kind| Syntax::node(kind.clone(), args.clone()))
                .collect(),
        ),
    })
}

/// The actual selected prefix parser's leading precedence. Its syntax kind
/// can also be built by another declaration with a different precedence.
pub(crate) fn prefix_leading_precedence(symbol: &str) -> Option<u32> {
    active()?
        .prefixes
        .get(symbol)
        .map(|(_, _, leading)| *leading)
}

/// The `attr` syntax the census declares for an attribute named `head`, under a grammar that
/// enters the imports' syntax: `Some(true)` when the file has it, `Some(false)` when an import it
/// lacks declares it (`@[simp]` in `Init.Prelude`, before `Init.Tactics`), where the pin reads the
/// attribute as `Attr.simple`; `None` when no such grammar is entered or the census declares no
/// such attribute (a builtin parser's, such as `instance`).
pub(crate) fn attribute_syntax(head: &str) -> Option<bool> {
    static HEADS: OnceLock<BTreeSet<String>> = OnceLock::new();
    let grammar = active().filter(|grammar| grammar.imports_entered)?;
    if grammar.attrs.contains_key(head) {
        return Some(true);
    }
    let attr = Name::from_components(["attr"]);
    HEADS
        .get_or_init(|| {
            extension_census()
                .decls
                .iter()
                .filter(|decl| decl.leading && decl.category.as_ref() == Some(&attr))
                .flat_map(|decl| heads(&decl.descr, 0))
                .collect()
        })
        .contains(head)
        .then_some(false)
}

/// Whether `symbol` can start a command slice. Scoped artifact command heads
/// participate before activation; only actual command parsing may decide
/// whether their parser is active at that source position.
pub(crate) fn is_partition_command_keyword(symbol: &str) -> bool {
    active().is_some_and(|grammar| {
        grammar.commands.contains_key(symbol) || grammar.partition_commands.contains(symbol)
    })
}

/// The attribute in the complete range read by the unique highest-priority active
/// attribute declaration its first token names.
pub(crate) fn attribute(
    leaves: &Leaves,
    view: &SourceView,
    tokens: &[LexedToken],
    range: Range<usize>,
) -> Option<Syntax> {
    let grammar = active()?;
    let head = token_text(tokens.get(range.start)?)?;
    let candidates = grammar.attrs.get(head.as_str())?;
    let run = Run {
        leaves,
        view,
        tokens,
    };
    if let Some(result) = generated::candidates(&run, candidates, range.start, range.end, 0) {
        let (mut items, next) = result?;
        return (next == range.end && items.len() == 1)
            .then(|| items.pop())
            .flatten();
    }
    let mut parsed = UniquePriorityParse::default();
    for &index in candidates {
        if let Some((items, end)) = run.parse(
            &grammar.decls[index].descr,
            range.start,
            range.end,
            &Follow::End,
            0,
        ) && end == range.end
            && let [syntax] = items.as_slice()
        {
            parsed.consider(syntax, grammar.decls[index].priority);
        }
    }
    parsed.finish()
}

/// Whether a term notation of the active grammar may stand as an application's argument:
/// its node is at `arg` precedence or above. `syntax "dbl " term:max : term` is at `lead`, so
/// `f dbl x` is no application at the pin.
pub(crate) fn is_argument_notation(syntax: &Syntax) -> bool {
    notation_admits(syntax, 1023)
}

/// Whether a declaration of the active grammar builds `kind`.
pub(crate) fn is_active_kind(kind: &Name) -> bool {
    active().is_some_and(|grammar| grammar.kinds.contains(kind))
}

/// Whether a term is an atom-like notation of the active grammar at `max` precedence, so its node
/// can head an application.
pub(crate) fn is_max_prec_notation(syntax: &Syntax) -> bool {
    notation_admits(syntax, MAX_PREC)
}

fn notation_admits(syntax: &Syntax, minimum: u32) -> bool {
    let Some(grammar) = active() else {
        return false;
    };
    let mut pending = vec![syntax];
    while let Some(syntax) = pending.pop() {
        let Syntax::Node { kind, args, .. } = syntax else {
            return false;
        };
        if kind == &Name::from_components(["choice"]) {
            if args.is_empty() {
                return false;
            }
            pending.extend(args);
        } else if !grammar.terms.values().flatten().any(|&index| {
            matches!(&grammar.decls[index].descr,
                Descr::Node { kind: declared, prec, .. } if declared == kind && *prec >= minimum)
        }) {
            return false;
        }
    }
    true
}

/// A choice carries the minimum leading precedence of its readings at the
/// pin. A descriptor's term operand must check every reading, too.
fn notation_below_minimum(syntax: &Syntax, minimum: u32) -> bool {
    let Some(grammar) = active() else {
        return false;
    };
    let mut pending = vec![syntax];
    while let Some(syntax) = pending.pop() {
        let Syntax::Node { kind, args, .. } = syntax else {
            continue;
        };
        if kind == &Name::from_components(["choice"]) {
            pending.extend(args);
        } else if grammar.terms.values().flatten().any(|&index| {
            matches!(&grammar.decls[index].descr,
                Descr::Node { kind: declared, prec, .. } if declared == kind && *prec < minimum)
        }) {
            return true;
        }
    }
    false
}

fn token_text(token: &LexedToken) -> Option<String> {
    match &token.kind {
        TokenKind::Symbol(symbol) => Some(symbol.clone()),
        TokenKind::Ident(name) => Some(name.to_display_string()),
        TokenKind::Literal(_) => None,
    }
}

/// What may follow the parser being run, which is how a `term` inside a description finds its
/// end: the texts that stop it at depth zero (and whether the enclosing range's end may come
/// first), the end of the enclosing range, or nothing this module can bound a term by.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Follow {
    End,
    Texts(BTreeSet<String>, bool),
    Unknown,
}

impl Follow {
    /// `self` followed by what may follow the whole sequence.
    fn then(self, outer: &Follow) -> Follow {
        match self {
            Follow::Texts(texts, false) => Follow::Texts(texts, false),
            Follow::Texts(mut texts, true) => match outer {
                Follow::End => Follow::Texts(texts, true),
                Follow::Texts(more, at_end) => {
                    texts.extend(more.iter().cloned());
                    Follow::Texts(texts, *at_end)
                }
                Follow::Unknown => Follow::Unknown,
            },
            Follow::End => outer.clone(),
            Follow::Unknown => Follow::Unknown,
        }
    }
}

const OPENERS: [&str; 7] = ["(", "[", "{", "⟨", "⦃", "#[", "%["];
const CLOSERS: [&str; 5] = [")", "]", "}", "⟩", "⦄"];

struct Run<'a> {
    leaves: &'a Leaves,
    view: &'a SourceView,
    tokens: &'a [LexedToken],
}

type Parsed = Option<(Vec<Syntax>, usize)>;

/// Aliases that read no input and always succeed: formatting hints, and the column checks
/// (`colGt`, `colGe`, `colEq`), which are not evaluated because the enclosing tactic's extent,
/// fixed by the sequence splitter from the same columns, bounds what follows them.
fn no_input(alias: &str) -> bool {
    matches!(
        alias,
        "ppSpace"
            | "ppLine"
            | "ppHardSpace"
            | "ppAllowUngrouped"
            | "ppHardLineUnlessUngrouped"
            | "colGt"
            | "colGe"
            | "colEq"
    )
}

impl Run<'_> {
    fn text(&self, at: usize) -> Option<String> {
        self.tokens.get(at).and_then(token_text)
    }

    fn atom(&self, at: usize, val: &str) -> Option<Syntax> {
        let info = self.leaves.leaf(at).ok()?.info();
        Some(Syntax::Atom {
            info,
            val: val.to_string(),
        })
    }

    /// The texts `descr` can start with, and whether it can read nothing.
    fn first(&self, descr: &Descr, depth: usize) -> Follow {
        if depth > MAX_DESCR_DEPTH {
            return Follow::Unknown;
        }
        let texts = |items: &[&str], nullable| {
            Follow::Texts(
                items.iter().map(|s| s.trim().to_string()).collect(),
                nullable,
            )
        };
        match descr {
            Descr::Symbol(text) | Descr::NonReservedSymbol(text, _) => texts(&[text], false),
            Descr::UnicodeSymbol(text, ascii, _) => texts(&[text, ascii], false),
            Descr::Const(name) => match simple(name).as_deref() {
                Some(alias)
                    if no_input(alias)
                        || matches!(alias, "noWs" | "ws" | "linebreak" | "lineEq") =>
                {
                    Follow::End
                }
                _ => Follow::Unknown,
            },
            Descr::Node { body, .. } => self.first(body, depth + 1),
            Descr::NodeWithAntiquot(_, _, body) => {
                let first = self.first(body, depth + 1);
                if !crate::quotations::inside() {
                    return first;
                }
                match first {
                    Follow::Texts(mut texts, nullable) => {
                        texts.insert("$".into());
                        Follow::Texts(texts, nullable)
                    }
                    Follow::End => texts(&["$"], true),
                    Follow::Unknown => Follow::Unknown,
                }
            }
            Descr::Unary(name, body) => match simple(name).as_deref() {
                Some("optional" | "many") => match self.first(body, depth + 1) {
                    Follow::Texts(texts, _) => Follow::Texts(texts, true),
                    Follow::End => Follow::End,
                    Follow::Unknown => Follow::Unknown,
                },
                Some("notFollowedBy") => Follow::End,
                Some("many1" | "group" | "lookahead") => self.first(body, depth + 1),
                _ if transparent(name) => self.first(body, depth + 1),
                _ => Follow::Unknown,
            },
            Descr::Binary(name, left, right) => match simple(name).as_deref() {
                Some("andthen") => self
                    .first(left, depth + 1)
                    .then(&self.first(right, depth + 1)),
                Some("orelse") => match (self.first(left, depth + 1), self.first(right, depth + 1))
                {
                    (Follow::Texts(mut a, x), Follow::Texts(b, y)) => {
                        a.extend(b);
                        Follow::Texts(a, x || y)
                    }
                    _ => Follow::Unknown,
                },
                _ => Follow::Unknown,
            },
            Descr::SepBy {
                item, at_least_one, ..
            } => match self.first(item, depth + 1) {
                Follow::Texts(texts, nullable) => Follow::Texts(texts, nullable || !at_least_one),
                other => other,
            },
            Descr::Cat(..) | Descr::Parser(_) | Descr::TrailingNode { .. } => Follow::Unknown,
        }
    }

    /// Where a term starting at `at` ends: at the first depth-zero token `follow` stops at,
    /// else at `end`; for a term at `max`/`arg` precedence, after one atom or bracket.
    fn term_end(
        &self,
        at: usize,
        end: usize,
        prec: u32,
        follow: &Follow,
        infix_follow: bool,
    ) -> Option<usize> {
        if at >= end {
            return None;
        }
        if prec >= 1023 {
            // A literal (`21`, `"s"`) is one argument.
            let Some(opener) = self.text(at) else {
                return Some(at + 1);
            };
            // Inside a quotation an antiquotation (`$x`, `$x:k`, `$(e)`) is one argument.
            if opener == "$"
                && let Ok(Some((_, next))) = crate::quotations::antiquotation(
                    self.leaves,
                    self.view,
                    self.tokens,
                    at,
                    end,
                    crate::quotations::Position::Term,
                )
            {
                return Some(next);
            }
            if !OPENERS.contains(&opener.as_str()) && !crate::quotations::opens(&opener) {
                return Some(at + 1);
            }
            let mut depth = 0usize;
            for index in at..end {
                let text = self.text(index).unwrap_or_default();
                if OPENERS.contains(&text.as_str()) || crate::quotations::opens(&text) {
                    depth += 1;
                } else if CLOSERS.contains(&text.as_str()) {
                    depth -= 1;
                    if depth == 0 {
                        return Some(index + 1);
                    }
                }
            }
            return None;
        }
        let stops = match follow {
            Follow::End => None,
            Follow::Texts(texts, _) => Some(texts),
            Follow::Unknown => return None,
        };
        let mut depth = 0usize;
        for index in at..end {
            let text = self.text(index).unwrap_or_default();
            if depth == 0 && index > at && stops.is_some_and(|stops| stops.contains(&text)) {
                // An infix spelling after a bounded term is not necessarily a
                // delimiter. Let the Pratt parser decide whether this minimum
                // or an open prefix body consumes it before the next descriptor.
                let pratt_operand = infix_follow
                    && crate::bounded_infix(
                        Some(&self.tokens[index].kind),
                        DefinitionGrammar::Scalar,
                    )
                    .is_some();
                if !pratt_operand {
                    return Some(index);
                }
            }
            if OPENERS.contains(&text.as_str()) || crate::quotations::opens(&text) {
                depth += 1;
            } else if CLOSERS.contains(&text.as_str()) {
                if depth == 0 {
                    return Some(index);
                }
                depth -= 1;
            }
        }
        Some(end)
    }

    fn parse(&self, descr: &Descr, at: usize, end: usize, follow: &Follow, depth: usize) -> Parsed {
        if depth > MAX_DESCR_DEPTH {
            categories::stop();
            return None;
        }
        if !categories::tick() {
            return None;
        }
        if generated::needs(descr) {
            return generated::description(self, descr, at, end);
        }
        match descr {
            Descr::Node { kind, body, .. } => {
                let (items, next) = self.parse(body, at, end, follow, depth + 1)?;
                Some((vec![Syntax::node(kind.clone(), items)], next))
            }
            Descr::NodeWithAntiquot(label, kind, body) => {
                // Parser.Extension.descrToParser sets `anonymous := true`.
                // Basic.withAntiquot prefers the whole-node capture on a tie,
                // but keeps a longer concrete body (e.g. `$id := $value`). A
                // failed capture is atomic and retries that body, which may
                // own a different annotation such as `$n:num`.
                let capture = crate::quotations::antiquotation(
                    self.leaves,
                    self.view,
                    self.tokens,
                    at,
                    end,
                    crate::quotations::Position::Node {
                        label: label.clone(),
                        kind: kind.clone(),
                    },
                )
                .ok()
                .flatten();
                let parsed = self.parse(body, at, end, follow, depth + 1);
                match (capture, parsed) {
                    (Some((capture, next)), Some((_, consumed))) if next >= consumed => {
                        Some((vec![capture], next))
                    }
                    (Some((capture, next)), None) => Some((vec![capture], next)),
                    (_, Some((items, next))) => {
                        Some((vec![Syntax::node(kind.clone(), items)], next))
                    }
                    (None, None) => None,
                }
            }
            Descr::Symbol(text) => {
                let text = text.trim();
                if at >= end
                    || !matches!(&self.tokens[at].kind, TokenKind::Symbol(symbol) if symbol == text)
                {
                    return None;
                }
                Some((vec![self.atom(at, text)?], at + 1))
            }
            Descr::NonReservedSymbol(text, _) => {
                let text = text.trim();
                if at >= end {
                    return None;
                }
                // nonReservedSymbol compares an identifier's raw spelling,
                // not its decoded Name: `«head»` must not match `head`.
                let matches = match &self.tokens[at].kind {
                    TokenKind::Symbol(symbol) => symbol == text,
                    TokenKind::Ident(_) => {
                        self.view.normalized().span_str(self.tokens[at].extent)? == text
                    }
                    _ => false,
                };
                if !matches {
                    return None;
                }
                Some((vec![self.atom(at, text)?], at + 1))
            }
            Descr::UnicodeSymbol(text, ascii, _) => {
                if at >= end || !matches!(&self.tokens[at].kind, TokenKind::Symbol(_)) {
                    return None;
                }
                let found = self.text(at)?;
                if found != text.trim() && found != ascii.trim() {
                    return None;
                }
                Some((vec![self.atom(at, &found)?], at + 1))
            }
            Descr::Const(name) => self.alias(name, at, end, follow),
            Descr::Unary(name, body) => self.unary(name, body, at, end, follow, depth),
            Descr::Binary(name, left, right) => match simple(name).as_deref() {
                Some("andthen") => {
                    let inner = self.first(right, depth + 1).then(follow);
                    let (mut items, middle) = self.parse(left, at, end, &inner, depth + 1)?;
                    let (more, next) = self.parse(right, middle, end, follow, depth + 1)?;
                    items.extend(more);
                    Some((items, next))
                }
                Some("orelse") => self
                    .parse(left, at, end, follow, depth + 1)
                    .or_else(|| self.parse(right, at, end, follow, depth + 1)),
                _ => None,
            },
            Descr::SepBy {
                item,
                separator,
                parser,
                trailing,
                at_least_one,
            } => {
                let item_follow = self.first(parser, depth + 1).then(follow);
                let suffix = format!("{}*", separator.trim());
                let mut items = Vec::new();
                let mut next = at;
                loop {
                    let Some((parsed, after)) = self.repeated_item(
                        item,
                        next,
                        end,
                        &item_follow,
                        depth + 1,
                        ("sepBy", &suffix),
                    ) else {
                        if items.is_empty() || *trailing {
                            break;
                        }
                        return None;
                    };
                    items.extend(parsed);
                    next = after;
                    match self.parse(parser, next, end, follow, depth + 1) {
                        Some((separator, after)) if after > next => {
                            items.extend(separator);
                            next = after;
                        }
                        _ => break,
                    }
                }
                if items.is_empty() && *at_least_one {
                    return None;
                }
                Some((vec![null_node(items)], next))
            }
            Descr::Cat(category, prec) => {
                if active().is_some_and(|g| g.source_categories.contains(category)) {
                    return self.category(category, *prec, at, end, follow, depth + 1);
                }
                let category_name = simple(category);
                let infix_follow =
                    category_name.as_deref() == Some("term") && (1..1023).contains(prec);
                let stop = self.term_end(at, end, *prec, follow, infix_follow)?;
                let syntax = match category_name.as_deref() {
                    Some("term") if (1..1023).contains(prec) => {
                        let (syntax, next) = crate::bounded_term_at_precedence(
                            self.leaves,
                            self.view,
                            self.tokens,
                            at..stop,
                            *prec,
                        )
                        .ok()?;
                        return Some((vec![syntax], next));
                    }
                    Some("term") => {
                        let syntax =
                            crate::nested_term(self.leaves, self.view, self.tokens, at..stop)
                                .ok()?;
                        // `leadingNode` checks the category's requested minimum precedence.
                        // A one-token extension can fit `term_end` without meeting it; a
                        // parenthesized extension instead has the builtin parenthesis root.
                        if notation_below_minimum(&syntax, *prec) {
                            return None;
                        }
                        syntax
                    }
                    Some("tactic") => {
                        crate::proofs::tactic_operand(self.leaves, self.view, self.tokens, at..stop)
                            .ok()?
                    }
                    Some("command") if *prec == 0 => self.command_operand(at, stop)?,
                    _ => return None,
                };
                Some((vec![syntax], stop))
            }
            Descr::Parser(_) | Descr::TrailingNode { .. } => None,
        }
    }

    fn unary(
        &self,
        name: &Name,
        body: &Descr,
        at: usize,
        end: usize,
        follow: &Follow,
        depth: usize,
    ) -> Parsed {
        match simple(name).as_deref() {
            Some("withPosition" | "withoutPosition") => {
                let position = (simple(name).as_deref() == Some("withPosition"))
                    .then(|| self.tokens.get(at).map(|token| token.extent.start().0))
                    .flatten();
                generated::with_position(position, || self.parse(body, at, end, follow, depth + 1))
            }
            Some("optional") => Some(
                match self.repeated_item(body, at, end, follow, depth + 1, ("optional", "?")) {
                    Some((items, next)) => (vec![null_node(items)], next),
                    None => (vec![null_node(Vec::new())], at),
                },
            ),
            Some(alias @ ("many" | "many1")) => {
                let repeat = self.first(body, depth + 1).then(follow);
                let mut items = Vec::new();
                let mut next = at;
                let mut count = 0;
                while let Some((parsed, after)) =
                    self.repeated_item(body, next, end, &repeat, depth + 1, ("many", "*"))
                {
                    if after == next {
                        break;
                    }
                    items.extend(parsed);
                    next = after;
                    count += 1;
                }
                if alias == "many1" && count == 0 {
                    return None;
                }
                Some((vec![null_node(items)], next))
            }
            // `group(p) := node groupKind p`: a `group` node, not a null one.
            Some("group") => {
                let (items, next) = self.parse(body, at, end, follow, depth + 1)?;
                Some((
                    vec![Syntax::node(Name::from_components(["group"]), items)],
                    next,
                ))
            }
            Some("notFollowedBy") => match self.parse(body, at, end, &Follow::Unknown, depth + 1) {
                Some(_) => None,
                None => Some((Vec::new(), at)),
            },
            Some("interpolatedStr") => self.interpolated(body, at, end, depth),
            _ if transparent(name) => self.parse(body, at, end, follow, depth + 1),
            _ => None,
        }
    }

    /// Read the exact antiquotation the operand parser owns before wrapping a
    /// repetition suffix. Bounding the operand before that suffix prevents a
    /// scalar term parser from mistaking `*` for multiplication.
    fn repeated_item(
        &self,
        body: &Descr,
        at: usize,
        end: usize,
        follow: &Follow,
        depth: usize,
        splice: (&str, &str),
    ) -> Parsed {
        let (kind, suffix) = splice;
        if let Some((contents, _suffix_at, next)) =
            crate::quotations::repetition_iteration(self.tokens, at, end, suffix)
        {
            let (items, consumed) =
                self.parse(body, contents.start, contents.end, &Follow::End, depth)?;
            if consumed != contents.end || items.is_empty() {
                return None;
            }
            let body = null_node(items);
            let splice = crate::quotations::wrap_repetition_iteration(
                self.leaves,
                body,
                kind,
                suffix,
                at,
                next,
            )
            .ok()?;
            return Some((vec![splice], next));
        }
        if let Some((suffix_at, next)) =
            crate::quotations::repetition_suffix(self.tokens, at, end, suffix)
        {
            let (items, consumed) = self.parse(body, at, suffix_at, &Follow::End, depth)?;
            let [capture] = items.as_slice() else {
                return None;
            };
            if consumed != suffix_at
                || !capture
                    .kind()
                    .is_some_and(|kind| kind.leaf_view() == LeafView::Str("antiquot"))
            {
                return None;
            }
            let splice = crate::quotations::wrap_repetition_splice(
                self.leaves,
                capture.clone(),
                kind,
                suffix,
                suffix_at,
                next,
            )
            .ok()?;
            return Some((vec![splice], next));
        }
        self.parse(body, at, end, follow, depth)
    }

    /// `interpolatedStr(p)` over the chunks [`interpolate`] made: `interpolatedStrKind` holding
    /// each chunk as an `interpolatedStrLitKind` and each hole as `p`.
    fn interpolated(&self, body: &Descr, at: usize, end: usize, depth: usize) -> Parsed {
        let chunk = |index: usize| {
            matches!(
                self.tokens.get(index).map(|token| &token.kind),
                Some(TokenKind::Literal(LiteralKind::Str))
            ) && index < end
        };
        let source = self.view.normalized().as_str();
        let spelling = |index: usize| {
            let extent = self.tokens[index].extent;
            &source[extent.start().0..extent.end().0]
        };
        if !chunk(at) || !spelling(at).starts_with('"') {
            return None;
        }
        let literal = |index: usize| -> Option<Syntax> {
            let literal = Syntax::node(
                Name::from_components(["interpolatedStrLitKind"]),
                vec![self.leaves.leaf(index).ok()?],
            );
            // If interpolation lexing failed, the original lexer can have left one ordinary
            // string containing an unclosed hole. It is not a valid interpolation chunk.
            interpolation_literal(&literal).ok()?;
            Some(literal)
        };
        let mut items = vec![literal(at)?];
        let mut next = at;
        // A chunk ends at an unescaped `{` (a hole follows) or at the closing quote.
        while spelling(next).ends_with('{') {
            // The hole ends at the first chunk that continues this string, past any interpolated
            // string nested in the hole (its own chunks open with `"…{` and close with `}…"`).
            let mut nested = 0usize;
            let close = (next + 1..end).find(|&index| {
                if !chunk(index) {
                    return false;
                }
                let text = spelling(index);
                if text.starts_with('"') {
                    // A chunk ends only at an unescaped `{`.
                    nested += usize::from(text.ends_with('{'));
                    return false;
                }
                if !text.starts_with('}') {
                    return false;
                }
                if nested == 0 {
                    return true;
                }
                if text.ends_with('"') {
                    nested -= 1;
                }
                false
            })?;
            let (hole, after) = self.parse(body, next + 1, close, &Follow::End, depth + 1)?;
            if after != close {
                return None;
            }
            items.extend(hole);
            items.push(literal(close)?);
            next = close;
        }
        Some((
            vec![Syntax::node(
                Name::from_components(["interpolatedStrKind"]),
                items,
            )],
            next + 1,
        ))
    }

    fn alias(&self, name: &Name, at: usize, end: usize, follow: &Follow) -> Parsed {
        let alias = simple(name)?;
        if no_input(&alias) {
            return Some((Vec::new(), at));
        }
        if alias == "noWs" {
            // `checkNoWsBefore`: the previous token ends where this one starts.
            let joined = at > 0
                && at < self.tokens.len()
                && self.tokens[at - 1].extent.end() == self.tokens[at].extent.start();
            return joined.then(|| (Vec::new(), at));
        }
        if at >= end {
            return None;
        }
        let token = &self.tokens[at];
        match (alias.as_str(), &token.kind) {
            (alias @ ("ident" | "num" | "str" | "char" | "scientific" | "name"), _) => {
                let (syntax, next) = crate::quotations::primitive(
                    self.leaves,
                    self.view,
                    self.tokens,
                    at,
                    end,
                    alias,
                )
                .ok()??;
                Some((vec![syntax], next))
            }
            ("hole", TokenKind::Symbol(symbol)) if symbol == "_" => Some((
                vec![Syntax::node(
                    Name::from_components(["Lean", "Parser", "Term", "hole"]),
                    vec![self.atom(at, "_")?],
                )],
                at + 1,
            )),
            ("tacticSeq", _) => {
                let stop = self.term_end(at, end, 0, follow, false)?;
                let sequence =
                    crate::proofs::tactic_seq(self.leaves, self.view, self.tokens, at..stop)
                        .ok()?;
                Some((vec![sequence], stop))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod census_grammar_tests {
    use super::*;
    use crate::command_scope::partition;

    #[test]
    fn own_syntax_warmup_joins_on_partition_error_without_installing_a_file_parser() {
        crate::builtin_interpreter::reference_builtin_interpreter();
        let restricted = FileGrammar::new(true, &[], None).unwrap().own_syntax_only();
        assert!(!restricted.grammar().matches_init_prefix());
        let mut file = FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only();
        let grammar = file.grammar();
        assert!(grammar.matches_init_prefix());
        // Same declarations, wrong order. A length or set check would admit it.
        file.imported.reverse();
        file.cache.borrow_mut().clear();
        assert!(!file.grammar().matches_init_prefix());

        let error = with_grammar(&grammar, || {
            with_own_syntax_warmup(|| partition(b"def x := 1\r\n\xff"))
        })
        .unwrap_err();
        assert_eq!(error.primary_offset(), Some(BytePos(12)));
        assert!(grammar.generated.get().is_none());
        let (ptrs, _) = OWN_SYNTAX_BASE.get().and_then(Option::as_ref).unwrap();
        assert_eq!(ptrs, default_own_syntax_init_ptrs());
    }

    #[test]
    fn command_replay_tracks_renames_and_rechecks_limits_against_a_fresh_vm() {
        use crate::builtin_interpreter::{DEFAULT_STEP_BUDGET, reference_builtin_interpreter};
        let file = FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only();
        let grammar = file.grammar();
        let interp = grammar
            .generated_interpreter(reference_builtin_interpreter())
            .unwrap();
        let view = |bytes: &[u8]| SourceView::of(&SourceText::from_utf8(bytes).unwrap());
        let compare = |input: &SourceView, cap, file| {
            let fresh = interp
                .parse_single_command_in(input, grammar.docs, cap, file)
                .map(|c| c.materialize());
            let cached = grammar
                .parse_command(input, cap, file)
                .map(|c| c.materialize());
            assert_eq!(
                cached,
                fresh,
                "{:?}, cap {cap}",
                input.normalized().as_str()
            );
            cached
        };
        with_command_history(|| {
            let a = view(b"def left (x : Nat) := x");
            let b = view(b"def same (x : Nat) := x");
            let c = view(b"def same (y : Nat) := x");
            let (_, _, steps) = compare(&a, DEFAULT_STEP_BUDGET, None).unwrap();
            compare(&b, DEFAULT_STEP_BUDGET, None).unwrap();
            compare(&c, DEFAULT_STEP_BUDGET, None).unwrap();
            compare(&b, DEFAULT_STEP_BUDGET, None).unwrap();
            compare(&b, DEFAULT_STEP_BUDGET, Some(&file)).unwrap();
            for cap in [0, steps - 1, steps, DEFAULT_STEP_BUDGET] {
                let result = compare(&a, cap, None);
                assert_eq!(result.is_ok(), cap >= steps);
            }
            for source in [
                "def name (x : Nat) := x",
                "theorem demo (h : True) : True := h",
                "@[inline] def name := 1 -- note",
                "def name := \"text\"",
                "def name := by\n  exact foo",
                "def name := /- comment -/ foo",
            ] {
                let original = view(source.as_bytes());
                for at in 0..source.len() {
                    for byte in b"a4_ )" {
                        let mut changed = source.as_bytes().to_vec();
                        changed[at] = *byte;
                        let _ = compare(&original, DEFAULT_STEP_BUDGET, None);
                        let _ = compare(&view(&changed), DEFAULT_STEP_BUDGET, None);
                    }
                }
            }
        });
    }

    #[test]
    fn interleaved_commands_replay_only_within_the_local_window() {
        use crate::builtin_interpreter::{DEFAULT_STEP_BUDGET, reference_builtin_interpreter};
        let file = FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only();
        let grammar = file.grammar();
        let interp = grammar
            .generated_interpreter(reference_builtin_interpreter())
            .unwrap();
        let view = |s: &str| SourceView::of(&SourceText::from_utf8(s.as_bytes()).unwrap());
        let cap = DEFAULT_STEP_BUDGET;
        let parse = |v: &SourceView, context| {
            let actual = grammar
                .parse_command(v, cap, context)
                .map(|c| c.materialize());
            let fresh = interp
                .parse_single_command_in(v, grammar.docs, cap, context)
                .map(|c| c.materialize());
            assert_eq!(actual, fresh);
            actual
        };
        let next = view("def next (x : Nat) := x");
        parse(&view("def prev (x : Nat) := x"), None).unwrap();
        parse(&view("theorem proofA (h : True) : True := h"), None).unwrap();
        assert!(parse(&view("def bad :="), None).is_err());
        parse(&next, Some(&file)).unwrap();
        assert_eq!(grammar.recent_commands.list().len(), 2);
        assert!(grammar.replay_command(&interp, &next, cap - 1).is_none());
        let replay = grammar.replay_command(&interp, &next, cap).unwrap();
        assert_eq!(replay.materialize(), parse(&next, None).unwrap());
        for i in 0..8 {
            parse(&view(&format!("def other{i} := 0")), None).unwrap();
        }
        assert_eq!(grammar.recent_commands.list().len(), 8);
        assert!(grammar.replay_command(&interp, &next, cap).is_none());
        let large = view(&format!("def large := 1 -- {}", "x".repeat(128)));
        parse(&large, None).unwrap();
        assert_eq!(grammar.recent_commands.list().len(), 1);
        parse(&next, None).unwrap();
        assert_eq!(grammar.recent_commands.list().len(), 1);
    }

    #[test]
    fn partition_history_preserves_original_ranges_and_rechecks_changed_bytes() {
        let source = format!(
            "-- {}\r\nsyntax \"forward \" command : command\r\nforward def δ := 1\r\n#exit\r\n#check δ",
            "α".repeat(2048)
        );
        let expected = partition(source.as_bytes()).unwrap();
        assert_eq!(expected.len(), 3);
        assert_eq!(expected[1].1, "forward def δ := 1\r\n".as_bytes());
        // The splitter maps the token end with SourceView::to_original,
        // so the original CR before the normalized LF belongs to this slice.
        assert_eq!(expected[2].1, b"#exit\r");
        let mut grammar = FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only();
        grammar.retain_imported_expansions(|_| false);
        let retained =
            || COMMAND_HISTORY.with_borrow(|slot| slot.as_ref().unwrap().partitions.len());
        with_command_history(|| {
            let first = with_grammar(&grammar.grammar(), || partition(source.as_bytes())).unwrap();
            assert_eq!(first, expected);
            assert_eq!(retained(), 1);
            with_command_history(|| assert_eq!(retained(), 0));
            let mut copy = source.as_bytes().to_vec();
            let replay = partition_with_history(&copy, || unreachable!("expected a hit")).unwrap();
            assert_eq!(replay, expected);
            for (start, bytes) in replay {
                assert!(std::ptr::eq(bytes, &copy[start.0..start.0 + bytes.len()]));
            }
            // Even bytes after #exit participate in UTF-8 validation.
            *copy.last_mut().unwrap() = 0xff;
            assert!(matches!(
                partition(&copy),
                Err(crate::DefinitionParseError::Source(_))
            ));
            assert_eq!(retained(), 1);
        });
        assert!(COMMAND_HISTORY.with_borrow(Option::is_none));
    }

    #[test]
    fn partition_history_distinguishes_interpolation_and_scoped_command_heads() {
        const COMMAND_HEAD: &str = "scopedDeclare!";
        let mut file = FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only();
        let check = |body: &str, grammar: Arc<ActiveGrammar>| {
            let source = format!("-- {}\n{body}", "x".repeat(4096));
            let source = source.as_bytes();
            let plain = partition(source).unwrap();
            let active = with_grammar(&grammar, || partition(source)).unwrap();
            assert_ne!(plain, active);
            with_command_history(|| {
                assert_eq!(partition(source).unwrap(), plain);
                assert_eq!(
                    with_grammar(&grammar, || partition(source)).unwrap(),
                    active
                );
                assert_eq!(partition(source).unwrap(), plain);
            });
        };
        check("def text := s!\"{def}\"\ndef next := 1", file.grammar());
        let scope = Name::from_components(["Commands"]);
        let kind = Name::from_components(["Library", "scopedCommand"]);
        file.import_artifact(&ImportedSyntaxModule {
            entries: vec![
                ImportedSyntaxEntry::Token {
                    scope: Some(scope.clone()),
                    token: COMMAND_HEAD.to_owned(),
                },
                ImportedSyntaxEntry::Parser(Arc::new(SyntaxDecl {
                    module: Name::from_components(["Library"]),
                    decl: kind.clone(),
                    category: Some(Name::from_components(["command"])),
                    leading: true,
                    priority: DEFAULT_PRIORITY,
                    scope: Some(scope.clone()),
                    descr: Descr::Node {
                        kind,
                        prec: LEAD_PREC,
                        body: Box::new(Descr::Symbol(COMMAND_HEAD.to_owned())),
                    },
                })),
            ],
        })
        .unwrap();
        let body = format!("open scoped Commands\n{COMMAND_HEAD}\ndef after := 1");
        check(&body, file.grammar());
        file.apply(&ScopeCommand::OpenScoped(vec![scope]));
        check(&body, file.grammar());
    }

    #[test]
    fn scopes_followed_in_advance_have_the_grammar_that_the_file_has_there() {
        let mut file = FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only();
        let name = |parts: &[&str]| Name::from_components(parts.iter().copied());
        let commands = name(&["A", "Commands"]);
        file.import_artifact(&ImportedSyntaxModule {
            entries: vec![ImportedSyntaxEntry::Token {
                scope: Some(commands.clone()),
                token: "onlyThere!".to_owned(),
            }],
        })
        .unwrap();
        let has_token = |grammar: &ActiveGrammar| grammar.table().contains("onlyThere!");
        let verso = ScopeCommand::SetOption {
            name: name(&["doc", "verso"]),
            value: DataValue::OfBool(true),
        };
        let steps = [
            (ScopeCommand::Section(None), false),
            (ScopeCommand::Namespace(name(&["A", "Commands"])), true),
            (ScopeCommand::End(Some(commands.clone())), false),
            (ScopeCommand::Namespace(name(&["A"])), false),
            (ScopeCommand::Section(Some(name(&["B", "C"]))), false),
            (ScopeCommand::Open(vec![name(&["Commands"])]), true),
            (verso, true),
            (ScopeCommand::End(Some(name(&["C"]))), false),
            (ScopeCommand::OpenScoped(vec![commands]), true),
            (ScopeCommand::End(Some(name(&["B"]))), false),
        ];
        // From where the file is at first, one after the other, and all of them at once.
        let mut scopes = file.scopes_after(None, &[]);
        let mut foreseen = Vec::new();
        for (index, (command, is_there)) in steps.iter().enumerate() {
            scopes = file.scopes_after(Some(&scopes), std::slice::from_ref(command));
            let grammar = file.grammar_in(&scopes);
            assert_eq!(has_token(&grammar), *is_there, "{command:?}");
            let so_far: Vec<_> = steps[..=index].iter().map(|step| step.0.clone()).collect();
            let at_once = file.grammar_in(&file.scopes_after(None, &so_far));
            assert!(Arc::ptr_eq(&at_once, &grammar), "{command:?}");
            foreseen.push(grammar);
        }
        assert!(!has_token(&file.grammar()), "the file has not moved");
        for ((command, _), foreseen) in steps.iter().zip(&foreseen) {
            file.apply(command);
            assert!(Arc::ptr_eq(&file.grammar(), foreseen), "{command:?}");
        }
    }

    #[test]
    fn expansion_dispatch_respects_grammar_snapshots_and_quotation_depth() {
        let mut file = FileGrammar::new(false, &[], None)
            .unwrap()
            .own_syntax_only();
        let before = file.expander();
        let (rule, query) = with_grammar(&file.grammar(), || {
            (
                crate::parse_source_command(b"macro_rules | `(magic) => `(7)").unwrap(),
                crate::parse_source_command(b"#check magic").unwrap(),
            )
        });
        file.declare(rule.syntax()).unwrap();
        let after = file.expander();
        let ident = query.query_term_syntax().unwrap();
        let malformed = Syntax::node(crate::parser_kind(&["Term", "dbgTrace"]), Vec::new());
        let quoted = Syntax::node(
            crate::parser_kind(&["Term", "quot"]),
            vec![ident.clone(), malformed.clone()],
        );
        let input = null_node(vec![ident.clone(), quoted.clone(), ident.clone()]);
        let expanded = after.expand(&input).unwrap();
        let args = null_args(&expanded).unwrap();
        assert_eq!(args[0].kind(), Some(&Name::from_components(["num"])));
        assert_eq!(args[1], quoted);
        assert_eq!(args[2], args[0]);
        assert_eq!(file.expansions.get(), 2);
        assert_eq!(before.expand(&input).unwrap(), input);
        assert_eq!(after.expand(&malformed), Err("a dbg_trace syntax shape"));
    }

    #[test]
    fn implicit_init_reuses_the_census_but_isolates_file_syntax() {
        let provider = Name::from_components(["Provider"]);
        let consumer = Name::from_components(["Consumer"]);
        let mut first = FileGrammar::new(false, &[], Some(provider.clone()))
            .unwrap()
            .own_syntax_only();
        let command = with_grammar(&first.grammar(), || {
            crate::parse_source_command(b"syntax (name := onlyHere) \"onlyHere!\" : term")
        })
        .unwrap();
        let decl = first.declare(command.syntax()).unwrap().unwrap();
        assert_eq!(decl.module, provider);
        assert!(first.grammar().table().contains("onlyHere!"));
        first.apply(&ScopeCommand::Namespace(Name::from_components(["Inner"])));
        first.expansions.set(1);
        first.retain_imported_expansions(|_| false);

        let second =
            FileGrammar::new_with_census_imports(false, &[provider], Some(consumer.clone()));
        assert!(Arc::ptr_eq(&first.closure_kinds, &second.closure_kinds));
        assert_eq!(second.module, Some(consumer));
        assert!(second.top().namespace.is_anonymous());
        assert_eq!(second.expansions.get(), 0);
        assert!(second.cache.borrow().is_empty());
        assert!(second.declared().is_empty());
        assert!(!second.constants.contains(&decl.decl));
        assert!(!second.grammar().table().contains("onlyHere!"));
        assert!(!second.interpolation_kinds.is_empty());

        let explicit = FileGrammar::new(true, &[Name::from_components(["Init"])], None).unwrap();
        assert_eq!(second.imported, explicit.imported);
        assert_eq!(second.scoped, explicit.scoped);
        assert_eq!(second.base_tokens, explicit.base_tokens);
        assert_eq!(second.abbreviations, explicit.abbreviations);
    }

    #[test]
    fn imports_that_init_already_has_share_its_grammar() {
        let init = Name::from_components(["Init"]);
        let part = Name::from_components(["Init", "Data", "ToString", "Macro"]);
        let kept = CensusGrammar::for_header(false, &[]).unwrap();
        for imports in [vec![init.clone()], vec![part.clone(), init]] {
            let shared = CensusGrammar::for_header(false, &imports).unwrap();
            assert!(Arc::ptr_eq(&shared.closure_kinds, &kept.closure_kinds));
            let built = CensusGrammar::build(false, &imports).unwrap();
            assert_eq!(shared.base_tokens, built.base_tokens);
            assert_eq!(shared.imported, built.imported);
            assert_eq!(shared.scoped, built.scoped);
            assert_eq!(shared.scoped_tokens, built.scoped_tokens);
            assert_eq!(shared.categories, built.categories);
            assert_eq!(shared.abbreviations, built.abbreviations);
            assert_eq!(shared.constants, built.constants);
            assert_eq!(shared.interpolation_kinds, built.interpolation_kinds);
            assert_eq!(shared.scoped_expansion_kinds, built.scoped_expansion_kinds);
            assert_eq!(shared.closure_kinds, built.closure_kinds);
        }
        // `prelude` drops the implicit import, so the same list means another closure.
        let alone = CensusGrammar::for_header(true, &[part]).unwrap();
        assert!(!Arc::ptr_eq(&alone.closure_kinds, &kept.closure_kinds));
        assert!(alone.constants.len() < kept.constants.len());
    }

    #[test]
    fn explicit_headers_preserve_unknown_order_and_empty_prelude() {
        let left = Name::from_components(["MissingLeft"]);
        let right = Name::from_components(["MissingRight"]);
        for prelude in [false, true] {
            let imports = [left.clone(), right.clone()];
            assert_eq!(
                FileGrammar::new(prelude, &imports, None).err(),
                Some(UnknownModule(right.clone()))
            );
        }
        let empty = FileGrammar::new_with_census_imports(true, &[left], None);
        assert!(empty.imported.is_empty());
        let builtins: BTreeSet<_> = reference_census()
            .builtin_tokens()
            .map(str::to_owned)
            .collect();
        assert_eq!(empty.base_tokens, builtins);
        // Init.Data.ToString.Macro contributes the string interpolation opener.
        assert!(!empty.base_tokens.contains("s!"));
        let ordinary = FileGrammar::new(false, &[], None).unwrap();
        assert!(ordinary.base_tokens.contains("s!"));
        assert!(ordinary.module.is_none());
    }
}
