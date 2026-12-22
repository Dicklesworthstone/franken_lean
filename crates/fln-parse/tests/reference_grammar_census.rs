//! The grammar census and the lexer table derived from it (beads `fln-vokf`,
//! `fln-notation-from-imports-0edr`; Rule D5).
//!
//! Pin-free: both census files are read as checked in. Drift against the pin is
//! `scripts/extract/gen_grammar_census.sh --check`, which regenerates them from the pinned
//! Reference and compares bytes; these tests hold what the files must satisfy and what the
//! production lexer must do with them.
//!
//! * **Derivation.** The production table holds exactly the census's tokens for an ordinary
//!   file — nothing added by hand — and the closure rule reproduces the table sizes the oracle
//!   itself measured (`closure-check` rows).
//! * **The planted check.** Removing one census row removes exactly that token: `⟨` stops
//!   lexing. A row removed without its `count` is refused, never a smaller table.
//! * **Totality of the kind-use census.** Every Init/Std file was replayed with zero errors, the
//!   file set is the module set, and every syntax kind those files use is a kind the grammar
//!   census registers.

#![forbid(unsafe_code)]

use fln_core::name::Name;
use fln_parse::reference_tokens::{
    CensusError, GRAMMAR_CENSUS, TokenCensus, UnknownModule, header_table, implicit_init_table,
    production_table, reference_census,
};
use fln_parse::{NatDefinitionParseError, parse_definition, parse_source_command};
use fln_syntax::source::{BytePos, SourceText};
use fln_syntax::token::{TokenError, TokenKind, TokenTable, lex_token};
use std::collections::{BTreeMap, BTreeSet};

const KIND_USE: &str = include_str!("../../../contracts/REFERENCE_SYNTAX_KIND_USE.txt");

fn rows<'a>(text: &'a str, tag: &'a str) -> impl Iterator<Item = Vec<&'a str>> + 'a {
    text.lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| line.split('\t').collect::<Vec<_>>())
        .filter(move |fields| fields[0] == tag)
}

fn count(text: &str, what: &str) -> usize {
    let found: Vec<usize> = rows(text, "count")
        .filter(|fields| fields[1] == what)
        .map(|fields| fields[2].parse().expect("a count is a numeral"))
        .collect();
    assert_eq!(found.len(), 1, "exactly one count row for {what}");
    found[0]
}

fn lex_one(table: &TokenTable, raw: &str) -> Result<TokenKind, TokenError> {
    let text = SourceText::from_utf8(raw.as_bytes()).expect("valid UTF-8");
    lex_token(&text, table, BytePos(0)).map(|lexed| lexed.kind)
}

fn module(name: &str) -> Name {
    Name::from_components(name.split('.'))
}

#[test]
fn the_production_table_is_exactly_the_census_table_for_an_ordinary_file() {
    let census = reference_census();
    let derived = census
        .tokens_for(false, &[])
        .expect("Init is in the census");
    let scope: BTreeSet<String> = implicit_init_table()
        .tokens()
        .into_iter()
        .map(str::to_string)
        .collect();
    assert_eq!(
        scope, derived,
        "the scope table must be the census table, with nothing added by hand"
    );
    // Declaration bodies: exactly the same table. No keyword is lexed as a name; a word taken
    // out of the table (the retired seed allowance did that for twelve) fails here.
    let production: BTreeSet<String> = production_table()
        .tokens()
        .into_iter()
        .map(str::to_string)
        .collect();
    assert_eq!(
        production, derived,
        "production lexes against the census table"
    );
    for token in census.builtin_tokens() {
        assert!(production.contains(token), "builtin token {token} missing");
    }
    // The measured symptoms (2026-10-04): builtin and Init tokens the hand table refused.
    for token in [
        "⟨", "⟩", "$", "▸", "⋯", "≤", "≥", ">", "≠", "×", "∃", "<|", "|>", "∘", "&&", "||", "sorry",
    ] {
        assert!(production.contains(token), "{token} is a token at the pin");
    }
    // The hand table carried a token the pin does not have.
    assert!(!production.contains("|-"), "`|-` is not a token at v4.32.0");
    // Header-only tokens are not body tokens.
    for token in census.header_only_tokens() {
        assert!(!production.contains(token), "{token} is header-only");
    }
}

#[test]
fn the_closure_rule_reproduces_every_table_the_oracle_measured() {
    let census = reference_census();
    let checks: Vec<(String, usize)> = rows(GRAMMAR_CENSUS, "closure-check")
        .map(|fields| {
            assert_eq!(
                fields[3], "agrees",
                "the extractor only publishes agreeing closures"
            );
            let size = fields[2]
                .strip_prefix("tokens=")
                .expect("tokens=")
                .parse()
                .expect("numeral");
            (fields[1].to_string(), size)
        })
        .collect();
    assert!(
        checks.len() >= 6,
        "the oracle measured at least six closures: {checks:?}"
    );
    for (root, size) in &checks {
        // `importModules #[root]` has no implicit Init, so it is the `prelude` closure.
        let tokens = census
            .tokens_for(true, &[module(root)])
            .expect("every sampled root is a census module");
        assert_eq!(tokens.len(), *size, "closure of {root}");
    }
    // `prelude import Init.Prelude` sees only the builtin table: `+` comes from the syntax DSL,
    // `=` and `at` from Init notation it does not import.
    let prelude = census
        .tokens_for(true, &[module("Init.Prelude")])
        .expect("Init.Prelude");
    assert_eq!(prelude.len(), census.builtin_tokens().count());
    assert!(prelude.contains("⟨") && prelude.contains("+"));
    assert!(!prelude.contains("=") && !prelude.contains("at") && !prelude.contains("≤"));
    let list_basic = census
        .tokens_for(true, &[module("Init.Data.List.Basic")])
        .expect("Init.Data.List.Basic");
    assert!(list_basic.contains("=") && list_basic.contains("≤"));
    // A module the census cannot describe is refused, not skipped.
    assert_eq!(
        census.tokens_for(true, &[module("Mathlib.Logic.Basic")]),
        Err(UnknownModule(module("Mathlib.Logic.Basic")))
    );
}

#[test]
fn implicit_init_matches_the_explicit_walk_and_preserves_error_order() {
    let census = reference_census();
    for mut roots in [
        vec![],
        vec![module("Init"), module("Init.Prelude")],
        vec![module("Std"), module("Std")],
        vec![module("Missing.First"), module("Missing.Last")],
    ] {
        let implicit = census.closure(false, &roots);
        let tokens = census.tokens_for(false, &roots);
        roots.push(module("Init"));
        assert_eq!(implicit, census.closure(true, &roots));
        assert_eq!(tokens, census.tokens_for(true, &roots));
    }
    assert_eq!(
        census.closure(false, &[module("Missing.First"), module("Missing.Last")]),
        Err(UnknownModule(module("Missing.Last")))
    );
    assert!(census.closure(true, &[]).unwrap().is_empty());
}

#[test]
fn implicit_imports_belong_to_their_own_census() {
    let real = reference_census();
    let row = GRAMMAR_CENSUS
        .lines()
        .find(|line| line.starts_with("module\tInit\timports="))
        .unwrap();
    let isolated = GRAMMAR_CENSUS.replacen(row, "module\tInit\timports=", 1);
    let isolated = TokenCensus::parse(&isolated).unwrap();
    assert_eq!(
        isolated.closure(false, &[]).unwrap(),
        BTreeSet::from([module("Init")])
    );
    assert_eq!(
        isolated.tokens_for(false, &[]),
        isolated.tokens_for(true, &[module("Init")])
    );
    assert!(!isolated.tokens_for(false, &[]).unwrap().contains("≤"));
    assert!(real.tokens_for(false, &[]).unwrap().contains("≤"));
}

/// The planted check the bead asks for: the lexer's acceptance of `⟨` is caused by the census
/// row and by nothing else.
#[test]
fn removing_a_census_row_makes_its_token_refuse() {
    let real = TokenCensus::parse(GRAMMAR_CENSUS).expect("the checked-in census parses");
    let real_table = real.table_for(true, &[]).expect("no imports");
    assert_eq!(
        lex_one(&real_table, "⟨hp, hq⟩"),
        Ok(TokenKind::Symbol("⟨".to_string()))
    );

    let declared = count(GRAMMAR_CENSUS, "builtin-tokens");
    let row = "builtin-token\t⟨\t";
    let planted: String = GRAMMAR_CENSUS
        .lines()
        .filter(|line| !line.starts_with(row))
        .map(|line| {
            if line == format!("count\tbuiltin-tokens\t{declared}") {
                format!("count\tbuiltin-tokens\t{}\n", declared - 1)
            } else {
                format!("{line}\n")
            }
        })
        .collect();
    assert_eq!(planted.lines().count(), GRAMMAR_CENSUS.lines().count() - 1);
    let mutant = TokenCensus::parse(&planted).expect("a consistent mutant parses");
    // Init.RCases independently contributes this token to ordinary files.
    assert!(mutant.tokens_for(false, &[]).unwrap().contains("⟨"));
    let mutant_table = mutant.table_for(true, &[]).expect("no imports");
    assert_eq!(
        lex_one(&mutant_table, "⟨hp, hq⟩"),
        Err(TokenError::NotAToken { at: BytePos(0) }),
        "without its census row `⟨` must refuse exactly as the hand table did"
    );
    // Only that token moved.
    let mut expected: BTreeSet<&str> = real_table.tokens().into_iter().collect();
    expected.remove("⟨");
    assert_eq!(
        mutant_table.tokens().into_iter().collect::<BTreeSet<_>>(),
        expected
    );

    // Dropping the row but not its count is a truncated census: refused, never a smaller table.
    let truncated: String = GRAMMAR_CENSUS
        .lines()
        .filter(|line| !line.starts_with(row))
        .map(|line| format!("{line}\n"))
        .collect();
    assert_eq!(
        TokenCensus::parse(&truncated),
        Err(CensusError::CountMismatch {
            what: "builtin-tokens",
            declared,
            found: declared - 1
        })
    );
}

#[test]
fn malformed_censuses_are_refused_by_name() {
    assert_eq!(
        TokenCensus::parse("schema\tsomething-else/1\n"),
        Err(CensusError::Schema {
            found: Some("schema\tsomething-else/1".to_string())
        })
    );
    assert_eq!(
        TokenCensus::parse("# only a comment\n"),
        Err(CensusError::Schema { found: None })
    );
    // A duplicated token row.
    let first = GRAMMAR_CENSUS
        .lines()
        .find(|line| line.starts_with("builtin-token\t"))
        .expect("a builtin-token row");
    let doubled = GRAMMAR_CENSUS.replacen(first, &format!("{first}\n{first}"), 1);
    assert!(matches!(
        TokenCensus::parse(&doubled),
        Err(CensusError::Duplicate { .. })
    ));
    // An import that leaves the census.
    let opened = GRAMMAR_CENSUS.replacen(
        "module\tInit.Core\timports=",
        "module\tInit.Core\timports=Lean.Elab ",
        1,
    );
    assert_ne!(opened, GRAMMAR_CENSUS, "the Init.Core module row exists");
    assert_eq!(
        TokenCensus::parse(&opened),
        Err(CensusError::OpenClosure {
            module: "Init.Core".to_string(),
            import: "Lean.Elab".to_string()
        })
    );
}

#[test]
fn the_header_and_the_body_use_the_pins_two_tables() {
    // `prelude` is a token only while the header is parsed (`Module.updateTokens`).
    assert_eq!(
        lex_one(header_table(), "prelude"),
        Ok(TokenKind::Symbol("prelude".to_string()))
    );
    assert!(matches!(
        lex_one(implicit_init_table(), "prelude"),
        Ok(TokenKind::Ident(_))
    ));
    // The header is lexed before any import, so Init notation is absent there.
    assert!(!header_table().contains("="));
    assert!(implicit_init_table().contains("="));
}

#[test]
fn production_lexes_the_tokens_the_hand_table_refused() {
    // Every token the retired hand table refused now both lexes and parses through the
    // unified builtin+Init registry engine, including interpolated strings `s!"..."`.
    let parsed_interp = parse_source_command("def p : String := s!\"x\"".as_bytes())
        .expect("`s!` parses under the unified implicit-Init registry");
    assert_eq!(
        parsed_interp.reconstruct_original(),
        "def p : String := s!\"x\"".as_bytes()
    );
    // `≤` was the second: the relation parsers (`«term_≤_»`) now take it, with the pin's tree
    // in `RELATIONS_AND_EXISTENTIALS` (`omega` parses too, and the elaborator refuses it).
    assert!(
        parse_source_command("theorem o (a b : Nat) (h : a < b) : a + 1 ≤ b := h".as_bytes())
            .is_ok()
    );
    // `×` was the fourth: Init's infixes now take it, with the pin's tree in
    // `INFIXES_AND_UNTYPED_BINDERS`.
    assert!(parse_source_command("def p (α β : Type) : Type := α × β".as_bytes()).is_ok());
    // `<|` was the fifth, with the pin's trees in `INFIXES_AND_UNTYPED_BINDERS`.
    assert!(parse_source_command("def p : Nat := id <| 1".as_bytes()).is_ok());
    // `|>` was the sixth, with the pin's trees in `PIPE_RIGHT`.
    assert!(parse_source_command("def p : Nat := 1 |> id".as_bytes()).is_ok());
    // `>>=` was the seventh, with the pin's trees in `BIND_LIST_RELATIONS_AND_PREFIXES`.
    assert!(parse_source_command("def p : Option Nat := some 1 >>= some".as_bytes()).is_ok());
    // `$` was the eighth, with the pin's trees in `DOLLAR_PIPELINE`.
    assert!(parse_source_command("def p : Nat := id $ 1".as_bytes()).is_ok());
    // `⟨` was the third: the anonymous-constructor parser (Term.anonymousCtor) now takes it.
    assert!(
        parse_source_command(
            "example (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩".as_bytes()
        )
        .is_ok()
    );
}

/// Programs the pinned Reference refuses at a keyword used as a name, with its first error
/// verbatim. Frozen fixture, captured by running `lean <file>` with the toolchain `SUITE.lock`
/// pins (v4.32.0, commit `8c9756b2`) on 2026-10-05; there is no update mode. The hand-written
/// table parsed all five (each keyword was an identifier there); the derived table refuses each
/// at the token the Reference names, except a word in the seed allowance, which is a declared
/// divergence until it leaves (`exists` and `from` left it with fln-ffce). The escaped spelling
/// the Reference accepts parses. The last five rows are the witnesses `franken_lean-z8j.1.6.2`
/// names (`universe`, `scoped`, `local`, `repeat`, `prefix` as declaration names), captured the
/// same way on 2026-10-09.
const REFERENCE_KEYWORD_REFUSALS: &[(&str, &str)] = &[
    (
        "def at : Nat := 1",
        "1:3: error: unexpected token 'at'; expected identifier",
    ),
    (
        "def f (from : Nat) : Nat := from",
        "1:7: error: unexpected token 'from'; expected '_' or identifier",
    ),
    (
        "theorem show : True := trivial",
        "1:7: error: unexpected token 'show'; expected identifier",
    ),
    (
        "def g (exists : Nat) : Nat := exists",
        "1:7: error: unexpected token 'exists'; expected '_' or identifier",
    ),
    (
        "def h (using : Nat) : Nat := using",
        "1:7: error: unexpected token 'using'; expected '_' or identifier",
    ),
    (
        "theorem universe : True := trivial",
        "1:7: error: unexpected token 'universe'; expected identifier",
    ),
    (
        "theorem scoped : True := trivial",
        "1:7: error: unexpected token 'scoped'; expected identifier",
    ),
    (
        "theorem local : True := trivial",
        "1:7: error: unexpected token 'local'; expected identifier",
    ),
    (
        "theorem repeat : True := trivial",
        "1:7: error: unexpected token 'repeat'; expected identifier",
    ),
    (
        "theorem prefix : True := trivial",
        "1:7: error: unexpected token 'prefix'; expected identifier",
    ),
];

/// An escaped keyword is an identifier at the pin: `lean` accepts this file (exit 0, no output),
/// captured with the toolchain `SUITE.lock` pins on 2026-10-05.
const REFERENCE_ESCAPED_KEYWORD: &str = "def «end» : Nat := 1\ntheorem t : «end» = 1 := rfl\n";

#[test]
fn escaped_keywords_are_identifiers_as_at_the_pin() {
    for command in REFERENCE_ESCAPED_KEYWORD.lines() {
        assert!(
            parse_definition(command.as_bytes()).is_ok(),
            "{command}: the Reference accepts it"
        );
    }
    assert!(matches!(
        lex_one(production_table(), "«end»"),
        Ok(TokenKind::Ident(_))
    ));
}

#[test]
fn keyword_refusals_agree_with_the_pinned_reference() {
    for (source, reference) in REFERENCE_KEYWORD_REFUSALS {
        let token = reference
            .split('\'')
            .nth(1)
            .expect("the Reference message names the token");
        // The Reference positions an unexpected token's message at the start of the whitespace
        // before it (`mkErrorMessage`, `Lean/Parser/Module.lean:52-56`). Each source is one ASCII
        // line, so its column is a byte offset, and the refused token follows that whitespace.
        let column: usize = reference
            .split(':')
            .nth(1)
            .and_then(|column| column.parse().ok())
            .expect("line:column");
        assert!(source.is_ascii(), "{source}");
        assert!(
            source[column..].trim_start().starts_with(token),
            "{source}: `{token}` follows column {column}"
        );
        match parse_definition(source.as_bytes()) {
            Err(NatDefinitionParseError::GeneratedParser { at: refused, .. }) => {
                assert_eq!(
                    refused,
                    BytePos(column),
                    "{source}: refused where the Reference reports it"
                );
            }
            other => panic!("{source}: the Reference refuses ({reference}), got {other:?}"),
        }
        // Escaped, the same word is an identifier and the Reference accepts the program.
        // Replace whole-word occurrences only (e.g., do not corrupt `Nat` into `N«at»`, which
        // the Reference itself refuses with `unexpected identifier` due to missing whitespace).
        let mut escaped = String::with_capacity(source.len() + 8);
        let bytes = source.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let before_ok =
                i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let end = i + token.len();
            let after_ok = end == bytes.len()
                || (end < bytes.len()
                    && !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_'));
            if before_ok && source[i..].starts_with(token) && after_ok {
                escaped.push('«');
                escaped.push_str(token);
                escaped.push('»');
                i = end;
            } else {
                let ch = source[i..].chars().next().unwrap();
                escaped.push(ch);
                i += ch.len_utf8();
            }
        }
        assert!(
            parse_definition(escaped.as_bytes()).is_ok(),
            "{escaped} must parse"
        );
    }
}

/// No keyword is lexed as a name: every alphabetic token of the census table is a keyword in
/// production, and its escaped spelling is an identifier. This is what the retired seed
/// allowance broke for twelve words; re-adding any word anywhere fails here.
#[test]
fn every_keyword_is_reserved_in_production() {
    // Every keyword of the census table, lexed by the production lexer: a word dropped from
    // production's table would lex as an identifier here.
    let production = production_table();
    let mut words = 0;
    for token in implicit_init_table().tokens() {
        if !token.chars().next().is_some_and(char::is_alphabetic)
            || !token.chars().all(|c| c.is_alphanumeric() || c == '_')
        {
            continue;
        }
        words += 1;
        assert!(
            matches!(lex_one(production, token), Ok(TokenKind::Symbol(symbol)) if symbol == token),
            "`{token}` must lex as a keyword"
        );
        assert!(
            matches!(
                lex_one(production, &format!("«{token}»")),
                Ok(TokenKind::Ident(_))
            ),
            "`«{token}»` must lex as an identifier"
        );
    }
    // Not vacuous: the pin's Init table has well over a hundred alphabetic keywords.
    assert!(
        words > 100,
        "only {words} alphabetic keywords: a broken table"
    );
}

/// Totality of the kind-use census, against the grammar census.
#[test]
fn every_kind_init_and_std_use_is_registered_and_every_replay_was_faithful() {
    // The replay set is the module set.
    let modules: BTreeSet<&str> = rows(GRAMMAR_CENSUS, "module").map(|f| f[1]).collect();
    let files: BTreeMap<&str, Vec<&str>> = rows(KIND_USE, "file").map(|f| (f[1], f)).collect();
    assert_eq!(
        files.keys().copied().collect::<BTreeSet<_>>(),
        modules,
        "every Init/Std module is replayed exactly once"
    );
    assert_eq!(count(KIND_USE, "files"), files.len());
    assert!(
        files.len() >= 1000,
        "a broken scan, not a small stdlib: {}",
        files.len()
    );

    // Every replay was faithful: zero errors, no fault, and real work done.
    let mut commands = 0;
    for (module, fields) in &files {
        assert_eq!(
            fields.len(),
            6,
            "{module}: a faulted replay has no counts: {fields:?}"
        );
        assert_eq!(
            fields[4], "errors=0",
            "{module}: the Reference's own replay must be clean"
        );
        commands += fields[3]
            .strip_prefix("commands=")
            .and_then(|n| n.parse::<usize>().ok())
            .expect("commands=");
    }
    assert_eq!(commands, count(KIND_USE, "commands"));
    assert_eq!(count(KIND_USE, "errors"), 0);
    assert_eq!(count(KIND_USE, "faults"), 0);

    // Every kind used is one the Reference knows: a builtin node kind, a header-parser kind, a
    // named special kind (`identKind`, `fieldIdxKind`, …), a kind some module's parser extension
    // declares (Lean.* included: Init's Verso docstrings build `Lean.Doc.Syntax` nodes), a
    // syntax declaration's own kind, or a category's antiquotation pseudo-kind.
    let mut registered: BTreeSet<&str> = BTreeSet::new();
    registered.extend(rows(GRAMMAR_CENSUS, "builtin-node-kind").map(|f| f[1]));
    registered.extend(rows(GRAMMAR_CENSUS, "header-node-kind").map(|f| f[1]));
    registered.extend(rows(GRAMMAR_CENSUS, "syntax-node-kind-constant").map(|f| f[2]));
    registered.extend(rows(GRAMMAR_CENSUS, "syntax-decl").map(|f| f[2]));
    for fields in rows(GRAMMAR_CENSUS, "module-kinds") {
        registered.extend(fields[3].split(' '));
    }
    let mut categories: BTreeSet<&str> = rows(GRAMMAR_CENSUS, "category").map(|f| f[1]).collect();
    categories.extend(rows(GRAMMAR_CENSUS, "module-category").map(|f| f[2]));
    assert!(
        registered.len() >= 2000 && categories.len() >= 10,
        "a broken scan"
    );

    let mut used = BTreeSet::new();
    let mut unknown: BTreeMap<&str, &str> = BTreeMap::new();
    for fields in rows(KIND_USE, "uses") {
        assert!(
            files.contains_key(fields[1]),
            "a uses row for an unreplayed module"
        );
        for kind in fields[2].split(' ').filter(|kind| !kind.is_empty()) {
            used.insert(kind);
            let pseudo = kind
                .strip_suffix(".pseudo.antiquot")
                .is_some_and(|category| categories.contains(category));
            if !registered.contains(kind) && !pseudo {
                unknown.entry(kind).or_insert(fields[1]);
            }
        }
    }
    assert_eq!(used.len(), count(KIND_USE, "distinct-kinds"));
    // The reviewed remainder: kinds the pinned parser FUNCTIONS build with a literal name and
    // register nowhere, so no census row can name them. Exact in both directions — a new
    // unregistered kind fails, and so does a member that stops occurring.
    let remainder: BTreeSet<&str> = [
        // `Lean/Parser/Basic.lean:1871`: `s.mkNode (kind ++ `antiquot_suffix_splice) …`
        "many.antiquot_suffix_splice",
        "optional.antiquot_suffix_splice",
        "sepBy.antiquot_suffix_splice",
        // `Lean/Parser/Basic.lean:1785`: `s.mkNode (`token_antiquot) …`
        "token_antiquot",
    ]
    .into_iter()
    .collect();
    assert_eq!(
        unknown.keys().copied().collect::<BTreeSet<_>>(),
        remainder,
        "kinds Init/Std use that the grammar census does not register (kind -> first user): {unknown:?}"
    );
    assert!(
        !used.contains("missing"),
        "no replayed command contains a parse hole"
    );

    // The syntax-extension commands are counted per kind and listed per file.
    let listed = rows(KIND_USE, "syntax-command").count();
    let per_kind: usize = rows(KIND_USE, "syntax-command-kind")
        .map(|f| f[2].parse::<usize>().expect("numeral"))
        .sum();
    assert_eq!(listed, per_kind);
    assert_eq!(listed, count(KIND_USE, "syntax-commands"));
}

/// The registrations the bead lists exist in the census with the shape it asks for.
#[test]
fn the_builtin_registration_census_names_kinds_categories_and_precedences() {
    let parsers: Vec<Vec<&str>> = rows(GRAMMAR_CENSUS, "builtin-parser").collect();
    assert_eq!(parsers.len(), count(GRAMMAR_CENSUS, "builtin-parsers"));
    let categories: BTreeMap<&str, usize> = rows(GRAMMAR_CENSUS, "category")
        .map(|f| {
            (
                f[1],
                f[4].strip_prefix("parsers=")
                    .and_then(|n| n.parse().ok())
                    .expect("parsers="),
            )
        })
        .collect();
    assert_eq!(categories.values().sum::<usize>(), parsers.len());
    for category in [
        "term", "command", "tactic", "level", "prio", "prec", "attr", "doElem",
    ] {
        assert!(categories.contains_key(category), "category {category}");
    }
    let anonymous = parsers
        .iter()
        .find(|f| f[2] == "Lean.Parser.Term.anonymousCtor")
        .expect("the anonymous-constructor parser is a builtin term parser");
    assert_eq!(anonymous[1], "term");
    assert_eq!(anonymous[3], "leading");
    assert_eq!(anonymous[5], "prec=1024");
    let tokens: BTreeSet<&str> = anonymous[9]
        .strip_prefix("tokens=")
        .expect("tokens=")
        .split(' ')
        .collect();
    assert!(tokens.contains("⟨") && tokens.contains("⟩"));
    let app = parsers
        .iter()
        .find(|f| f[2] == "Lean.Parser.Term.app")
        .expect("application");
    assert_eq!(
        (app[3], app[5], app[6]),
        ("trailing", "prec=1022", "lhs-prec=1024")
    );

    let keyed: BTreeSet<&str> = rows(GRAMMAR_CENSUS, "registration").map(|f| f[1]).collect();
    for attribute in [
        "builtin_term_elab",
        "builtin_command_elab",
        "builtin_tactic",
        "builtin_macro",
        "builtin_doElem_elab",
    ] {
        assert!(keyed.contains(attribute), "{attribute} registrations");
    }
    assert_eq!(
        rows(GRAMMAR_CENSUS, "registration").count(),
        count(GRAMMAR_CENSUS, "keyed-registrations")
    );
    let families: usize = rows(GRAMMAR_CENSUS, "registration-family")
        .map(|f| f[2].parse::<usize>().expect("numeral"))
        .sum();
    assert_eq!(
        families,
        count(GRAMMAR_CENSUS, "registrations"),
        "every _regBuiltin declaration is classified into exactly one family"
    );
    assert_eq!(
        rows(GRAMMAR_CENSUS, "syntax-decl").count(),
        count(GRAMMAR_CENSUS, "init-std-syntax-decls")
    );
}

/// The derived G3 file ladder for `franken_lean-z8j.1.12` (bead `fln-vokf`):
/// `contracts/REFERENCE_G3_LADDER.txt` matches live Rust re-derivation from the two
/// pinned censuses row-for-row and kind-reach-for-kind-reach, starts at `Init.Prelude`,
/// respects the full Init/Std import DAG, and covers every module and used kind.
#[test]
fn the_g3_ladder_matches_the_checked_in_contract_and_is_topologically_valid() {
    use fln_parse::g3_ladder::{G3Ladder, REFERENCE_G3_LADDER, reference_g3_ladder};

    let parsed = G3Ladder::parse(REFERENCE_G3_LADDER)
        .expect("checked-in contracts/REFERENCE_G3_LADDER.txt parses cleanly");
    let derived = reference_g3_ladder();

    assert_eq!(
        parsed.entries(),
        derived.entries(),
        "contracts/REFERENCE_G3_LADDER.txt drifted from live derivation (run scripts/extract/gen_g3_file_ladder.py generate)"
    );
    assert_eq!(
        parsed.kind_reach(),
        derived.kind_reach(),
        "kind-reach rows drifted from live derivation"
    );
    assert_eq!(parsed.max_depth(), derived.max_depth());

    assert_eq!(derived.entries().len(), count(KIND_USE, "files"));
    assert_eq!(
        derived.kind_reach().len(),
        count(KIND_USE, "distinct-kinds")
    );
    let zero_import_roots: BTreeSet<&str> = derived
        .entries()
        .iter()
        .filter(|entry| entry.depth == 0)
        .map(|entry| {
            assert!(entry.imports.is_empty());
            entry.module.as_str()
        })
        .collect();
    assert_eq!(
        zero_import_roots,
        BTreeSet::from(["Init.Grind.ToInt", "Init.Prelude"]),
        "zero-import roots of the pinned v4.36.0 Init/Std DAG"
    );

    let rank_by_mod: BTreeMap<&str, usize> = derived
        .entries()
        .iter()
        .map(|entry| (entry.module.as_str(), entry.rank))
        .collect();
    for entry in derived.entries() {
        for import in &entry.imports {
            let imp_rank = rank_by_mod[import.as_str()];
            assert!(
                imp_rank < entry.rank,
                "{} (rank {}) precedes import {} (rank {})",
                entry.module,
                entry.rank,
                import,
                imp_rank
            );
        }
    }
}

/// Eligibility rule and planted mutation check for the G3 ladder (`fln-vokf`):
/// a module is eligible iff all of its syntax kinds AND all of its transitive imports'
/// syntax kinds exist; removing one kind disqualifies exactly its direct + transitive cone.
#[test]
fn g3_ladder_eligibility_and_planted_kind_removal() {
    use fln_parse::g3_ladder::reference_g3_ladder;

    let ladder = reference_g3_ladder();
    let empty = BTreeSet::new();
    assert!(
        ladder.eligible_modules(&empty).is_empty(),
        "no module is eligible with an empty syntax-kind set"
    );

    let all_kinds: BTreeSet<String> = ladder.kind_reach().keys().cloned().collect();
    assert_eq!(
        ladder.eligible_modules(&all_kinds).len(),
        ladder.entries().len(),
        "every Init/Std module is eligible once all 934 used kinds exist"
    );

    // With only Init.Prelude's own kinds, Init.Prelude itself is eligible, and the next
    // unlockable frontier only contains modules whose imports are already eligible.
    let prelude_kinds = ladder
        .module_uses("Init.Prelude")
        .expect("Init.Prelude uses")
        .clone();
    let eligible_with_prelude = ladder.eligible_modules(&prelude_kinds);
    assert!(
        eligible_with_prelude
            .iter()
            .any(|entry| entry.module == "Init.Prelude"),
        "Init.Prelude becomes eligible once all of its own kinds exist"
    );
    let frontier = ladder.next_unlockable(&prelude_kinds, 5);
    assert!(
        !frontier.is_empty(),
        "at least one direct Init.Prelude consumer appears in the next-unlockable frontier"
    );
    for (entry, missing) in &frontier {
        assert!(
            !missing.is_empty(),
            "next_unlockable entry {} must have at least one missing kind",
            entry.module
        );
    }

    // Planted kind removal: removing one single kind disqualifies exactly its
    // `kind-reach.transitive` count of modules, and missing_kinds_for names only that kind.
    for target_kind in ["Lean.Parser.Term.byTactic", "«term_≥_»"] {
        let reach = ladder
            .kind_reach()
            .get(target_kind)
            .unwrap_or_else(|| panic!("expected kind {target_kind} in ladder"));
        let mut reduced = all_kinds.clone();
        assert!(reduced.remove(target_kind));

        let eligible_after = ladder.eligible_modules(&reduced);
        let ineligible_count = ladder.entries().len() - eligible_after.len();
        assert_eq!(
            ineligible_count, reach.transitive,
            "removing {target_kind} must disqualify exactly its {} transitive dependents",
            reach.transitive
        );
        let eligible_names: BTreeSet<&str> = eligible_after
            .iter()
            .map(|entry| entry.module.as_str())
            .collect();
        for entry in ladder.entries() {
            let missing = ladder
                .missing_kinds_for(&entry.module, &reduced)
                .expect("module in ladder");
            if eligible_names.contains(entry.module.as_str()) {
                assert!(
                    missing.is_empty(),
                    "{} is eligible yet had missing {missing:?}",
                    entry.module
                );
            } else {
                assert_eq!(
                    missing,
                    BTreeSet::from([target_kind.to_owned()]),
                    "{} became ineligible for a reason other than {target_kind}",
                    entry.module
                );
            }
        }
    }
}

/// Malformed or cyclic G3 ladder inputs are refused with typed errors, never skipped.
#[test]
fn malformed_g3_ladder_inputs_are_refused() {
    use fln_parse::g3_ladder::{G3Ladder, LadderError, REFERENCE_G3_LADDER};

    assert!(matches!(
        G3Ladder::parse("schema\twrong/1\n"),
        Err(LadderError::Schema { .. })
    ));

    let actual_modules = count(KIND_USE, "files");
    let expected_line = format!("count\tmodules\t{actual_modules}");
    let wrong_modules = actual_modules - 1;
    let bad_count = REFERENCE_G3_LADDER.replacen(
        &expected_line,
        &format!("count\tmodules\t{wrong_modules}"),
        1,
    );
    assert!(matches!(
        G3Ladder::parse(&bad_count),
        Err(LadderError::CountMismatch {
            what: "modules",
            declared,
            found,
        }) if declared == wrong_modules && found == actual_modules
    ));

    // Planted import cycle in synthetic censuses.
    let cyclic_grammar = "\
schema\tfln-reference-grammar-census/1
count\tinit-std-modules\t2
module\tA\timports=B
module\tB\timports=A
";
    let cyclic_uses = "\
schema\tfln-reference-syntax-kind-use/1
count\tfiles\t2
count\tdistinct-kinds\t1
count\terrors\t0
count\tfaults\t0
file\tA\tA.lean\tcommands=1\terrors=0\tkinds=1
uses\tA\tk1
file\tB\tB.lean\tcommands=1\terrors=0\tkinds=1
uses\tB\tk1
";
    assert!(matches!(
        G3Ladder::derive(cyclic_grammar, cyclic_uses),
        Err(LadderError::ImportCycle { .. })
    ));

    // Planted open-closure import.
    let open_grammar = "\
schema\tfln-reference-grammar-census/1
count\tinit-std-modules\t1
module\tA\timports=Missing
";
    let open_uses = "\
schema\tfln-reference-syntax-kind-use/1
count\tfiles\t1
count\tdistinct-kinds\t1
count\terrors\t0
count\tfaults\t0
file\tA\tA.lean\tcommands=1\terrors=0\tkinds=1
uses\tA\tk1
";
    assert!(matches!(
        G3Ladder::derive(open_grammar, open_uses),
        Err(LadderError::OpenClosure { .. })
    ));
}
