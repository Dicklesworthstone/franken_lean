//! The production lexer's token table, derived from the pin and never transcribed (Rule D5;
//! beads `fln-vokf`, `fln-notation-from-imports-0edr`).
//!
//! ## Where Lean's tokens come from
//!
//! Upstream has no fixed token list (see `fln_syntax::token`). A file's table is the union of
//! two sources, both recorded in `contracts/REFERENCE_GRAMMAR_CENSUS.txt` by
//! `scripts/extract/gen_grammar_census.sh` from the pinned Reference:
//!
//! 1. **The builtin table.** Every builtin parser compiled into the binary registers the tokens
//!    its `ParserInfo` collects (`addBuiltinParser` → `updateBuiltinTokens`). Every environment
//!    starts from this table whatever it imports, so `⟨`, `fun`, `by` and `match` are tokens even
//!    in a `prelude` file that imports nothing. Census rows `builtin-token`.
//! 2. **Imported syntax.** `syntax`, `notation`, `infixl`, … record parser-extension `token`
//!    entries in the module that declares them, and a file sees the entries of its whole import
//!    closure. `+`, `=` and `≤` arrive this way, from `Init`. Census rows `module` (imports) and
//!    `module-tokens` (the module's own entries).
//!
//! The module header is parsed before any import is loaded, against the builtin table plus the
//! header parser's own tokens (`Lean.Parser.Module.updateTokens`): census rows `header-token`.
//!
//! The closure rule — builtin table plus the global token entries of the reflexive-transitive
//! import closure — is not assumed: the extractor compares it with the table `importModules`
//! actually builds for six sample closures and refuses to publish on any difference (census rows
//! `closure-check`, whose sizes [`TokenCensus::table_for`] reproduces in this crate's tests).
//!
//! ## What production uses, and what it does not yet do
//!
//! For ordinary and `prelude` files whose imports appear in the checked-in `Init`/`Std` grammar
//! census, `SourceGrammar` constructs a [`crate::extensions::FileGrammar`] from the census import
//! closure (`TokenCensus::tokens_for` plus `module-tokens ... scoped:<ns>` and `syntax-decl ...
//! scoped:<ns>`):
//!
//! * a `prelude` file on the `lean` door sees only its explicit import closure (`prelude` with no
//!   imports uses the 238 builtin tokens; `prelude import Init.Prelude` sees builtin tokens and
//!   not `+`, `=` or `at`);
//! * `scoped` syntax and tokens from census-covered imports are recorded in the census by
//!   namespace and activated lexically on `open` / `open scoped` / `open … in` / `namespace`;
//! * a file importing a module outside the census (Lean.*, Mathlib, user modules) draws its
//!   non-census tokens and parser descriptions from imported `.olean` parser journals
//!   (`ArtifactGrammar`), while retaining census entries for any `Init`/`Std` imports in its
//!   closure.
//!
//! Standalone body parsers with no active [`crate::extensions::with_grammar`] scope fall back to
//! [`implicit_init_table`].
//!
//! ## No keyword is lexed as an identifier
//!
//! Declaration bodies and scope commands lex against the same table, [`implicit_init_table`],
//! so every keyword at the pin is reserved, as in the Reference (bead
//! `franken_lean-z8j.1.6.2`). A seed-dialect allowance once kept twelve keywords lexed as names
//! for frozen examples and tests; their users were renamed and the allowance is gone.
//! `the_production_table_is_exactly_the_census_table_for_an_ordinary_file` fails if any word
//! is ever taken out of the table again.

use fln_core::name::Name;
use fln_syntax::token::TokenTable;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::OnceLock;

/// The checked-in census, as generated from the pin.
pub const GRAMMAR_CENSUS: &str = include_str!("../../../contracts/REFERENCE_GRAMMAR_CENSUS.txt");

const SCHEMA: &str = "fln-reference-grammar-census/1";

/// A floor on the builtin table. The pin has 238; a census that parses but yields far fewer was
/// truncated or mis-generated, and an empty table would make every symbol a lexical refusal.
const MIN_BUILTIN_TOKENS: usize = 200;

/// Why the census text cannot be used.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CensusError {
    /// The first data row is not this crate's schema.
    Schema { found: Option<String> },
    /// A row this module consumes does not have its shape.
    Malformed { line: usize, reason: &'static str },
    /// A token or module appears twice where the extractor emits it once.
    Duplicate { line: usize, what: String },
    /// A `count` row disagrees with the rows present: a truncated or hand-edited census.
    CountMismatch {
        what: &'static str,
        declared: usize,
        found: usize,
    },
    /// The builtin table is implausibly small.
    TooFewBuiltinTokens { found: usize },
    /// A census module imports a module the census does not describe, so closures are not
    /// computable from it.
    OpenClosure { module: String, import: String },
}

impl fmt::Display for CensusError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Schema { found } => write!(f, "expected schema {SCHEMA}, found {found:?}"),
            Self::Malformed { line, reason } => write!(f, "line {line}: {reason}"),
            Self::Duplicate { line, what } => write!(f, "line {line}: duplicate {what}"),
            Self::CountMismatch {
                what,
                declared,
                found,
            } => write!(f, "count {what} declares {declared}, rows give {found}"),
            Self::TooFewBuiltinTokens { found } => write!(
                f,
                "{found} builtin tokens is below the floor of {MIN_BUILTIN_TOKENS}"
            ),
            Self::OpenClosure { module, import } => {
                write!(
                    f,
                    "module {module} imports {import}, which the census lacks"
                )
            }
        }
    }
}

/// A header names a module the census does not describe, so its token table is not derivable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnknownModule(pub Name);

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct CensusModule {
    imports: Vec<Name>,
    global_tokens: BTreeSet<String>,
    /// `scoped` token entries, by the namespace whose `open` (or `namespace`) activates them.
    scoped_tokens: BTreeMap<Name, BTreeSet<String>>,
}

/// A token row may precede its module declaration. Keep validated import
/// spellings borrowed until all declarations, including forward references,
/// are available. An empty import list is distinct from a missing row.
#[derive(Default)]
struct PendingModule<'a> {
    imports: Option<Vec<&'a str>>,
    entry: CensusModule,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ImplicitInit {
    closure: BTreeSet<Name>,
    tokens: BTreeSet<String>,
}

/// The token half of the grammar census.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TokenCensus {
    tokens: TokenRows,
    modules: BTreeMap<Name, CensusModule>,
    // File grammars repeatedly start from the same implicit import. Derive
    // this from this census only, including the error for a missing Init.
    implicit_init: Result<ImplicitInit, UnknownModule>,
}

fn checked_module_text(text: &str) -> Option<&str> {
    // Init/Std module names need no escaping; one that would is refused rather than guessed.
    if text.is_empty() || text.contains(['«', '»']) || text.split('.').any(str::is_empty) {
        return None;
    }
    Some(text)
}

fn module_name(text: &str) -> Option<Name> {
    Some(Name::from_components(checked_module_text(text)?.split('.')))
}

fn declared(
    counts: &BTreeMap<String, usize>,
    what: &'static str,
    found: usize,
) -> Result<(), CensusError> {
    match counts.get(what) {
        Some(&n) if n == found => Ok(()),
        Some(&n) => Err(CensusError::CountMismatch {
            what,
            declared: n,
            found,
        }),
        None => Err(CensusError::CountMismatch {
            what,
            declared: 0,
            found,
        }),
    }
}

/// The rows that say which tokens there are in every file, and in a header.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct TokenRows {
    counts: BTreeMap<String, usize>,
    builtin: BTreeSet<String>,
    header_only: BTreeSet<String>,
}

impl TokenRows {
    /// Rows that say something else are left to the caller.
    fn read(&mut self, line: usize, fields: &[&str]) -> Result<(), CensusError> {
        let malformed = |reason| CensusError::Malformed { line, reason };
        match fields[0] {
            "count" => {
                let [_, what, n] = fields else {
                    return Err(malformed("a count row has three fields"));
                };
                let n = n.parse().map_err(|_| malformed("a count is a numeral"))?;
                self.counts.insert((*what).to_string(), n);
            }
            "builtin-token" => {
                let [_, token, introducers] = fields else {
                    return Err(malformed("a builtin-token row has three fields"));
                };
                if !introducers.starts_with("introducers=") || !is_token(token) {
                    return Err(malformed(
                        "a builtin-token row names a token and its introducers",
                    ));
                }
                if !self.builtin.insert((*token).to_string()) {
                    return Err(CensusError::Duplicate {
                        line,
                        what: format!("builtin token {token}"),
                    });
                }
            }
            "header-token" => {
                let [_, token] = fields else {
                    return Err(malformed("a header-token row has two fields"));
                };
                if !is_token(token) {
                    return Err(malformed("a header token is a non-empty token"));
                }
                if !self.header_only.insert((*token).to_string()) {
                    return Err(CensusError::Duplicate {
                        line,
                        what: format!("header token {token}"),
                    });
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Whether they are all there.
    fn check_counts(&self) -> Result<(), CensusError> {
        declared(&self.counts, "builtin-tokens", self.builtin.len())?;
        declared(&self.counts, "header-only-tokens", self.header_only.len())
    }

    fn check_floor(&self) -> Result<(), CensusError> {
        if self.builtin.len() < MIN_BUILTIN_TOKENS {
            return Err(CensusError::TooFewBuiltinTokens {
                found: self.builtin.len(),
            });
        }
        Ok(())
    }

    /// The table that a module header is lexed against.
    fn header_table(&self) -> TokenTable {
        TokenTable::from_tokens(self.builtin.iter().chain(&self.header_only))
    }

    /// Only these rows of a census. Every file begins with a header, and the rest of the census,
    /// which is most of it, is not needed to read one.
    fn of(text: &str) -> Result<Self, CensusError> {
        let mut rows = census_rows(text);
        check_schema(rows.next())?;
        let mut tokens = Self::default();
        for (line, row) in rows {
            let is_wanted = ["count\t", "builtin-token\t", "header-token\t"]
                .iter()
                .any(|tag| row.starts_with(tag));
            if is_wanted {
                tokens.read(line, &row.split('\t').collect::<Vec<_>>())?;
            }
        }
        tokens.check_counts()?;
        tokens.check_floor()?;
        Ok(tokens)
    }
}

/// The rows of a census with the numbers of their lines.
fn census_rows(text: &str) -> impl Iterator<Item = (usize, &str)> {
    text.lines()
        .enumerate()
        .filter(|(_, row)| !row.is_empty() && !row.starts_with('#'))
        .map(|(index, row)| (index + 1, row))
}

fn check_schema(first: Option<(usize, &str)>) -> Result<(), CensusError> {
    match first {
        Some((_, row)) if row.split('\t').eq(["schema", SCHEMA]) => Ok(()),
        found => Err(CensusError::Schema {
            found: found.map(|(_, row)| row.to_string()),
        }),
    }
}

impl TokenCensus {
    /// Parse the rows this crate consumes. Rows for other consumers are skipped; every consumed
    /// row is checked for shape, duplicates and its declared count, so a truncated census is a
    /// refusal and never a smaller table.
    pub fn parse(text: &str) -> Result<TokenCensus, CensusError> {
        let mut tokens = TokenRows::default();
        let mut pending: BTreeMap<Name, PendingModule<'_>> = BTreeMap::new();
        // Only checked, unescaped, dot-separated string components enter
        // this index. Equal spellings here imply equal structural names and
        // vice versa. External Name lookups remain structural.
        let mut module_rows: BTreeMap<&str, Name> = BTreeMap::new();
        let mut rows = census_rows(text);
        check_schema(rows.next())?;
        for (line, row) in rows {
            let fields: Vec<&str> = row.split('\t').collect();
            let malformed = |reason| CensusError::Malformed { line, reason };
            match fields[0] {
                "module" => {
                    let [_, module, imports] = fields.as_slice() else {
                        return Err(malformed("a module row has three fields"));
                    };
                    let name = module_name(module).ok_or_else(|| malformed("module name"))?;
                    let imports = imports
                        .strip_prefix("imports=")
                        .ok_or_else(|| malformed("a module row lists imports="))?;
                    let imports = imports
                        .split(' ')
                        .filter(|name| !name.is_empty())
                        .map(|name| {
                            checked_module_text(name).ok_or_else(|| malformed("import name"))
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let row = pending.entry(name);
                    if module_rows.insert(*module, row.key().clone()).is_some() {
                        return Err(CensusError::Duplicate {
                            line,
                            what: format!("module {}", row.key().to_display_string()),
                        });
                    }
                    row.or_default().imports = Some(imports);
                }
                "module-tokens" => {
                    let [_, module, scope, tokens] = fields.as_slice() else {
                        return Err(malformed("a module-tokens row has four fields"));
                    };
                    let module = module_name(module).ok_or_else(|| malformed("module name"))?;
                    if *scope == "global" {
                        let entry = &mut pending.entry(module).or_default().entry;
                        if !entry.global_tokens.is_empty() {
                            return Err(CensusError::Duplicate {
                                line,
                                what: "global module-tokens row".to_string(),
                            });
                        }
                        for token in tokens.split(' ') {
                            if !is_token(token) {
                                return Err(malformed("a module token is a non-empty token"));
                            }
                            entry.global_tokens.insert(token.to_string());
                        }
                    } else if let Some(namespace) = scope.strip_prefix("scoped:") {
                        // Active only where `open` or `namespace` activates the namespace
                        // (`crate::extensions`); never part of a file's base table.
                        let namespace =
                            module_name(namespace).ok_or_else(|| malformed("scoped namespace"))?;
                        let entry = &mut pending.entry(module).or_default().entry;
                        let scoped = entry.scoped_tokens.entry(namespace).or_default();
                        if !scoped.is_empty() {
                            return Err(CensusError::Duplicate {
                                line,
                                what: format!("scoped module-tokens row {scope}"),
                            });
                        }
                        for token in tokens.split(' ') {
                            if !is_token(token) {
                                return Err(malformed("a module token is a non-empty token"));
                            }
                            scoped.insert(token.to_string());
                        }
                    } else {
                        return Err(malformed("a module-tokens scope is global or scoped:<ns>"));
                    }
                }
                _ => tokens.read(line, &fields)?,
            }
        }
        tokens.check_counts()?;
        declared(&tokens.counts, "init-std-modules", module_rows.len())?;
        if let Some((orphan, _)) = pending.iter().find(|(_, row)| row.imports.is_none()) {
            // a module-tokens row for a module that has no module row, hence no imports
            return Err(CensusError::OpenClosure {
                module: orphan.to_display_string(),
                import: "<no module row>".to_string(),
            });
        }
        tokens.check_floor()?;
        // Resolve in Name order and then in the declared import order, so
        // the first open edge is unchanged even for unsorted census input.
        let mut modules = Vec::with_capacity(pending.len());
        for (module, mut row) in pending {
            let imports = row
                .imports
                .expect("all pending modules have declaration rows");
            row.entry.imports.reserve_exact(imports.len());
            for import in imports {
                let Some(name) = module_rows.get(import) else {
                    return Err(CensusError::OpenClosure {
                        module: module.to_display_string(),
                        import: import.to_owned(),
                    });
                };
                row.entry.imports.push(name.clone());
            }
            modules.push((module, row.entry));
        }
        let modules = modules.into_iter().collect();
        let init = [Name::from_components(["Init"])];
        let closure = Self::walk(&modules, BTreeSet::new(), &init);
        let implicit_init = closure.map(|closure| ImplicitInit {
            tokens: Self::collect_tokens(&modules, &tokens.builtin, &closure),
            closure,
        });
        Ok(TokenCensus {
            tokens,
            modules,
            implicit_init,
        })
    }

    /// The builtin table: the tokens of every builtin parser in the pinned binary.
    pub fn builtin_tokens(&self) -> impl Iterator<Item = &str> {
        self.tokens.builtin.iter().map(String::as_str)
    }

    /// The tokens the module header parser adds for the header only (`prelude`, `module`, …).
    pub fn header_only_tokens(&self) -> impl Iterator<Item = &str> {
        self.tokens.header_only.iter().map(String::as_str)
    }

    /// Whether the census describes `module`.
    pub fn knows_module(&self, module: &Name) -> bool {
        self.modules.contains_key(module)
    }

    fn init(&self) -> Result<&ImplicitInit, UnknownModule> {
        self.implicit_init.as_ref().map_err(Clone::clone)
    }

    fn collect_tokens(
        modules: &BTreeMap<Name, CensusModule>,
        builtin: &BTreeSet<String>,
        closure: &BTreeSet<Name>,
    ) -> BTreeSet<String> {
        let mut tokens = builtin.clone();
        for module in closure {
            tokens.extend(modules[module].global_tokens.iter().cloned());
        }
        tokens
    }

    /// Every token a file with this header sees: the builtin table plus the global token entries
    /// of the reflexive-transitive closure of its imports, where a file without `prelude` also
    /// imports `Init`. A module the census does not describe is refused, never skipped: its
    /// tokens are unknown, and a table missing them would silently relex the file.
    pub fn tokens_for(
        &self,
        prelude: bool,
        imports: &[Name],
    ) -> Result<BTreeSet<String>, UnknownModule> {
        if !prelude && self.within_init(imports) {
            return Ok(self.init()?.tokens.clone());
        }
        let closure = self.closure(prelude, imports)?;
        Ok(Self::collect_tokens(
            &self.modules,
            &self.tokens.builtin,
            &closure,
        ))
    }

    /// The reflexive-transitive closure of a header's imports, `Init` included without
    /// `prelude`: the modules whose syntax a file with this header sees.
    pub fn closure(
        &self,
        prelude: bool,
        imports: &[Name],
    ) -> Result<BTreeSet<Name>, UnknownModule> {
        // The original LIFO walk finished Init before any explicit import.
        // Seed exactly that visited set and preserve the first unknown name.
        let seen = if prelude {
            BTreeSet::new()
        } else {
            self.init()?.closure.clone()
        };
        Self::walk(&self.modules, seen, imports)
    }

    fn walk(
        modules: &BTreeMap<Name, CensusModule>,
        mut seen: BTreeSet<Name>,
        imports: &[Name],
    ) -> Result<BTreeSet<Name>, UnknownModule> {
        let mut roots = imports.to_vec();
        while let Some(module) = roots.pop() {
            if seen.contains(&module) {
                continue;
            }
            let Some(entry) = modules.get(&module) else {
                return Err(UnknownModule(module));
            };
            roots.extend(entry.imports.iter().cloned());
            seen.insert(module);
        }
        Ok(seen)
    }

    /// Whether these imports add nothing to the implicit `import Init`: it already has them all.
    pub(crate) fn within_init(&self, imports: &[Name]) -> bool {
        self.implicit_init
            .as_ref()
            .is_ok_and(|init| imports.iter().all(|module| init.closure.contains(module)))
    }

    /// Whether the checked-in census describes `module`.
    pub fn contains_module(&self, module: &Name) -> bool {
        self.modules.contains_key(module)
    }

    /// The `scoped` tokens `module` declares for `namespace`.
    pub fn scoped_tokens(&self, module: &Name, namespace: &Name) -> impl Iterator<Item = &str> {
        self.modules
            .get(module)
            .and_then(|entry| entry.scoped_tokens.get(namespace))
            .into_iter()
            .flatten()
            .map(String::as_str)
    }

    /// [`Self::tokens_for`] as a lexer table.
    pub fn table_for(&self, prelude: bool, imports: &[Name]) -> Result<TokenTable, UnknownModule> {
        self.tokens_for(prelude, imports)
            .map(TokenTable::from_tokens)
    }

    /// The table the module-header parser lexes against.
    pub fn header_table(&self) -> TokenTable {
        self.tokens.header_table()
    }
}

fn is_token(token: &str) -> bool {
    !token.is_empty() && !token.chars().any(|c| c.is_whitespace() || c.is_control())
}

/// The checked-in census, parsed once. It is a compile-time constant, so a parse failure is a
/// build defect (held by this module's tests), never a property of user input.
pub fn reference_census() -> &'static TokenCensus {
    static CENSUS: OnceLock<TokenCensus> = OnceLock::new();
    CENSUS.get_or_init(|| match TokenCensus::parse(GRAMMAR_CENSUS) {
        Ok(census) => census,
        Err(error) => {
            panic!("invariant: contracts/REFERENCE_GRAMMAR_CENSUS.txt is unusable: {error}")
        }
    })
}

fn implicit_init_tokens() -> BTreeSet<String> {
    match reference_census().tokens_for(false, &[]) {
        Ok(tokens) => tokens,
        Err(UnknownModule(module)) => panic!(
            "invariant: the grammar census lacks the implicit import {}",
            module.to_display_string()
        ),
    }
}

/// The table of an ordinary file — no `prelude`, so exactly the implicit `import Init`.
/// Production lexes every body and scope command against it. See the module docs for what
/// this is not.
pub fn implicit_init_table() -> &'static TokenTable {
    static TABLE: OnceLock<TokenTable> = OnceLock::new();
    TABLE.get_or_init(|| TokenTable::from_tokens(implicit_init_tokens()))
}

/// The table declaration bodies are lexed against: exactly [`implicit_init_table`], with every
/// keyword reserved. A name of its own so `tests/reference_grammar_census.rs` holds the
/// production lexer itself to the census.
pub fn production_table() -> &'static TokenTable {
    implicit_init_table()
}

/// The module-header table: builtin tokens plus the header parser's own.
pub fn header_table() -> &'static TokenTable {
    static TABLE: OnceLock<TokenTable> = OnceLock::new();
    TABLE.get_or_init(|| match TokenRows::of(GRAMMAR_CENSUS) {
        Ok(rows) => rows.header_table(),
        Err(error) => {
            panic!("invariant: contracts/REFERENCE_GRAMMAR_CENSUS.txt is unusable: {error}")
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::name::LeafView;

    fn parse_modules(rows: &str, count: usize) -> Result<TokenCensus, CensusError> {
        let mut text = format!(
            "schema\t{SCHEMA}\n{rows}\ncount\tinit-std-modules\t{count}\n\
             count\tbuiltin-tokens\t{MIN_BUILTIN_TOKENS}\ncount\theader-only-tokens\t0\n"
        );
        for index in 0..MIN_BUILTIN_TOKENS {
            text.push_str(&format!("builtin-token\tt{index}\tintroducers=\n"));
        }
        TokenCensus::parse(&text)
    }

    #[test]
    fn the_header_is_read_from_its_own_rows_alone() {
        let rows = TokenRows::of(GRAMMAR_CENSUS).unwrap();
        assert_eq!(rows, reference_census().tokens);
        assert_eq!(*header_table(), reference_census().header_table());
        // They are held to what holds them in the whole census.
        let token = "header-token\tprelude";
        assert!(GRAMMAR_CENSUS.contains(token));
        for (changed, text) in [
            ("", GRAMMAR_CENSUS.replacen(token, "", 1)),
            (
                "twice",
                GRAMMAR_CENSUS.replacen(token, &[token, token].join("\n"), 1),
            ),
            (
                "no name",
                GRAMMAR_CENSUS.replacen(token, "header-token\t", 1),
            ),
            ("schema", GRAMMAR_CENSUS.replacen(SCHEMA, "another", 1)),
        ] {
            let error = TokenRows::of(&text).unwrap_err();
            assert_eq!(TokenCensus::parse(&text).unwrap_err(), error, "{changed}");
        }
        assert_eq!(TokenRows::of(""), Err(CensusError::Schema { found: None }));
    }

    #[test]
    fn forward_imports_keep_duplicate_edges_and_earlier_token_rows() {
        let census = parse_modules(
            "module\tInit\timports=A.B  Z A.B\n\
             module-tokens\tA.B\tglobal\tfoo\n\
             module\tZ\timports=\n\
             module\tA.B\timports=",
            3,
        )
        .unwrap();
        let ab = Name::from_components(["A", "B"]);
        let imports = &census.modules[&Name::from_components(["Init"])].imports;
        assert_eq!(imports, &[ab.clone(), Name::from_components(["Z"]), ab]);
        assert!(census.tokens_for(false, &[]).unwrap().contains("foo"));
        assert!(!census.knows_module(&Name::from_components(["A.B"])));
    }

    #[test]
    fn every_census_edge_shares_the_declared_name_without_reordering() {
        let modules = &reference_census().modules;
        let mut checked = 0;
        for row in GRAMMAR_CENSUS
            .lines()
            .filter_map(|s| s.strip_prefix("module\t"))
        {
            let (module, imports) = row.split_once("\timports=").unwrap();
            let module = Name::from_components(module.split('.'));
            let expected: Vec<_> = imports
                .split(' ')
                .filter(|s| !s.is_empty())
                .map(|s| Name::from_components(s.split('.')))
                .collect();
            assert_eq!(modules[&module].imports, expected);
            for import in &modules[&module].imports {
                let (target, _) = modules.get_key_value(import).unwrap();
                let (LeafView::Str(edge), LeafView::Str(decl)) =
                    (import.leaf_view(), target.leaf_view())
                else {
                    panic!("expected string module names");
                };
                assert!(std::ptr::eq(edge, decl));
                checked += 1;
            }
        }
        assert!(checked > 0);
    }

    #[test]
    fn module_errors_keep_row_and_structural_name_precedence() {
        assert_eq!(
            parse_modules("module\tA\timports=\nmodule\tA\timports=Bad..Name", 1),
            Err(CensusError::Malformed {
                line: 3,
                reason: "import name"
            })
        );
        assert_eq!(
            parse_modules("module\tA\timports=\nmodule\tA\timports=Missing", 1),
            Err(CensusError::Duplicate {
                line: 3,
                what: "module A".into()
            })
        );
        let open = "module\tA.B\timports=Missing\nmodule\tZ\timports=First Second";
        // Name compares the shorter component chain first, unlike text order.
        assert_eq!(
            parse_modules(open, 2),
            Err(CensusError::OpenClosure {
                module: "Z".into(),
                import: "First".into()
            })
        );
        assert_eq!(
            parse_modules(&format!("{open}\nmodule-tokens\tOrphan\tglobal\tfoo"), 2),
            Err(CensusError::OpenClosure {
                module: "Orphan".into(),
                import: "<no module row>".into()
            })
        );
    }
}
