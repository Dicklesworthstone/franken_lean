//! Native `package`, path/Git `require`, `lean_lib` and `lean_exe` configuration.
//!
//! Lake's commands elaborate field terms at their declared types, then its loader evaluates
//! the resulting configurations (`Lake/DSL/DeclUtil.lean`, `Lake/Load/Lean/Eval.lean`). This
//! adapter implements that order for supported target fields. It never executes Lake's
//! upstream elaborator, interprets an expression as a Rust string, or invents a FilePath type.
//! The field declarations and the user's definitions are admitted together against the real
//! `Init.System.FilePath` import world. Only selected field values then enter Golem.
use super::*;
use fln_lake::{LakeConfigFormat, LakeTarget};
use fln_parse::command_scope::{self, ScopeCommand};
use fln_parse::extensions::{FileGrammar, with_grammar};
use fln_syntax::literal::{LiteralKind, decode_string};
use fln_syntax::run::{Event, lex_run};
use fln_syntax::source::SourceText;
use fln_syntax::token::{LexedToken, TokenKind, TokenTable};
use fln_syntax::view::SourceView;

const MAX_CONFIG_BYTES: usize = 64 * 1024;
const MAX_CONFIG_COMMANDS: usize = 1024;
const LAKE_COMMANDS: [&str; 10] = [
    "package",
    "lean_lib",
    "lean_exe",
    "require",
    "script",
    "target",
    "post_update",
    "extern_lib",
    "input_file",
    "input_dir",
];

#[derive(Debug, Clone, Copy)]
enum ConfigSlot {
    Source,
    Build,
    TestDriver,
    TestDriverArgs,
    LintDriver,
    LintDriverArgs,
    DependencyPath(usize),
    DependencyUrl(usize),
    DependencyRevision(usize),
    DependencySubdir(usize),
    TargetSource(usize),
    LibraryRoots(usize),
    ExecutableRoot(usize),
}

#[derive(Debug)]
struct ConfigField {
    slot: ConfigSlot,
    declaration: String,
    label: String,
}

#[derive(Debug)]
struct ParsedConfig {
    config: LakeConfig,
    /// Ordinary source and generated, *typed* field definitions, in source order.
    program: String,
    fields: Vec<ConfigField>,
    /// `require` itself declares these names in the pin's configuration world.
    requirement_names: Vec<Name>,
    tagged_test_driver: Option<String>,
    tagged_lint_driver: Option<String>,
}

pub(super) struct LoadedConfig {
    pub(super) config: LakeConfig,
    pub(super) imports: ImportPostureReport,
    /// The exact input captured before checking and evaluating the configuration.
    pub(super) source: Vec<u8>,
}

struct Tokens {
    view: SourceView,
    tokens: Vec<LexedToken>,
}

impl Tokens {
    fn read(source: &[u8], table: &TokenTable) -> Result<Self, Failure> {
        let original = SourceText::from_utf8(source)
            .map_err(|error| Failure::input(format!("lakefile.lean: {error:?}")))?;
        let view = SourceView::of(&original);
        let run = lex_run(view.normalized(), table);
        if let Some((message, at)) = run.diagnostics().first() {
            return Err(Failure::input(format!(
                "lakefile.lean: byte {}: {message}",
                view.to_original(*at).0
            )));
        }
        Ok(Self {
            view,
            tokens: run
                .events
                .into_iter()
                .filter_map(|event| match event {
                    Event::Token(token) => Some(token),
                    _ => None,
                })
                .collect(),
        })
    }

    fn symbol(&self, at: usize, spelling: &str) -> bool {
        matches!(self.tokens.get(at).map(|token| &token.kind),
            Some(TokenKind::Symbol(symbol)) if symbol == spelling)
    }

    fn spelling(&self, at: usize) -> Option<&str> {
        self.tokens
            .get(at)
            .and_then(|token| self.view.normalized().span_str(token.extent))
    }

    fn offset(&self, at: usize) -> usize {
        self.tokens.get(at).map_or_else(
            || self.view.reconstruct_original().len(),
            |token| self.view.to_original(token.extent.start()).0,
        )
    }

    fn column(&self, at: usize) -> usize {
        let position = self.tokens[at].extent.start();
        let text = self.view.normalized();
        position.0
            - text
                .line_start(text.line_of(position))
                .expect("token line")
                .0
    }

    fn new_line(&self, at: usize) -> bool {
        at == 0
            || self
                .view
                .normalized()
                .line_of(self.tokens[at].extent.start())
                > self
                    .view
                    .normalized()
                    .line_of(self.tokens[at - 1].extent.end())
    }

    /// Locate the declaration after its doc comment and attributes. Only the Lake handler
    /// inspects the attributes; an ordinary Lean declaration keeps its original bytes.
    fn head(&self) -> Result<(usize, Vec<std::ops::Range<usize>>), Failure> {
        let mut at = usize::from(self.symbol(0, "/--"));
        let mut attributes = Vec::new();
        while self.symbol(at, "@[") {
            let start = at + 1;
            let mut depth = 1usize;
            at += 1;
            while at < self.tokens.len() && depth != 0 {
                if self.symbol(at, "[") || self.symbol(at, "@[") {
                    depth += 1;
                } else if self.symbol(at, "]") {
                    depth -= 1;
                }
                at += 1;
            }
            if depth != 0 {
                return Err(Failure::input(
                    "lakefile.lean: unclosed declaration attributes",
                ));
            }
            attributes.push(start..at - 1);
        }
        Ok((at, attributes))
    }

    fn name(&self, at: usize) -> Result<Name, Failure> {
        match self.tokens.get(at).map(|token| &token.kind) {
            Some(TokenKind::Ident(name)) if !name.is_anonymous() => Ok(name.clone()),
            Some(TokenKind::Literal(LiteralKind::Str)) => {
                let value = self.spelling(at).and_then(decode_string).ok_or_else(|| {
                    Failure::input("lakefile.lean: malformed package or target name")
                })?;
                if value.is_empty() {
                    return Err(Failure::input(
                        "lakefile.lean: an empty package or target name",
                    ));
                }
                // A string denotes one Name component, as expandIdentOrStrAsIdent does.
                Ok(Name::str(Name::anonymous(), value))
            }
            _ => Err(Failure::unsupported(
                "lakefile.lean: package and targets currently require an explicit name",
            )),
        }
    }
}

/// The pin's Git URL and revision grammar is term:max. Support literal/name
/// operands and parenthesized expressions without splitting a nested term at
/// an @ or / token. More elaborate leading forms remain explicit refusals.
fn git_operand_end(tokens: &Tokens, start: usize) -> Result<usize, Failure> {
    match tokens.tokens.get(start).map(|token| &token.kind) {
        Some(TokenKind::Ident(_) | TokenKind::Literal(LiteralKind::Str)) => Ok(start + 1),
        _ if tokens.symbol(start, "(") => {
            let mut depth = 0usize;
            for at in start..tokens.tokens.len() {
                if tokens.symbol(at, "(") {
                    depth += 1;
                } else if tokens.symbol(at, ")") {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(at + 1);
                    }
                }
            }
            Err(Failure::input(
                "lakefile.lean: unclosed parenthesized Git requirement operand",
            ))
        }
        _ => Err(Failure::unsupported(
            "lakefile.lean: Git URL and revision operands require a String literal, a name or a parenthesized term",
        )),
    }
}

/// Register just the command introducers with the existing command partitioner. The field
/// syntax below is the native handler; these descriptions confer no declaration authority and
/// supply no replacement Lake definitions. Unknown Lake commands get their own refusal rather
/// than being swallowed into the preceding field's expression.
fn grammar() -> Result<FileGrammar, Failure> {
    let mut grammar = FileGrammar::new(false, &[], Some(Name::from_components(["lakefile"])))
        .map_err(|error| Failure::new("internal-fault", format!("Init grammar: {error:?}")))?
        .own_syntax_only();
    for command in LAKE_COMMANDS {
        let source = format!("syntax (name := Lake.DSL.{command}) \"{command} \" ident : command");
        let parsed = fln_parse::parse_source_command(source.as_bytes())
            .map_err(|error| Failure::new("internal-fault", error.to_string()))?;
        grammar
            .declare(parsed.syntax())
            .map_err(|error| Failure::new("internal-fault", error))?;
    }
    Ok(grammar)
}

fn fresh_name(source: &str, next: &mut usize) -> String {
    loop {
        let name = format!("_fln_lake_path_{}", *next);
        *next += 1;
        if !source.contains(&name) {
            return name;
        }
    }
}

/// The supported Lake commands are top-level declarations. A leading structural
/// `_root_` escapes the namespace when the pin elaborates their binding, but is
/// retained in `Dependency.name` by Require.lean's separate quotation. A string
/// name such as "_root_.foo" has one component and must not be split here.
fn declaration_identity(name: &Name) -> Result<Name, Failure> {
    let mut cursor = name.clone();
    let mut suffix = Vec::new();
    while !cursor.parent().is_anonymous() {
        suffix.push(cursor.clone());
        cursor = cursor.parent();
    }
    if cursor != Name::from_components(["_root_"]) {
        return Ok(name.clone());
    }
    if suffix.is_empty() {
        return Err(Failure::input(
            "lakefile.lean: `_root_` alone is not a declaration name",
        ));
    }
    let mut result = Name::anonymous();
    for component in suffix.iter().rev() {
        result = match component.leaf_view() {
            fln_core::name::LeafView::Str(value) => Name::str(result, value),
            fln_core::name::LeafView::Num(value) if component.component_overflowed() => {
                Name::num_overflowing(result, value)
            }
            fln_core::name::LeafView::Num(value) => Name::num(result, value),
            fln_core::name::LeafView::Anonymous => unreachable!("suffix contains named components"),
        };
    }
    Ok(result)
}

/// Lake's supported `where` fields, retaining each expression's original bytes. Delimiters
/// and the field layout protect nested expressions; comments and literals are lexer events.
/// Same-line field separators and trailing where-declarations remain explicit unsupported
/// forms. They are never approximated by splitting a Lean term at an arbitrary semicolon.
fn fields<'a>(
    source: &'a [u8],
    tokens: &Tokens,
    at: usize,
    declaration_column: usize,
) -> Result<Vec<(String, &'a [u8])>, Failure> {
    if at == tokens.tokens.len() {
        return Ok(Vec::new());
    }
    if tokens.symbol(at, "{") && tokens.symbol(at + 1, "}") && at + 2 == tokens.tokens.len() {
        return Ok(Vec::new());
    }
    if !tokens.symbol(at, "where") {
        return Err(Failure::unsupported(
            "lakefile.lean: supported configuration bodies use layout `where` fields",
        ));
    }
    let mut at = at + 1;
    let mut result = Vec::new();
    let mut seen = BTreeSet::new();
    while at < tokens.tokens.len() {
        let field_column = tokens.column(at);
        if field_column <= declaration_column {
            return Err(Failure::input(
                "lakefile.lean: configuration fields must be indented",
            ));
        }
        let Some(TokenKind::Ident(field)) = tokens.tokens.get(at).map(|token| &token.kind) else {
            return Err(Failure::input(
                "lakefile.lean: expected a configuration field",
            ));
        };
        let field = field.to_display_string();
        if !seen.insert(field.clone()) {
            return Err(Failure::unsupported(format!(
                "lakefile.lean: repeated configuration field `{field}` is not supported"
            )));
        }
        if !tokens.symbol(at + 1, ":=") || at + 2 == tokens.tokens.len() {
            return Err(Failure::input(format!(
                "lakefile.lean: field `{field}` needs `:=` and a Lean expression"
            )));
        }
        let start = tokens.offset(at + 2);
        at += 2;
        let mut depth = 0usize;
        while at < tokens.tokens.len() {
            if depth == 0 && tokens.new_line(at) && tokens.column(at) <= field_column {
                if tokens.column(at) != field_column
                    || !matches!(tokens.tokens[at].kind, TokenKind::Ident(_))
                    || !tokens.symbol(at + 1, ":=")
                {
                    return Err(Failure::unsupported(
                        "lakefile.lean: unsupported configuration field layout or trailing command",
                    ));
                }
                break;
            }
            if let TokenKind::Symbol(symbol) = &tokens.tokens[at].kind {
                match symbol.as_str() {
                    "(" | "[" | "{" | "#[" | "@[" => depth += 1,
                    ")" | "]" | "}" => {
                        depth = depth.checked_sub(1).ok_or_else(|| {
                            Failure::input("lakefile.lean: unmatched field-expression delimiter")
                        })?;
                    }
                    ";" if depth == 0
                        && matches!(
                            tokens.tokens.get(at + 1).map(|token| &token.kind),
                            Some(TokenKind::Ident(_))
                        )
                        && tokens.symbol(at + 2, ":=") =>
                    {
                        return Err(Failure::unsupported(
                            "lakefile.lean: put configuration fields on separate indented lines",
                        ));
                    }
                    _ => {}
                }
            }
            at += 1;
        }
        if depth != 0 {
            return Err(Failure::input(
                "lakefile.lean: unclosed field-expression delimiter",
            ));
        }
        result.push((field, &source[start..tokens.offset(at)]));
    }
    Ok(result)
}

/// The build plan does not consume package versions, but accepting the field
/// still requires the default Lake.StdVer decoder to accept its value. Work on
/// the decimal digits directly: Lean's version components are unbounded Nats.
fn check_version_literal(expression: &[u8], table: &TokenTable) -> Result<(), Failure> {
    let tokens = Tokens::read(expression, table)?;
    let unsupported = || {
        Failure::unsupported("lakefile.lean: package version requires a plain v! string literal")
    };
    let [prefix, value] = tokens.tokens.as_slice() else {
        return Err(unsupported());
    };
    if tokens.spelling(0) != Some("v!")
        || prefix.extent.end() != value.extent.start()
        || !matches!(value.kind, TokenKind::Literal(LiteralKind::Str))
    {
        return Err(unsupported());
    }
    let literal = tokens.spelling(1).ok_or_else(unsupported)?;
    // The pin expands v! through an interpolated string. Never treat a
    // substitution (or an escape affecting its spelling) as literal text.
    if literal.contains(['{', '}', '\\']) {
        return Err(unsupported());
    }
    let version = decode_string(literal).ok_or_else(unsupported)?;
    let (core, suffix) = match version.split_once('-') {
        Some((core, suffix)) => (core, Some(suffix)),
        None => (version.as_str(), None),
    };
    let mut components = core.split('.');
    for part in ["major", "minor", "patch"] {
        let number = components.next().unwrap_or("");
        if number.is_empty() || !number.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(Failure::input(format!(
                "lakefile.lean: invalid {part} component in package version `{version}`"
            )));
        }
    }
    if components.next().is_some()
        || suffix.is_some_and(|text| text.is_empty() || text.contains([' ', '\t', '\r', '\n']))
    {
        return Err(Failure::input(format!(
            "lakefile.lean: invalid package version `{version}`"
        )));
    }
    Ok(())
}

fn parse(source: &[u8]) -> Result<ParsedConfig, Failure> {
    if source.len() > MAX_CONFIG_BYTES {
        return Err(Failure::new("resource", "lakefile.lean exceeds 64 KiB"));
    }
    let original =
        std::str::from_utf8(source).map_err(|_| Failure::input("lakefile.lean is not UTF-8"))?;
    let header =
        parse_source_header(source).map_err(|error| Failure::parse(error.to_string(), &error))?;
    if header.prelude || header.module_system || header.imports != [Name::from_components(["Lake"])]
    {
        return Err(Failure::unsupported(
            "lakefile.lean: this configuration slice requires the ordinary `import Lake` header only",
        ));
    }
    fln::source_check::modules::validate_source_header(
        &Name::from_components(["lakefile"]),
        &header,
    )
    .map_err(|error| {
        let (class, authority, _) = error.disposition();
        Failure {
            class,
            detail: format!("lakefile.lean: {error}"),
            authority,
        }
    })?;
    let mut grammar = grammar()?;
    let commands = with_grammar(&grammar.grammar(), || {
        command_scope::partition(&source[header.body_start.0..])
    })
    .map_err(|error| Failure::input(format!("lakefile.lean: {error}")))?;
    let links = with_grammar(&grammar.grammar(), || {
        command_scope::refused_documentation_links(&source[header.body_start.0..])
    });
    if let Some((at, message)) = links.first() {
        let at = header.body_start.0 + at.0;
        return Err(Failure::input(format!(
            "lakefile.lean: byte {at}: {message}"
        )));
    }
    if commands.len() > MAX_CONFIG_COMMANDS {
        return Err(Failure::new(
            "resource",
            "lakefile.lean exceeds 1024 commands",
        ));
    }
    let mut parsed = ParsedConfig {
        config: LakeConfig {
            name: String::new(),
            default_targets: Vec::new(),
            test_driver: String::new(),
            test_driver_args: Vec::new(),
            lint_driver: String::new(),
            lint_driver_args: Vec::new(),
            lean_toolchain: None,
            src_dir: PathBuf::from("."),
            build_dir: PathBuf::from(".lake/build"),
            requires: Vec::new(),
            targets: Vec::new(),
            format: LakeConfigFormat::Lean,
        },
        program: String::new(),
        fields: Vec::new(),
        requirement_names: Vec::new(),
        tagged_test_driver: None,
        tagged_lint_driver: None,
    };
    let mut scope_depth = 0usize;
    let mut lake_open = false;
    let mut dsl_open = false;
    let mut next = 0;
    // Package.lean emits these two unhygienic declarations regardless of the
    // package's public name. Its `pkgConfig` definition is hygienic and does not
    // reserve the user's ordinary `pkgConfig` identifier.
    let mut declaration_names = BTreeSet::from([
        Name::from_components(["_package"]),
        Name::from_components(["_package", "name"]),
    ]);
    for (_, command) in commands {
        let active = grammar.grammar();
        let tokens = Tokens::read(command, active.table())?;
        let (head, attributes) = tokens.head()?;
        let keyword = tokens.spelling(head).unwrap_or("");
        if LAKE_COMMANDS.contains(&keyword) {
            if !matches!(keyword, "package" | "require" | "lean_lib" | "lean_exe") {
                return Err(Failure::unsupported(format!(
                    "lakefile.lean: `{keyword}` configuration is not implemented"
                )));
            }
            if !dsl_open || scope_depth != 0 {
                return Err(Failure::unsupported(
                    "lakefile.lean: package, requirements and targets must be at top level after `open Lake DSL`",
                ));
            }
            let mut default_target = false;
            let mut test_driver = false;
            let mut lint_driver = false;
            for attribute in attributes {
                if !matches!(keyword, "lean_lib" | "lean_exe") {
                    return Err(Failure::unsupported(
                        "lakefile.lean: only @[default_target], @[test_driver] and @[lint_driver] on lean_lib and lean_exe are supported",
                    ));
                }
                if attribute.is_empty() || attribute.len() % 2 == 0 {
                    return Err(Failure::unsupported(
                        "lakefile.lean: unsupported target attribute syntax",
                    ));
                }
                for (index, at) in attribute.enumerate() {
                    match (index % 2, tokens.spelling(at)) {
                        (0, Some("default_target")) => default_target = true,
                        (0, Some("test_driver")) => test_driver = true,
                        (0, Some("lint_driver")) => lint_driver = true,
                        (1, Some(",")) => {}
                        _ => {
                            return Err(Failure::unsupported(
                                "lakefile.lean: only default_target, test_driver and lint_driver target attributes are supported",
                            ));
                        }
                    }
                }
            }
            let declaration_name = tokens.name(head + 1)?;
            // This is a package/target identity, not a diagnostic display. The
            // unescaped display would merge the string "a.b" with identifier
            // a.b before the dependency resolver ever sees either name.
            let declaration = fln_core::name::identifier::to_identifier_string(
                &declaration_name,
                MAX_CONFIG_BYTES,
            )
            .map_err(|error| match error {
                fln_core::name::identifier::NameRenderError::ByteBudgetExceeded { .. } => {
                    Failure::new(
                        "resource",
                        "lakefile.lean: configuration name exceeds 64 KiB",
                    )
                }
                fln_core::name::identifier::NameRenderError::OverflowedComponent => {
                    Failure::unsupported(
                        "lakefile.lean: configuration name has an overflowing numeric component",
                    )
                }
            })?;
            if keyword == "require" {
                match tokens.spelling(head + 2) {
                    Some("/") => {
                        return Err(Failure::unsupported(
                            "lakefile.lean: scoped dependency requirements are not implemented",
                        ));
                    }
                    Some("@") => {
                        return Err(Failure::unsupported(
                            "lakefile.lean: dependency version requirements are not implemented",
                        ));
                    }
                    Some("from") => {}
                    _ => {
                        return Err(Failure::unsupported(
                            "lakefile.lean: requirements need an explicit `from` source; registry dependencies are not implemented",
                        ));
                    }
                }
                if head + 3 == tokens.tokens.len() {
                    return Err(Failure::input(
                        "lakefile.lean: a local requirement needs a FilePath expression after `from`",
                    ));
                }
                let identity = declaration_identity(&declaration_name)?;
                if !declaration_names.insert(identity.clone()) {
                    return Err(Failure::input(format!(
                        "lakefile.lean: configuration declaration `{declaration}` is already declared"
                    )));
                }
                if tokens.spelling(head + 3) == Some("git") {
                    let index = parsed.config.requires.len();
                    let mut at = head + 4;
                    let end = git_operand_end(&tokens, at)?;
                    let mut operands = vec![(ConfigSlot::DependencyUrl(index), at, end, "url")];
                    at = end;
                    if tokens.symbol(at, "@") {
                        let start = at + 1;
                        let end = git_operand_end(&tokens, start)?;
                        operands.push((ConfigSlot::DependencyRevision(index), start, end, "rev"));
                        at = end;
                    }
                    if tokens.symbol(at, "/") {
                        let start = at + 1;
                        if start == tokens.tokens.len() {
                            return Err(Failure::input(
                                "lakefile.lean: Git subDir requires a FilePath expression",
                            ));
                        }
                        operands.push((
                            ConfigSlot::DependencySubdir(index),
                            start,
                            tokens.tokens.len(),
                            "subDir",
                        ));
                        at = tokens.tokens.len();
                    }
                    if at != tokens.tokens.len() {
                        return Err(Failure::unsupported(
                            "lakefile.lean: unsupported Git requirement suffix or dependency options",
                        ));
                    }
                    parsed.requirement_names.push(identity);
                    parsed.config.requires.push(fln_lake::LakeRequire {
                        name: declaration.clone(),
                        path: None,
                        url: None,
                        rev: None,
                        subdir: None,
                    });
                    for (slot, start, end, label) in operands {
                        let generated = fresh_name(original, &mut next);
                        let expression =
                            std::str::from_utf8(&command[tokens.offset(start)..tokens.offset(end)])
                                .map_err(|_| {
                                    Failure::input("lakefile.lean: expression is not UTF-8")
                                })?;
                        let type_ = match slot {
                            ConfigSlot::DependencySubdir(_) => "_root_.System.FilePath",
                            _ => "_root_.String",
                        };
                        let definition =
                            format!("\ndef {generated} : {type_} := (\n{expression}\n)\n");
                        // A subdirectory is a full term and may itself contain
                        // 'with' (e.g. match). A trailing dependency options
                        // clause cannot become part of its checked expression.
                        if tokens.tokens[start..end]
                            .iter()
                            .enumerate()
                            .any(|(offset, _)| tokens.spelling(start + offset) == Some("with"))
                            && with_grammar(&active, || {
                                fln_parse::parse_source_command(definition.as_bytes())
                            })
                            .is_err()
                        {
                            return Err(Failure::unsupported(
                                "lakefile.lean: dependency `with` options are not implemented",
                            ));
                        }
                        parsed.program.push_str(&definition);
                        parsed.fields.push(ConfigField {
                            slot,
                            declaration: generated,
                            label: format!("require {declaration}.{label}"),
                        });
                    }
                    continue;
                }
                let generated = fresh_name(original, &mut next);
                let expression_start = tokens.offset(head + 3);
                let expression = std::str::from_utf8(&command[expression_start..])
                    .map_err(|_| Failure::input("lakefile.lean: expression is not UTF-8"))?;
                let definition =
                    format!("\ndef {generated} : _root_.System.FilePath := (\n{expression}\n)\n");
                // `with` may belong to a real term (for example a match), so
                // never split an expression on the keyword alone. A complete
                // term followed by `with` is the unimplemented options clause.
                if tokens.tokens[head + 3..]
                    .iter()
                    .enumerate()
                    .any(|(at, _)| tokens.spelling(head + 3 + at) == Some("with"))
                    && with_grammar(&active, || {
                        fln_parse::parse_source_command(definition.as_bytes())
                    })
                    .is_err()
                {
                    let mut parsed_bytes = definition.len();
                    for at in head + 3..tokens.tokens.len() {
                        if tokens.spelling(at) != Some("with") {
                            continue;
                        }
                        let prefix =
                            std::str::from_utf8(&command[expression_start..tokens.offset(at)])
                                .map_err(|_| {
                                    Failure::input("lakefile.lean: expression is not UTF-8")
                                })?;
                        let prefix =
                            format!("def {generated} : _root_.System.FilePath := (\n{prefix}\n)");
                        parsed_bytes = parsed_bytes
                            .checked_add(prefix.len())
                            .filter(|bytes| *bytes <= 4 * MAX_CONFIG_BYTES)
                            .ok_or_else(|| {
                                Failure::new(
                                    "resource",
                                    "lakefile.lean: requirement syntax exceeds the bounded options-clause parsing budget",
                                )
                            })?;
                        if with_grammar(&active, || {
                            fln_parse::parse_source_command(prefix.as_bytes())
                        })
                        .is_ok()
                        {
                            return Err(Failure::unsupported(
                                "lakefile.lean: dependency `with` options are not implemented",
                            ));
                        }
                    }
                }
                let index = parsed.config.requires.len();
                parsed.requirement_names.push(identity);
                parsed.config.requires.push(fln_lake::LakeRequire {
                    name: declaration.clone(),
                    path: None,
                    url: None,
                    rev: None,
                    subdir: None,
                });
                parsed.program.push_str(&definition);
                parsed.fields.push(ConfigField {
                    slot: ConfigSlot::DependencyPath(index),
                    declaration: generated,
                    label: format!("require {declaration}.path"),
                });
                continue;
            }
            let target = if keyword == "package" {
                if !parsed.config.name.is_empty() {
                    return Err(Failure::input(
                        "lakefile.lean: multiple package declarations",
                    ));
                }
                parsed.config.name = declaration.clone();
                None
            } else {
                if parsed.config.name.is_empty() {
                    return Err(Failure::input(format!(
                        "lakefile.lean: {keyword} precedes package"
                    )));
                }
                if !declaration_names.insert(declaration_identity(&declaration_name)?) {
                    return Err(Failure::input(format!(
                        "lakefile.lean: target `{declaration}` is already declared"
                    )));
                }
                if parsed.config.targets.len() >= MAX_MODULES {
                    return Err(Failure::new(
                        "resource",
                        "lakefile.lean exceeds 256 targets",
                    ));
                }
                let index = parsed.config.targets.len();
                parsed.config.targets.push(LakeTarget {
                    name: declaration.clone(),
                    kind: if keyword == "lean_exe" {
                        TargetKind::Executable
                    } else {
                        TargetKind::Library
                    },
                    roots: vec![declaration.clone()],
                    globs: None,
                    src_dir: None,
                });
                if default_target {
                    parsed.config.default_targets.push(declaration.clone());
                }
                for (tagged, selected, label) in [
                    (&mut parsed.tagged_test_driver, test_driver, "test"),
                    (&mut parsed.tagged_lint_driver, lint_driver, "lint"),
                ] {
                    if selected && tagged.replace(declaration.clone()).is_some() {
                        return Err(Failure::input(format!(
                            "lakefile.lean: only one target can be tagged @[{label}_driver]",
                        )));
                    }
                }
                Some(index)
            };
            let declaration_column = tokens.column(0).min(tokens.column(head));
            let default_version_decoder = parsed.program.trim().is_empty();
            let fields = fields(command, &tokens, head + 2, declaration_column)?;
            if target.is_some() {
                // Only the implicit module root inherits the target's name. An explicit
                // root (or roots) is checked as a Lean.Name at configuration evaluation.
                let root_field = if keyword == "lean_exe" {
                    "root"
                } else {
                    "roots"
                };
                if !fields.iter().any(|(field, _)| field == root_field) {
                    name(&declaration)?;
                }
            }
            for (field, expression) in fields {
                if target.is_none() && field == "version" {
                    if !default_version_decoder {
                        return Err(Failure::unsupported(
                            "lakefile.lean: version after user declarations requires checked DecodeVersion resolution",
                        ));
                    }
                    check_version_literal(expression, active.table())?;
                    continue;
                }
                let slot = match (target, field.as_str()) {
                    (None, "srcDir") => ConfigSlot::Source,
                    (None, "buildDir") => ConfigSlot::Build,
                    (None, "testDriver") => ConfigSlot::TestDriver,
                    (None, "testDriverArgs") => ConfigSlot::TestDriverArgs,
                    (None, "lintDriver") => ConfigSlot::LintDriver,
                    (None, "lintDriverArgs") => ConfigSlot::LintDriverArgs,
                    (Some(index), "srcDir") => ConfigSlot::TargetSource(index),
                    (Some(index), "roots") if keyword == "lean_lib" => {
                        ConfigSlot::LibraryRoots(index)
                    }
                    (Some(index), "root") if keyword == "lean_exe" => {
                        ConfigSlot::ExecutableRoot(index)
                    }
                    _ => {
                        return Err(Failure::unsupported(format!(
                            "lakefile.lean: `{keyword}` field `{field}` is not implemented"
                        )));
                    }
                };
                let generated = fresh_name(original, &mut next);
                let expression = std::str::from_utf8(expression)
                    .map_err(|_| Failure::input("lakefile.lean: expression is not UTF-8"))?;
                let type_ = match slot {
                    ConfigSlot::LibraryRoots(_) => "_root_.Array _root_.Lean.Name",
                    ConfigSlot::ExecutableRoot(_) => "_root_.Lean.Name",
                    ConfigSlot::TestDriver | ConfigSlot::LintDriver => "_root_.String",
                    ConfigSlot::TestDriverArgs | ConfigSlot::LintDriverArgs => {
                        "_root_.Array _root_.String"
                    }
                    _ => "_root_.System.FilePath",
                };
                parsed.program.push_str(&format!(
                    "\ndef {generated} : {type_} := (\n{expression}\n)\n"
                ));
                parsed.fields.push(ConfigField {
                    slot,
                    declaration: generated,
                    label: format!("{keyword} {declaration}.{field}"),
                });
            }
            continue;
        }
        if let Some(scope) = with_grammar(&active, || command_scope::parse(command))
            .map_err(|error| Failure::input(format!("lakefile.lean: {error}")))?
        {
            grammar.apply(&scope);
            match scope {
                ScopeCommand::Open(names) if scope_depth == 0 => {
                    let mut ordinary = Vec::new();
                    for name in names {
                        let text = name.to_display_string();
                        if text == "Lake" {
                            lake_open = true;
                        } else if text == "Lake.DSL" || (text == "DSL" && lake_open) {
                            dsl_open = true;
                        } else {
                            ordinary.push(text);
                        }
                    }
                    if !ordinary.is_empty() {
                        parsed
                            .program
                            .push_str(&format!("\nopen {}\n", ordinary.join(" ")));
                    }
                    continue;
                }
                ScopeCommand::OpenScoped(names)
                    if scope_depth == 0 && names == [Name::from_components(["Lake", "DSL"])] =>
                {
                    dsl_open = true;
                    continue;
                }
                ScopeCommand::Namespace(_)
                | ScopeCommand::Section(_)
                | ScopeCommand::SectionWithModifiers { .. } => scope_depth += 1,
                ScopeCommand::End(_) => {
                    scope_depth = scope_depth
                        .checked_sub(1)
                        .ok_or_else(|| Failure::input("lakefile.lean: unmatched end"))?;
                }
                _ => {}
            }
        } else if let Ok(parsed_command) =
            with_grammar(&active, || fln_parse::parse_source_command(command))
        {
            // Follow only native parser/scoping state here, so a later field may contain
            // the file's notation tokens. The engine replays and checks the original
            // declarations; successful lexical registration grants no logical authority.
            grammar
                .declare(parsed_command.syntax())
                .map_err(|feature| Failure::unsupported(format!("lakefile.lean: {feature}")))?;
        }
        parsed.program.push('\n');
        parsed.program.push_str(
            std::str::from_utf8(command)
                .map_err(|_| Failure::input("lakefile.lean: command is not UTF-8"))?,
        );
        parsed.program.push('\n');
    }
    if parsed.config.name.is_empty() {
        return Err(Failure::input("lakefile.lean: missing package declaration"));
    }
    if scope_depth != 0 {
        return Err(Failure::input(
            "lakefile.lean: unclosed namespace or section",
        ));
    }
    Ok(parsed)
}

fn complete<T>(outcome: Outcome<T>, phase: &str) -> Result<T, Failure> {
    match outcome {
        Outcome::Complete(value) => Ok(value),
        Outcome::Inconclusive(reason) => Err(Failure::new(
            "inconclusive",
            format!("lakefile.lean: {phase}: {reason:?}"),
        )),
        Outcome::InternalFault(fault) => Err(Failure::new(
            "internal-fault",
            format!("lakefile.lean: {phase}: {fault:?}"),
        )),
    }
}

/// Read the checked `Array Lean.Name` result without executing `Name.toString` or
/// flattening distinct names into the same path. This is a typed value observer,
/// not an ABI pointer decoder or an alternative declaration-admission path.
fn module_roots(exit: &fln::VmExit, label: &str) -> Result<Vec<String>, Failure> {
    let malformed = || {
        Failure::new(
            "internal-fault",
            format!("lakefile.lean: {label} did not return its checked Array Lean.Name"),
        )
    };
    let fln::VmExit::Returned(returned) = exit else {
        return Err(Failure::new(
            "execution",
            format!("lakefile.lean: {label} did not return: {exit:?}"),
        ));
    };
    let (count, _) = returned.value.try_array_view().ok_or_else(malformed)?;
    if count > MAX_MODULES {
        return Err(Failure::new(
            "resource",
            format!("lakefile.lean: {label} exceeds 256 module roots"),
        ));
    }
    let mut roots = Vec::with_capacity(count);
    let mut bytes = 0usize;
    for index in 0..count {
        let numeric = || {
            Failure::unsupported(format!(
                "lakefile.lean: {label} has a numeric module-name component"
            ))
        };
        let too_long = || {
            Failure::new(
                "resource",
                format!("lakefile.lean: {label} module-root text exceeds 64 KiB"),
            )
        };
        let limits = fln::source_format::Limits {
            max_nodes: 128,
            max_text_bytes: MAX_CONFIG_BYTES,
            ..Default::default()
        };
        // The fallible header view above established this array bound.
        let name = fln::source_format::decode_name(&returned.value.array_child(index), limits)
            .map_err(|error| match error {
                fln::source_format::Error::Limit {
                    resource: "nodes", ..
                } => Failure::new(
                    "resource",
                    format!("lakefile.lean: {label} has a module name exceeding 128 components"),
                ),
                fln::source_format::Error::Limit { .. } => too_long(),
                fln::source_format::Error::IntegerRange => numeric(),
                _ => malformed(),
            })?;
        let mut components = Vec::new();
        let mut rest = &name;
        while let Some(prefix) = rest.parent_ref() {
            let fln::LeafView::Str(value) = rest.leaf_view() else {
                return Err(numeric());
            };
            bytes = bytes
                .checked_add(value.len())
                .and_then(|bytes| bytes.checked_add(1))
                .filter(|bytes| *bytes <= MAX_CONFIG_BYTES)
                .ok_or_else(too_long)?;
            // In particular, a single quoted component `«A.B»` is not A.B.
            // Check before joining, so dots and path separators cannot alias.
            if value.is_empty()
                || !value
                    .chars()
                    .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
            {
                return Err(Failure::unsupported(format!(
                    "lakefile.lean: {label} requires unsupported quoted or special module-name components"
                )));
            }
            components.push(value.to_owned());
            rest = prefix;
        }
        if components.is_empty() {
            return Err(Failure::unsupported(format!(
                "lakefile.lean: {label} contains an anonymous module root"
            )));
        }
        components.reverse();
        roots.push(components.join("."));
    }
    Ok(roots)
}

/// Observe the checked Array String result; never parse source terms as text
/// or flatten an argument list through a shell command line.
fn driver_arguments(exit: &fln::VmExit, label: &str) -> Result<Vec<String>, Failure> {
    let malformed = || {
        Failure::new(
            "internal-fault",
            format!("lakefile.lean: {label} did not return its checked Array String"),
        )
    };
    let fln::VmExit::Returned(returned) = exit else {
        return Err(Failure::new(
            "execution",
            format!("lakefile.lean: {label} did not return: {exit:?}"),
        ));
    };
    let (count, _) = returned.value.try_array_view().ok_or_else(malformed)?;
    let too_large = || {
        Failure::new(
            "resource",
            format!("lakefile.lean: {label} arguments exceed 64 KiB"),
        )
    };
    if count > MAX_CONFIG_BYTES {
        return Err(too_large());
    }
    let mut arguments = Vec::with_capacity(count);
    let mut bytes = count;
    for index in 0..count {
        let value = returned.value.array_child(index);
        let (_, _, _, buffer) = value.try_borrow_string_view().ok_or_else(malformed)?;
        let text = buffer.strip_suffix(&[0]).ok_or_else(malformed)?;
        bytes = bytes
            .checked_add(text.len())
            .filter(|bytes| *bytes <= MAX_CONFIG_BYTES)
            .ok_or_else(too_large)?;
        arguments.push(
            std::str::from_utf8(text)
                .map_err(|_| malformed())?
                .to_owned(),
        );
    }
    Ok(arguments)
}

fn evaluate(
    mut parsed: ParsedConfig,
    engine: fln::Engine,
    limits: fln::EngineExecutionLimits,
) -> Result<LakeConfig, Failure> {
    let options = fln::KVMap::new();
    let checked = engine
        .check_source_files(
            &[parsed.program.as_bytes()],
            &options,
            fln::SourceCheckLimits::new(limits.admission()),
        )
        .map_err(|error| {
            let (class, authority, _) = error.disposition();
            Failure {
                class,
                detail: format!("lakefile.lean: {error}"),
                authority,
            }
        })?;
    let checked = complete(checked, "checking configuration")?;
    for name in &parsed.requirement_names {
        // The adapter lowers a requirement's source operands, not Lake's
        // Dependency structure. Keep the original declaration's collision
        // semantics against ordinary source and imported declarations.
        if checked.engine.environment().contains(name) {
            return Err(Failure::input(format!(
                "lakefile.lean: requirement `{}` is already declared",
                name.to_display_string(),
            )));
        }
        if !name.parent().is_anonymous() {
            // The admitted FilePath world intentionally does not import Lake's
            // implementation. It cannot certify that a new hierarchical
            // binding avoids every name imported by the pin's `import Lake`.
            // Keep this capability gap explicit; a quoted single-component
            // package name and `_root_.simple` remain fully distinguishable.
            return Err(Failure::unsupported(format!(
                "lakefile.lean: hierarchical requirement declaration `{}` needs the full Lake imported-name inventory",
                name.to_display_string(),
            )));
        }
    }
    for field in parsed.fields {
        let mut next = 0;
        let projection = loop {
            let name = format!("{}_result_{next}", field.declaration);
            if !checked
                .engine
                .environment()
                .contains(&Name::from_components([name.as_str()]))
            {
                break name;
            }
            next += 1;
        };
        let source = match field.slot {
            ConfigSlot::LibraryRoots(_) => format!(
                "def {projection} : _root_.Array _root_.Lean.Name := _root_.{}",
                field.declaration
            ),
            ConfigSlot::ExecutableRoot(_) => format!(
                "def {projection} : _root_.Array _root_.Lean.Name := #[_root_.{}]",
                field.declaration
            ),
            ConfigSlot::DependencyUrl(_)
            | ConfigSlot::DependencyRevision(_)
            | ConfigSlot::TestDriver
            | ConfigSlot::LintDriver => format!(
                "def {projection} : _root_.String := _root_.{}",
                field.declaration
            ),
            ConfigSlot::TestDriverArgs | ConfigSlot::LintDriverArgs => format!(
                "def {projection} : _root_.Array _root_.String := _root_.{}",
                field.declaration
            ),
            _ => format!(
                "def {projection} : _root_.String := _root_.System.FilePath.toString _root_.{}",
                field.declaration
            ),
        };
        let execution = checked
            .engine
            .execute_source_definition(source.as_bytes(), &options, limits)
            .map_err(|error| {
                let (class, authority, _) = execution_error_disposition(&error);
                Failure {
                    class,
                    detail: format!("lakefile.lean: {}: {error}", field.label),
                    authority,
                }
            })?;
        let execution = complete(execution, &field.label)?;
        match field.slot {
            ConfigSlot::TestDriverArgs => {
                parsed.config.test_driver_args = driver_arguments(&execution.exit, &field.label)?;
                continue;
            }
            ConfigSlot::LintDriverArgs => {
                parsed.config.lint_driver_args = driver_arguments(&execution.exit, &field.label)?;
                continue;
            }
            ConfigSlot::LibraryRoots(index) => {
                // Replace the default even for #[]; absence and an explicit empty
                // root set are different Lake configurations.
                parsed.config.targets[index].roots = module_roots(&execution.exit, &field.label)?;
                continue;
            }
            ConfigSlot::ExecutableRoot(index) => {
                // This typed singleton projection reuses the structural Name observer.
                // Display strings never decide a root's module/path identity.
                let roots = module_roots(&execution.exit, &field.label)?;
                if roots.len() != 1 {
                    return Err(Failure::new(
                        "internal-fault",
                        "executable root projection did not return exactly one Name",
                    ));
                }
                parsed.config.targets[index].roots = roots;
                continue;
            }
            _ => {}
        }
        let value = match &execution.exit {
            fln::VmExit::Returned(_) => match fln::closed_vm_value(&execution.exit) {
                Ok(Some(fln::ClosedVmValue::String(value))) => value,
                other => {
                    return Err(Failure::new(
                        "internal-fault",
                        format!(
                            "lakefile.lean: {} did not return its checked String projection: {other:?}",
                            field.label
                        ),
                    ));
                }
            },
            exit => {
                return Err(Failure::new(
                    "execution",
                    format!("lakefile.lean: {} did not return: {exit:?}", field.label),
                ));
            }
        };
        match field.slot {
            ConfigSlot::TestDriver | ConfigSlot::LintDriver => {
                if value.len() > MAX_CONFIG_BYTES {
                    return Err(Failure::new(
                        "resource",
                        format!("lakefile.lean: {} exceeds 64 KiB", field.label),
                    ));
                }
                if matches!(field.slot, ConfigSlot::TestDriver) {
                    parsed.config.test_driver = value;
                } else {
                    parsed.config.lint_driver = value;
                }
                continue;
            }
            ConfigSlot::DependencyUrl(index) => {
                parsed.config.requires[index].url = Some(value);
                continue;
            }
            ConfigSlot::DependencyRevision(index) => {
                parsed.config.requires[index].rev = Some(value);
                continue;
            }
            ConfigSlot::DependencySubdir(index) => {
                parsed.config.requires[index].subdir = Some(value);
                continue;
            }
            _ => {}
        }
        let path = PathBuf::from(value);
        if let ConfigSlot::DependencyPath(index) = field.slot {
            // Local requirements may name sibling packages or absolute paths.
            // Package discovery checks each filesystem component before any
            // normalization, including `..`, and enforces its own bounds.
            parsed.config.requires[index].path = Some(path);
            continue;
        }
        relative_directory(&path)?;
        match field.slot {
            ConfigSlot::Source => parsed.config.src_dir = path,
            ConfigSlot::Build => parsed.config.build_dir = path,
            ConfigSlot::TargetSource(index) => parsed.config.targets[index].src_dir = Some(path),
            ConfigSlot::DependencyPath(_)
            | ConfigSlot::DependencyUrl(_)
            | ConfigSlot::DependencyRevision(_)
            | ConfigSlot::DependencySubdir(_)
            | ConfigSlot::TestDriver
            | ConfigSlot::TestDriverArgs
            | ConfigSlot::LintDriver
            | ConfigSlot::LintDriverArgs
            | ConfigSlot::LibraryRoots(_)
            | ConfigSlot::ExecutableRoot(_) => {
                unreachable!("module roots, drivers and dependency fields were read above")
            }
        }
    }
    for (label, configured, tagged) in [
        (
            "test",
            &mut parsed.config.test_driver,
            parsed.tagged_test_driver,
        ),
        (
            "lint",
            &mut parsed.config.lint_driver,
            parsed.tagged_lint_driver,
        ),
    ] {
        if let Some(tagged) = tagged {
            if !configured.is_empty() {
                return Err(Failure::input(format!(
                    "lakefile.lean: cannot both set {label}Driver and use @[{label}_driver]",
                )));
            }
            *configured = tagged;
        }
    }
    validate_executable_roots(&parsed.config)?;
    Ok(parsed.config)
}

pub(super) fn load(
    root: &Path,
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
) -> Result<LoadedConfig, Failure> {
    let path = root.join("lakefile.lean");
    check_path(root, &path, false)?;
    let bytes = read_bounded(&path, MAX_CONFIG_BYTES, "Lake configuration")?;
    load_source(root, &bytes, jobs, posture)
}

pub(super) fn load_source(
    root: &Path,
    bytes: &[u8],
    jobs: std::num::NonZeroUsize,
    posture: ImportPosture,
) -> Result<LoadedConfig, Failure> {
    let parsed = parse(bytes)?;
    let source = bytes.to_vec();
    // No Lake implementation is imported or executed. This is the actual logical FilePath
    // and its Init dependency closure, checked by the same two seats as module compilation.
    let base = source_check::load_build_base(
        &[Name::from_components(["Init", "System", "FilePath"])],
        root,
        jobs,
        posture,
    )
    .map_err(|(class, detail, authority)| Failure {
        class,
        detail,
        authority,
    })?
    .ok_or_else(|| {
        Failure::new(
            "internal-fault",
            "FilePath import has no checked environment",
        )
    })?;
    let limits = fln::EngineExecutionLimits::for_user_program(fln::Budget::for_stack_bytes(
        SOURCE_RUN_KERNEL_STACK_BYTES,
    ));
    let mut config = evaluate(parsed, base.0.engine, limits)?;
    let toolchain = root.join("lean-toolchain");
    if toolchain.is_file() {
        check_path(root, &toolchain, false)?;
        let bytes = read_bounded(&toolchain, 4096, "Lean toolchain selection")?;
        let text = std::str::from_utf8(&bytes)
            .map_err(|_| Failure::input("lean-toolchain is not UTF-8"))?
            .trim();
        if !text.is_empty() {
            config.lean_toolchain = Some(text.to_owned());
        }
    }
    Ok(LoadedConfig {
        config,
        imports: base.1,
        source,
    })
}

#[cfg(test)]
#[path = "lake_config/tests.rs"]
mod tests;

#[cfg(test)]
#[path = "lake_config/reference.rs"]
mod reference_tests;

#[cfg(test)]
#[path = "lake_config/fixture.rs"]
mod fixture_tests;
