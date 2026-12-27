//! The syntax a source file declares, on the production paths (bead `franken_lean-z8j.1.10`, stage
//! 4; `fln_parse::extensions`).
//!
//! A file's `syntax`, `notation`, `infix`-family and `declare_syntax_cat` commands extend the
//! grammar of the commands after them, as at the pin. [`SourceGrammar`] keeps that state for one
//! file: the paths enter it around every parse ([`SourceGrammar::enter`]), advance it on every
//! scope command ([`SourceGrammar::observe`]), and hand it every command first
//! ([`SourceGrammar::declare`]). Explicitly named syntax and parser abbreviations
//! also produce ordinary checked parser data when the imported algebra is available.
//!
//! Native source module boundaries record exact descriptions and quoted templates in an
//! ordered environment journal. Import replay reconstructs a fresh grammar from only the
//! module's predecessors; local declarations and scope activation never become exports.
//! A notation's uses are then expanded before elaboration (`ParsedDefinition::expanded`), with
//! the hygiene the pin's `macro_rules` gives them (fln-elab resolves a template's macro-scoped
//! name as a global).
//!
//! The pin also checks a notation's right-hand side when it is declared (the quotation
//! precheck): a free identifier must name something. Global constants and uniquely identified
//! section variables retain their declaration-site resolution; local notation permits a
//! section-only name in the precheck, as at the pin. Literal lambda and Pi binders are tracked lexically: a
//! domain sees preceding binders, including earlier names in the same group. Shared
//! annotations are expanded into singleton groups before pre-resolution. Binding constructs
//! whose scope is not analysed remain typed refusals.
//!
//! A quotation's identifiers are pre-resolved where it is written (`Syntax.ident`'s
//! `preresolved`), and a use takes those constants before any of its own scope: a notation
//! declared in `namespace A` over `A.foo` means `A.foo` wherever it is used, a root `foo`
//! notwithstanding. Each template identifier keeps its original spelling while macros match
//! and recursively expand, with every captured declaration in `preresolved`. The finished
//! expansion anchors a single target as `_root_.<constant>`; an overloaded identifier retains
//! its exact candidate list for the term elaborator to try against the application and expected
//! type. Later namespace opens and declarations cannot add candidates to that captured list.
//!
//! A `macro`, and `macro_rules` for a syntax the file declared, expand the same way
//! (`fln_parse::extensions`): quoted clauses try in textual order, with newer registrations
//! before older fallbacks. Nested captures retain the syntax they matched before expansion.
//! An extra backtick requests eager name checking on a term quotation.
//! Ordinary templates defer unknown names until use.
//! Pure MacroM bodies compose quotations, captured syntax, immutable lets, and monadic binds.
//! An effectful body this does not translate registers its syntax without a rule;
//! an unsupported `macro_rules` registration blocks older rules
//! rather than silently retaining their meaning. `elab` is not read. Artifact syntax is entered only where its
//! native expansion is implemented and its module has been admitted. The other census
//! registrations remain absent: their expansions are not in the census, so their uses would
//! reach the elaborator unexpanded, and terms the hand grammar reads, such as `{}`, would become
//! the pin's `choice` between a notation and a structure instance.

use crate::{
    DeclarationBatchAdmission, Engine, EngineAdmissionLimits, EngineExecutionError, Environment,
    Outcome,
};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_elab::deprecations::{self, SyntaxDeprecation};
use fln_elab::source::scope::SourceScope;
use fln_parse::command_scope::ScopeCommand;
use fln_parse::extensions::{
    FileGrammar, GrammarDeclarationError, MacroBuiltin, NotationRule, TemplateSnapshot,
    with_grammar,
};
use fln_syntax::tree::Syntax;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

mod categories;
mod declarations;
mod export;
mod ir;
mod journal;
mod macros;
pub(crate) use macros::registration_key;
pub(crate) use macros::{
    Limits as MacroDeclarationLimits, ScalarGuard as SourceMacroGuard, SourceMacroDefinition,
    generate as generate_source_macro, scalar_program as source_macro_program,
    validate_admitted as validate_source_macro,
    validate_coercion_model as validate_source_macro_coercions_model,
    validate_model as validate_source_macro_model, validate_native_parser_names,
    validate_raw_coercion_model as validate_source_macro_raw_coercions_model,
    whole_sequence as source_macro_whole_sequence,
};
#[cfg(test)]
mod macro_primitives;
pub(in crate::source_check) use categories::is_marker_type;
pub(in crate::source_check) use ir::{
    Limits as ParserIrLimits, compile_module_parser_ir, marker_ir,
};
pub(in crate::source_check) use journal::artifacts::{
    ArtifactCategory, ParserArtifactLimits, artifact_export, supports_artifact_journal,
};
pub(in crate::source_check) use journal::name as journal_name;
#[cfg(test)]
pub(in crate::source_check) use journal::publish_module;
mod quotation_scope;
use quotation_scope::preresolve;

/// Candidates for admission and the macro definitions retained on success.
type PreparedMacros = (Vec<crate::Declaration>, Vec<SourceMacroDefinition>);

/// Tactic kinds that bind names (the pin's binder reads the identifier as written, never its
/// pre-resolution): a tactic template holding one is not prechecked here.
const TACTIC_BINDING: [&str; 16] = [
    "intro",
    "intros",
    "introMatch",
    "renameI",
    "obtain",
    "rcases",
    "rintro",
    "cases",
    "induction",
    "case",
    "case'",
    "tacticNext_=>_",
    "tacticHave_",
    "tacticLet_",
    "tacticShow_",
    "tacticSuffices_",
];

/// The command kinds that declare syntax, or a rule that expands it.
const DECLARING: [&str; 7] = [
    "syntax",
    "syntaxAbbrev",
    "notation",
    "mixfix",
    "syntaxCat",
    "macro",
    "macro_rules",
];

/// Node kinds that bind names in a term, or hold a name that is no global reference (`.foo`, a
/// field, a named argument, a projection). `quotation_scope` handles supported binder
/// shapes before applying this refusal list.
const BINDING: [&str; 15] = [
    "fun",
    "forall",
    "depArrow",
    "let",
    "have",
    "match",
    "letrec",
    "show",
    "suffices",
    "dotIdent",
    "structInst",
    "namedArgument",
    "proj",
    "pipeProj",
    "namedPattern",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PreludeWorld {
    /// Seed-world callers (`fln check-source`, Lake, raw seed APIs) keep the
    /// `Init` token table when a `prelude` file has no imports.
    SeedFallback,
    /// Drop-in `lean` door: a zero-import `prelude` file parses with the pin's
    /// empty import closure (builtin-only tokens and syntax; beads `beqx` and `a1oz`).
    EmptyClosure,
}

pub(crate) struct SourceGrammarSnapshot {
    syntax_deprecations_len: usize,
    file: FileGrammar,
    rule_sources: BTreeMap<Name, Arc<[u8]>>,
    own_macros_len: usize,
    category_quotations_len: usize,
    meta_parsers: BTreeSet<Name>,
    declared_syntax: bool,
    complete_parser_data: bool,
}

#[derive(Clone)]
enum PendingMacroThrowCheck {
    Environment(Environment),
    Engine(Box<Engine>),
}

#[derive(Clone)]
pub(crate) struct SourceGrammar {
    /// How often a command changed it.
    edition: u64,
    syntax_deprecations: Vec<SyntaxDeprecation>,
    imported_deprecations: usize,
    /// The last entry above for each kind.
    deprecated_kinds: Arc<HashMap<Name, usize>>,
    file: FileGrammar,
    rule_sources: BTreeMap<Name, Arc<[u8]>>,
    macro_warnings: Vec<crate::unused_variables::UnusedBinder>,
    /// Normalized source position and journal index for the current command.
    /// Defer message allocation until we know the scoped linter options.
    quotation_deprecations: Vec<(usize, usize)>,
    declared_command: Option<fln_parse::ParsedSourceCommand>,
    declared_parser: Option<Arc<fln_parse::extensions::SyntaxDecl>>,
    declared_category: Option<Name>,
    /// The current exported macro command, before its ordinary admission.
    pending_macros: Vec<SourceMacroDefinition>,
    /// Derived app unexpanders for non-module public notations, before admission.
    pending_unexpanders: Vec<(Name, Name, fln_parse::extensions::Unexpander)>,
    /// Syntax-only passes have no declaration world. Keep their earlier
    /// registrations for exact rule-chain checks, separate from producers.
    preflight_macros: Vec<SourceMacroDefinition>,
    /// Scalar TSyntax conversions erased by this command's template compiler.
    pending_coercions: Vec<(Name, Name)>,
    /// Category literals coerced by generated TSyntax.mk/raw applications.
    pending_kind_literals: Vec<Name>,
    /// Implicit TSyntax-to-Syntax conversions in standalone macro_rules.
    pending_raw_results: Vec<Name>,
    pending_raw_input: bool,
    /// Exact checked macro producers owned by this file, in command order.
    own_macros: Vec<SourceMacroDefinition>,
    /// Checked quotation parsers generated by this file's category commands.
    /// FileGrammar owns their parsing behavior. Each position is the number of
    /// earlier exported parser declarations, preserving command order when
    /// category and syntax declarations are interleaved.
    category_quotations: Vec<(usize, Arc<fln_parse::extensions::SyntaxDecl>)>,
    /// Exact public meta parser names from checked native module journals and
    /// this file's declarations. An arbitrary ParserDescr axiom is not a parser.
    meta_parsers: BTreeSet<Name>,
    module_system: bool,
    /// The pin's ordinary header imports Init in both runtime and meta phases.
    /// Local quoted expansions still require that context; pure parser data
    /// validates its own checked algebra without executing MacroM code.
    implicit_init: bool,
    /// Header-only preflight has no declaration world. Every checking path
    /// records the result from its actual imported environment and consults it
    /// only when a local grammar declaration is encountered.
    local_prerequisites: Option<Result<(), EngineExecutionError>>,
    /// Only the actual checked, state-preserving primitive may compile to a
    /// native unsupported outcome. Name resolution alone is not its authority.
    has_macro_throw_unsupported: Result<bool, EngineExecutionError>,
    /// Deferred initial check of `Lean.Macro.throwUnsupported`, evaluated only
    /// when a command actually declares syntax or macro rules.
    pending_macro_throw_check: Option<PendingMacroThrowCheck>,
    declared_syntax: bool,
    /// Every generated declaration must have a checked body and parser metadata
    /// before this file can publish physical artifacts. Local grammar still has
    /// native-only companions and therefore leaves this flag false.
    complete_parser_data: bool,
}

impl SourceGrammar {
    const DEPRECATION_NOTE: &'static str =
        "\n\nNote: This linter can be disabled with `set_option linter.deprecated.syntax false`";
    const MAX_DEPRECATION_BYTES: usize = 16 << 20;

    fn deprecation_limit() -> EngineExecutionError {
        EngineExecutionError::SourceScopeLimit {
            resource: "deprecated syntax diagnostic bytes",
            limit: Self::MAX_DEPRECATION_BYTES,
        }
    }

    fn deprecation_error(error: deprecations::DeprecationError) -> EngineExecutionError {
        match error {
            deprecations::DeprecationError::Limit => {
                Self::parser_data_error("syntax deprecation journal past the budget")
            }
            _ => EngineExecutionError::NotImplemented {
                feature: "malformed syntax deprecation journal",
            },
        }
    }

    fn record_deprecations(&self, env: &Environment) -> Result<Environment, EngineExecutionError> {
        deprecations::register_syntax(env, &self.syntax_deprecations[self.imported_deprecations..])
            .map_err(Self::deprecation_error)
    }

    fn deprecate(&mut self, entry: SyntaxDeprecation) {
        Arc::make_mut(&mut self.deprecated_kinds)
            .insert(entry.kind.clone(), self.syntax_deprecations.len());
        self.syntax_deprecations.push(entry);
    }

    fn parse_deprecation(
        &self,
        syntax: &Syntax,
    ) -> Result<SyntaxDeprecation, EngineExecutionError> {
        let invalid = || EngineExecutionError::NotImplemented {
            feature: "unexpected deprecated_syntax parser shape",
        };
        let Syntax::Node { args, .. } = syntax else {
            return Err(invalid());
        };
        let [
            _,
            Syntax::Ident { val, .. },
            Syntax::Node { args: message, .. },
            Syntax::Node { args: version, .. },
        ] = args.as_slice()
        else {
            return Err(invalid());
        };
        let string = |value: &Syntax| {
            let Syntax::Node { kind, args, .. } = value else {
                return Err(invalid());
            };
            let [Syntax::Atom { val, .. }] = args.as_slice() else {
                return Err(invalid());
            };
            if *kind != Name::from_components(["str"]) {
                return Err(invalid());
            }
            fln_syntax::literal::decode_string(val).ok_or_else(invalid)
        };
        let text = match message.as_slice() {
            [] => None,
            [value] => Some(string(value)?),
            _ => return Err(invalid()),
        };
        let since = match version.as_slice() {
            [] => None,
            [_, _, _, value, _] => Some(string(value)?),
            _ => return Err(invalid()),
        };
        let kind = self.file.resolve_syntax_kind(val).ok_or_else(|| {
            EngineExecutionError::ScopeTransition {
                message: "failed".to_owned(),
            }
        })?;
        Ok(SyntaxDeprecation { kind, text, since })
    }

    pub(crate) fn missing_deprecation_version(&self) -> Option<crate::linters::Lint> {
        let command = self.declared_command.as_ref()?.syntax();
        if command.kind()
            != Some(&Name::from_components([
                "Lean",
                "Parser",
                "Command",
                "deprecatedSyntax",
            ]))
            || self.syntax_deprecations.last()?.since.is_some()
        {
            return None;
        }
        Some(crate::linters::Lint {
            at: crate::linters::first_position(command)?,
            message: r#"`deprecated_syntax` should specify the date or library version at which the deprecation was introduced, using `(since := "...")`"#.to_owned(),
        })
    }

    pub(crate) fn declaration_deprecations(
        &self,
        options: &KVMap,
    ) -> Result<Vec<crate::linters::Lint>, EngineExecutionError> {
        let mut warnings: Vec<_> = self.missing_deprecation_version().into_iter().collect();
        if self.quotation_deprecations.is_empty()
            || !crate::unused_variables::linter_value(options, &["linter", "deprecated", "syntax"])
        {
            return Ok(warnings);
        }
        let mut remaining = Self::MAX_DEPRECATION_BYTES;
        for &(at, index) in &self.quotation_deprecations {
            let entry = &self.syntax_deprecations[index];
            let mut message = format!(
                "quotation uses deprecated syntax '{}'",
                entry.kind.to_display_string()
            );
            if let Some(text) = &entry.text {
                message.push_str(": ");
                message.push_str(text);
            }
            message.push_str(Self::DEPRECATION_NOTE);
            remaining = remaining
                .checked_sub(message.len())
                .ok_or_else(Self::deprecation_limit)?;
            warnings.push(crate::linters::Lint { at, message });
        }
        warnings.sort_by_key(|lint| lint.at);
        Ok(warnings)
    }

    /// An antiquotation can pass through original syntax with a macro on the
    /// stack. The head token, not the presence of that stack, selects blame.
    pub(crate) fn deprecated_uses(
        &self,
        syntax: &Syntax,
        options: &KVMap,
    ) -> Result<Vec<crate::linters::Lint>, EngineExecutionError> {
        use fln_syntax::source::SourceInfo;

        fn head(mut syntax: &Syntax) -> SourceInfo {
            while let Syntax::Node { args, .. } = syntax {
                let Some(first) = args.first() else { break };
                syntax = first;
            }
            syntax.info()
        }

        if self.deprecated_kinds.is_empty()
            || !crate::unused_variables::linter_value(options, &["linter", "deprecated", "syntax"])
            || matches!(
                fln_elab::source::deprecated_registration(syntax),
                Ok(Some(_))
            )
        {
            return Ok(Vec::new());
        }
        let mut warnings = Vec::new();
        let mut bytes = 0usize;
        let mut exhausted = false;
        let tactic_kinds = std::cell::OnceCell::new();
        self.file
            .visit_syntax_uses(syntax, |node, producer, caller| {
                let Some(&index) = node.kind().and_then(|kind| self.deprecated_kinds.get(kind))
                else {
                    return true;
                };
                if exhausted {
                    return false;
                }
                let entry = &self.syntax_deprecations[index];
                let kind = entry.kind.to_display_string();
                let extra = entry
                    .text
                    .as_ref()
                    .map_or_else(String::new, |text| format!(": {text}"));
                let info = head(node);
                let (at, mut message) = if !matches!(info, SourceInfo::Original { .. })
                    && let Some(producer) = producer
                    && let Some(name) = producer.kind()
                {
                    let from = caller
                        .and_then(Syntax::kind)
                        .filter(|parent| *parent != name)
                        .map_or_else(String::new, |parent| {
                            format!(" (expanded from '{}')", parent.to_display_string())
                        });
                    let at = head(producer)
                        .pos(false)
                        .or_else(|| caller.and_then(|node| head(node).pos(false)));
                    (
                        at,
                        format!(
                            "macro '{}'{from} produces deprecated syntax '{kind}'{extra}",
                            name.to_display_string()
                        ),
                    )
                } else {
                    (
                        info.pos(false),
                        format!("syntax '{kind}' has been deprecated{extra}"),
                    )
                };
                message.push_str(Self::DEPRECATION_NOTE);
                bytes = bytes.saturating_add(message.len());
                exhausted = bytes > Self::MAX_DEPRECATION_BYTES;
                if !exhausted {
                    warnings.push(crate::linters::Lint {
                        at: at.map_or_else(
                            || crate::linters::first_position(node).unwrap_or(0),
                            |p| p.0,
                        ),
                        message,
                    });
                }
                // Only evalTactic runs the expansion under withoutCheckDeprecated.
                // Term and command macros may report nested uses independently.
                !exhausted
                    && !tactic_kinds
                        .get_or_init(|| self.file.tactic_kinds())
                        .contains(&entry.kind)
            })
            .map_err(Self::parser_data_error)?;
        if exhausted {
            return Err(Self::deprecation_limit());
        }
        Ok(warnings)
    }

    /// The seed grammar: Init's tokens and the file's own declarations, without
    /// the census's parser registrations whose executable expansions are absent.
    pub(crate) fn implicit_init() -> SourceGrammar {
        SourceGrammar {
            edition: 0,
            syntax_deprecations: Vec::new(),
            imported_deprecations: 0,
            deprecated_kinds: Arc::default(),
            file: FileGrammar::new(false, &[], Some(Name::anonymous()))
                .expect("invariant: the grammar census describes Init")
                .own_syntax_only(),
            rule_sources: BTreeMap::new(),
            macro_warnings: Vec::new(),
            quotation_deprecations: Vec::new(),
            declared_command: None,
            declared_parser: None,
            declared_category: None,
            pending_macros: Vec::new(),
            pending_unexpanders: Vec::new(),
            preflight_macros: Vec::new(),
            pending_coercions: Vec::new(),
            pending_kind_literals: Vec::new(),
            pending_raw_results: Vec::new(),
            pending_raw_input: false,
            own_macros: Vec::new(),
            category_quotations: Vec::new(),
            meta_parsers: BTreeSet::new(),
            module_system: false,
            implicit_init: true,
            local_prerequisites: None,
            has_macro_throw_unsupported: Ok(false),
            pending_macro_throw_check: None,
            declared_syntax: false,
            complete_parser_data: true,
        }
    }

    /// Native source imports carry exact descriptions and templates in the
    /// environment journal. No unknown `.olean` extension is interpreted here.
    pub(crate) fn for_environment(
        environment: &Environment,
        module: Option<&Name>,
        module_system: bool,
    ) -> Result<Self, EngineExecutionError> {
        Self::for_environment_with_header(environment, module, module_system, false, &[])
    }

    /// [`Self::for_environment`] for a file with this header ([`Self::for_header`]).
    pub(crate) fn for_environment_with_header(
        environment: &Environment,
        module: Option<&Name>,
        module_system: bool,
        prelude: bool,
        imports: &[Name],
    ) -> Result<Self, EngineExecutionError> {
        Self::for_environment_with_parsers(
            environment,
            module,
            module_system,
            prelude,
            imports,
            None,
        )
    }

    fn for_environment_with_parsers_in_world(
        environment: &Environment,
        module: Option<&Name>,
        module_system: bool,
        prelude: bool,
        imports: &[Name],
        parsers: Option<&crate::imported_parsers::SourceParserProjection>,
        prelude_world: PreludeWorld,
    ) -> Result<Self, EngineExecutionError> {
        let mut grammar =
            Self::for_header_in_world(module, module_system, prelude, imports, prelude_world);
        for entry in deprecations::read_syntax(environment).map_err(Self::deprecation_error)? {
            grammar.deprecate(entry);
        }
        grammar.imported_deprecations = grammar.syntax_deprecations.len();
        if module_system && !prelude {
            grammar.local_prerequisites = Some(
                crate::imported_parsers::check_local_grammar_prerequisites(environment),
            );
        }
        grammar.pending_macro_throw_check =
            Some(PendingMacroThrowCheck::Environment(environment.clone()));
        if let Some(parsers) = parsers {
            grammar.import_artifact_dependencies(environment, parsers)?;
        }
        grammar.meta_parsers = if parsers.is_some() {
            journal::load_with_meta(
                environment,
                &mut grammar.file,
                module_system,
                std::mem::take(&mut grammar.meta_parsers),
                parsers,
            )?
        } else {
            journal::load(environment, &mut grammar.file, module_system)?
        };
        if let Some(parsers) = parsers {
            // Retain the complete ordered projection and all overlap checks.
            // Categories and receipt-bound aliases were installed ahead of
            // native source rows; no imported registration is republished.
            grammar.import_artifact(parsers.syntax())?;
        }
        reserve_admitted_macro_scopes(environment, &mut grammar.file)?;
        Ok(grammar)
    }

    fn for_environment_with_parsers(
        environment: &Environment,
        module: Option<&Name>,
        module_system: bool,
        prelude: bool,
        imports: &[Name],
        parsers: Option<&crate::imported_parsers::SourceParserProjection>,
    ) -> Result<Self, EngineExecutionError> {
        Self::for_environment_with_parsers_in_world(
            environment,
            module,
            module_system,
            prelude,
            imports,
            parsers,
            PreludeWorld::SeedFallback,
        )
    }

    /// The production grammar can expand artifact syntax only after admitting its module.
    /// A similarly named constant in a source or seed environment is not an import.
    pub(crate) fn for_engine(
        engine: &Engine,
        module: Option<&Name>,
        module_system: bool,
    ) -> Result<Self, EngineExecutionError> {
        Self::for_engine_with_header(engine, module, module_system, false, &[])
    }

    /// [`Self::for_engine`] for a file with this header ([`Self::for_header`]).
    pub(crate) fn for_engine_with_header(
        engine: &Engine,
        module: Option<&Name>,
        module_system: bool,
        prelude: bool,
        imports: &[Name],
    ) -> Result<Self, EngineExecutionError> {
        Self::for_engine_with_parsers(engine, module, module_system, prelude, imports, None)
    }

    pub(crate) fn for_engine_with_header_in_world(
        engine: &Engine,
        module: Option<&Name>,
        module_system: bool,
        prelude: bool,
        imports: &[Name],
        prelude_world: PreludeWorld,
    ) -> Result<Self, EngineExecutionError> {
        Self::for_engine_with_parsers_in_world(
            engine,
            module,
            module_system,
            prelude,
            imports,
            None,
            prelude_world,
        )
    }

    /// The optional projection must come from the caller's live, receipt-bound
    /// FileSession. A source predecessor can use imported categories and data
    /// aliases without owning them: seed those prerequisites before replaying
    /// its native journal. Ordinary entry points retain no such provenance.
    pub(crate) fn for_engine_with_parsers(
        engine: &Engine,
        module: Option<&Name>,
        module_system: bool,
        prelude: bool,
        imports: &[Name],
        parsers: Option<&crate::imported_parsers::SourceParserProjection>,
    ) -> Result<Self, EngineExecutionError> {
        Self::for_engine_with_parsers_in_world(
            engine,
            module,
            module_system,
            prelude,
            imports,
            parsers,
            PreludeWorld::SeedFallback,
        )
    }

    pub(crate) fn for_engine_with_parsers_in_world(
        engine: &Engine,
        module: Option<&Name>,
        module_system: bool,
        prelude: bool,
        imports: &[Name],
        parsers: Option<&crate::imported_parsers::SourceParserProjection>,
        prelude_world: PreludeWorld,
    ) -> Result<Self, EngineExecutionError> {
        let mut combined_imports = Vec::with_capacity(imports.len());
        combined_imports.extend(imports.iter().cloned());
        // Include census-known modules admitted transitively through user or
        // external `.olean` imports so their `scoped syntax` activates on `open`.
        if !engine.imported_modules.is_empty()
            && (!prelude
                || imports.iter().any(|import| {
                    !fln_parse::reference_tokens::reference_census().contains_module(import)
                }))
        {
            let census = fln_parse::reference_tokens::reference_census();
            for admitted in engine.imported_modules.iter() {
                if census.contains_module(admitted) && !combined_imports.contains(admitted) {
                    combined_imports.push(admitted.clone());
                }
            }
        }
        let mut grammar = Self::for_environment_with_parsers_in_world(
            engine.environment(),
            module,
            module_system,
            prelude,
            &combined_imports,
            parsers,
            prelude_world,
        )?;
        // Public module interfaces can hide the primitive body. Its checked
        // executable receipt supplies validation only, never logical visibility.
        // Defer the static-dependency walk until a command actually declares
        // syntax or macro rules (zero startup work for ordinary files).
        grammar.pending_macro_throw_check =
            Some(PendingMacroThrowCheck::Engine(Box::new(engine.clone())));
        grammar
            .file
            .retain_imported_expansions(|module| engine.imported_modules.contains(module));
        Ok(grammar)
    }

    /// The grammar of a file with this header. A `prelude` file sees only the tokens and syntax
    /// of its imports' closure, as at the pin: `prelude import Init.Prelude` has no `+`, `=` or
    /// `∃`, which `Init.Notation` and `Init.NotationExtra` declare. A file without `prelude`
    /// imports `Init` implicitly, so it keeps that table, and so does a `prelude` file whose
    /// closure the grammar census does not describe (a module outside `Init`).
    ///
    /// Under [`PreludeWorld::EmptyClosure`] (the drop-in `lean` door), a zero-import `prelude`
    /// file uses the pin's empty import closure (builtin-only tokens and syntax). Under
    /// [`PreludeWorld::SeedFallback`], a zero-import `prelude` file retains the seed `Init`
    /// table for self-contained seed-world callers.
    #[cfg(test)]
    pub(crate) fn for_header(
        module: Option<&Name>,
        module_system: bool,
        prelude: bool,
        imports: &[Name],
    ) -> Self {
        Self::for_header_in_world(
            module,
            module_system,
            prelude,
            imports,
            PreludeWorld::SeedFallback,
        )
    }

    pub(crate) fn for_header_in_world(
        module: Option<&Name>,
        module_system: bool,
        prelude: bool,
        imports: &[Name],
        prelude_world: PreludeWorld,
    ) -> Self {
        let name = module.cloned().unwrap_or_else(Name::anonymous);
        let use_closure =
            prelude && (!imports.is_empty() || prelude_world == PreludeWorld::EmptyClosure);
        let file = if use_closure {
            FileGrammar::new(true, imports, Some(name.clone())).unwrap_or_else(|_| {
                FileGrammar::new_with_census_imports(false, imports, Some(name))
            })
        } else {
            FileGrammar::new_with_census_imports(false, imports, Some(name))
        };
        Self {
            edition: 0,
            file: file.own_syntax_only(),
            syntax_deprecations: Vec::new(),
            imported_deprecations: 0,
            deprecated_kinds: Arc::default(),
            rule_sources: BTreeMap::new(),
            macro_warnings: Vec::new(),
            quotation_deprecations: Vec::new(),
            declared_command: None,
            declared_parser: None,
            declared_category: None,
            pending_macros: Vec::new(),
            pending_unexpanders: Vec::new(),
            preflight_macros: Vec::new(),
            pending_coercions: Vec::new(),
            pending_kind_literals: Vec::new(),
            pending_raw_results: Vec::new(),
            pending_raw_input: false,
            own_macros: Vec::new(),
            category_quotations: Vec::new(),
            meta_parsers: BTreeSet::new(),
            module_system,
            implicit_init: !prelude,
            local_prerequisites: None,
            has_macro_throw_unsupported: Ok(false),
            pending_macro_throw_check: None,
            declared_syntax: false,
            complete_parser_data: true,
        }
    }

    fn module_phase_refusal() -> EngineExecutionError {
        EngineExecutionError::NotImplemented {
            feature: "native source grammar with module-system exports or without implicit Init meta imports",
        }
    }

    fn is_parser_declaration(syntax: &Syntax) -> bool {
        ["syntax", "syntaxAbbrev"].iter().any(|leaf| {
            syntax.kind() == Some(&Name::from_components(["Lean", "Parser", "Command", leaf]))
        })
    }

    /// Parser and category exports have checked data companions. Executable
    /// MacroM definitions still require their own checked implementation.
    fn check_module_export(
        module: &fln_parse::extensions::NativeSyntaxModule,
    ) -> Result<(), EngineExecutionError> {
        if !module.rules.is_empty() || !module.rule_scopes.is_empty() {
            return Err(Self::module_phase_refusal());
        }
        Ok(())
    }

    fn parser_data_error(feature: &'static str) -> EngineExecutionError {
        if feature.ends_with("past the budget") {
            EngineExecutionError::ImportedMacro {
                disposition: ("resource", false, 3),
                message: format!("source parser data: {feature}"),
            }
        } else {
            EngineExecutionError::NotImplemented { feature }
        }
    }

    /// The active parser expands abbreviations for execution. A generated
    /// module declaration must retain the pin's constant reference, so its
    /// admitted body and exported dependency checks see the exact alias.
    fn parser_declaration(
        &self,
        declaration: &Arc<fln_parse::extensions::SyntaxDecl>,
    ) -> Result<Arc<fln_parse::extensions::SyntaxDecl>, EngineExecutionError> {
        if !self.module_system {
            return Ok(Arc::clone(declaration));
        }
        self.file
            .preserve_parser_references(declaration)
            .map(Arc::new)
            .map_err(Self::parser_data_error)
    }

    fn module_descriptions(
        &self,
        mut module: fln_parse::extensions::NativeSyntaxModule,
    ) -> Result<fln_parse::extensions::NativeSyntaxModule, EngineExecutionError> {
        if self.module_system {
            // Exported executable rules have a separate, checked moduleMacro
            // journal. Parser rows remain pure data; an unmatched template
            // cannot obtain physical publication by accompanying a parser.
            let mut expected: BTreeMap<&Name, Vec<&SourceMacroDefinition>> = BTreeMap::new();
            let pending = if self.own_macros.ends_with(&self.pending_macros) {
                &[][..]
            } else {
                self.pending_macros.as_slice()
            };
            for definition in self
                .own_macros
                .iter()
                .chain(&self.preflight_macros)
                .chain(pending)
            {
                expected
                    .entry(&definition.key)
                    .or_default()
                    .push(definition);
            }
            if module.rules.len() != expected.len()
                || module
                    .rule_scopes
                    .keys()
                    .any(|kind| !module.rules.contains_key(kind))
            {
                return Err(Self::module_phase_refusal());
            }
            for (kind, rule) in &module.rules {
                let Some(definitions) = expected.get(kind) else {
                    return Err(Self::module_phase_refusal());
                };
                let scopes = module.rule_scopes.get(kind);
                let cases: Vec<_> = rule.cases().collect();
                if cases.iter().filter(|case| case.starts_registration).count() != definitions.len()
                    || scopes.is_some_and(|scopes| scopes.len() != cases.len())
                {
                    return Err(Self::module_phase_refusal());
                }
                // FileGrammar stores newest registrations first; the checked
                // journal stores declaration order. Compare the complete chain,
                // including each activation namespace, before erasing it.
                let mut index = 0usize;
                for definition in definitions.iter().rev() {
                    let normalized =
                        macros::scalar_registration(kind, cases[index..].iter().copied())?;
                    let end = index + normalized.cases().count();
                    let scope = scopes.and_then(|scopes| scopes[index].as_ref());
                    if normalized.as_ref() != definition.rule.as_ref()
                        || scope != definition.scope.as_ref()
                        || scopes.is_some_and(|scopes| {
                            scopes[index..end]
                                .iter()
                                .any(|other| other.as_ref() != scope)
                        })
                    {
                        return Err(Self::module_phase_refusal());
                    }
                    index = end;
                }
                if index != cases.len() {
                    return Err(Self::module_phase_refusal());
                }
            }
            module.rules.clear();
            module.rule_scopes.clear();
            for declaration in &mut module.declarations {
                *declaration = self.parser_declaration(declaration)?;
            }
            let mut quotations = self.category_quotations.iter().peekable();
            let mut declarations =
                Vec::with_capacity(module.declarations.len() + self.category_quotations.len());
            let parser_count = module.declarations.len();
            for (position, declaration) in module.declarations.drain(..).enumerate() {
                while let Some((before, quotation)) = quotations.peek()
                    && *before == position
                {
                    declarations.push(Arc::clone(quotation));
                    quotations.next();
                }
                declarations.push(declaration);
            }
            for (before, quotation) in quotations {
                if *before != parser_count {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "a category quotation lost its source declaration order",
                    });
                }
                declarations.push(Arc::clone(quotation));
            }
            module.declarations = declarations;
            Self::check_module_export(&module)?;
        }
        Ok(module)
    }

    /// `visibility.ofAttrKind` makes these declarations private meta definitions
    /// at the pin. Only the explicit `local` attribute establishes that boundary:
    /// a global rule for a local syntax kind is not an equivalent declaration.
    fn is_local_declaration(syntax: &Syntax) -> bool {
        let Syntax::Node { kind, args, .. } = syntax else {
            return false;
        };
        if !["syntax", "notation", "mixfix", "macro", "macro_rules"]
            .iter()
            .any(|leaf| *kind == Name::from_components(["Lean", "Parser", "Command", leaf]))
        {
            return false;
        }
        let Some(Syntax::Node { kind, args, .. }) = args.get(2) else {
            return false;
        };
        if *kind != Name::from_components(["Lean", "Parser", "Term", "attrKind"]) {
            return false;
        }
        let [Syntax::Node { kind, args, .. }] = args.as_slice() else {
            return false;
        };
        if *kind != Name::from_components(["null"]) {
            return false;
        }
        matches!(args.as_slice(), [Syntax::Node { kind, args, .. }]
            if *kind == Name::from_components(["Lean", "Parser", "Term", "local"])
                && matches!(args.as_slice(), [Syntax::Atom { val, .. }] if val == "local"))
    }

    pub(crate) fn import_native(
        &mut self,
        module: &fln_parse::extensions::NativeSyntaxModule,
        module_system: bool,
    ) -> Result<(), EngineExecutionError> {
        if self.module_system && !module_system && !module.is_empty() {
            return Err(Self::module_phase_refusal());
        }
        if module_system {
            Self::check_module_export(module)?;
        }
        self.file
            .import_native(module)
            .map_err(Self::parser_data_error)?;
        if module_system {
            self.meta_parsers
                .extend(module.declarations.iter().map(|decl| decl.decl.clone()));
            self.meta_parsers
                .extend(module.categories.keys().map(categories::owner));
        }
        Ok(())
    }

    /// Install the receipt's exact parser projection before parsing this file.
    /// Artifact entries carry no native templates and are not republished in
    /// the source grammar journal. Their module/phase visibility is supplied
    /// by the module driver's checked import world, including module-system
    /// sources; it is independent of native source-template export semantics.
    /// Canonical global category owners retain their checked meta provenance
    /// for subsequent syntax declarations. Data aliases are seeded separately
    /// from the receipt's checked owners and executable-dependency graph.
    pub(crate) fn import_artifact(
        &mut self,
        module: &fln_parse::extensions::ImportedSyntaxModule,
    ) -> Result<(), EngineExecutionError> {
        self.file.import_artifact(module).map_err(|feature| {
            if feature.ends_with("past the budget") {
                EngineExecutionError::ImportedMacro {
                    disposition: ("resource", false, 3),
                    message: format!("imported parser installation: {feature}"),
                }
            } else {
                EngineExecutionError::NotImplemented { feature }
            }
        })?;
        for entry in &module.entries {
            if let fln_parse::extensions::ImportedSyntaxEntry::Category {
                scope: None,
                category,
                declaration,
                ..
            } = entry
                && *declaration == categories::owner(category)
            {
                self.meta_parsers.insert(declaration.clone());
            }
        }
        Ok(())
    }

    /// Establish only the prerequisites for replaying dependent source grammar.
    /// The caller must subsequently install the same complete projection so
    /// its parser rows still undergo ordinary overlap and quotation validation.
    pub(crate) fn import_artifact_categories(
        &mut self,
        module: &fln_parse::extensions::ImportedSyntaxModule,
    ) -> Result<(), EngineExecutionError> {
        use fln_parse::extensions::{ImportedSyntaxEntry, ImportedSyntaxModule};
        // A prerequisite copy must not make a malformed parser-before-category
        // journal look ordered. Validate the untouched complete projection
        // first; installing it again after native replay retains conflict
        // checks against those additional source declarations.
        let mut validated = self.file.clone();
        validated
            .import_artifact(module)
            .map_err(Self::parser_data_error)?;
        let categories = ImportedSyntaxModule {
            entries: module
                .entries
                .iter()
                .filter(|entry| matches!(entry, ImportedSyntaxEntry::Category { .. }))
                .cloned()
                .collect(),
        };
        self.import_artifact(&categories)
    }

    /// Seed receipt-bound categories and data aliases transactionally. The
    /// native import path registers expanded alias values without adding tokens
    /// or parser registrations. It retains their logical Parser identities and
    /// exports none of these imported declarations.
    pub(crate) fn import_artifact_dependencies(
        &mut self,
        environment: &Environment,
        projection: &crate::imported_parsers::SourceParserProjection,
    ) -> Result<(), EngineExecutionError> {
        let limit = declarations::Limits::default().max_nodes;
        if projection
            .aliases()
            .len()
            .saturating_add(projection.rule_keys().len())
            > limit
        {
            return Err(EngineExecutionError::SourceScopeLimit {
                resource: "imported source parser dependencies",
                limit,
            });
        }
        let mut aliases = fln_parse::extensions::NativeSyntaxModule::default();
        for (name, alias) in projection.aliases() {
            journal::artifacts::bind_physical_alias(environment, name, alias)?;
            aliases.declarations.push(Arc::clone(alias.declaration()));
        }
        let previous_file = self.file.clone();
        let previous_meta = self.meta_parsers.clone();
        let installed = (|| {
            self.import_artifact_categories(projection.syntax())?;
            for (name, key) in projection.rule_keys() {
                journal::artifacts::bind_physical_rule_key(environment, name, key)?;
                self.file
                    .seed_artifact_macro_key(Arc::clone(key.declaration()))
                    .map_err(Self::parser_data_error)?;
            }
            if !aliases.declarations.is_empty() {
                self.import_native(&aliases, true)?;
            }
            Ok(())
        })();
        if installed.is_err() {
            self.file = previous_file;
            self.meta_parsers = previous_meta;
        }
        installed
    }

    pub(crate) fn export_native(
        &self,
    ) -> Result<fln_parse::extensions::NativeSyntaxModule, EngineExecutionError> {
        let exported = self
            .file
            .export_native()
            .map_err(|feature| EngineExecutionError::NotImplemented { feature })?;
        self.module_descriptions(exported)
    }

    /// Publish only at a successfully completed source-module boundary. The
    /// existing module journal replay and exact session cache then retain it.
    pub(crate) fn record(
        &self,
        environment: &Environment,
    ) -> Result<Environment, EngineExecutionError> {
        let published = self.record_deprecations(environment)?;
        let environment = &published;
        let exported = self
            .file
            .export_native_for_replay()
            .map_err(|feature| EngineExecutionError::NotImplemented { feature })?;
        let exported = self.module_descriptions(exported)?;
        if self.module_system {
            export::validate_module_parsers(environment, None, &exported)?;
            self.validate_macros(environment, None)?;
            let published = journal::publish_module(
                environment,
                &exported,
                &self.rule_sources,
                self.declared_syntax,
                self.complete_parser_data,
            )?;
            return journal::publish_macros(&published, environment, &self.own_macros);
        }
        journal::publish(
            environment,
            &exported,
            &self.rule_sources,
            self.declared_syntax,
            self.module_system,
        )
    }

    /// The public grammar is backed by this file's checked private bodies and
    /// independently admitted public signatures. It carries no private body or
    /// local activation; physical artifact support remains a separate gate.
    pub(crate) fn record_public(
        &self,
        private: &Environment,
        public: &Environment,
    ) -> Result<Environment, EngineExecutionError> {
        let published = self.record_deprecations(public)?;
        let public = &published;
        let exported = self
            .file
            .export_native_for_replay()
            .map_err(|feature| EngineExecutionError::NotImplemented { feature })?;
        let exported = self.module_descriptions(exported)?;
        if !self.module_system {
            return Err(Self::module_phase_refusal());
        }
        export::validate_module_parsers(private, Some(public), &exported)?;
        self.validate_macros(private, Some(public))?;
        let published = journal::publish_module(
            public,
            &exported,
            &self.rule_sources,
            self.declared_syntax,
            self.complete_parser_data,
        )?;
        journal::publish_macros(&published, private, &self.own_macros)
    }

    /// The source journal may carry an executable template only alongside its
    /// checked parser and exact independently admitted producer. A single
    /// budget covers this file's complete batch of generated implementations.
    fn validate_macros(
        &self,
        private: &Environment,
        public: Option<&Environment>,
    ) -> Result<(), EngineExecutionError> {
        if !self.preflight_macros.is_empty() {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "a syntax-only macro registration has no checked producer",
            });
        }
        if self.own_macros.is_empty() {
            return Ok(());
        }
        let owners = self
            .file
            .macro_key_declarations()
            .filter(|parser| macros::registration_key(parser))
            .map(|parser| (&parser.decl, parser))
            .collect::<BTreeMap<_, _>>();
        let mut names = BTreeSet::new();
        let mut limits = MacroDeclarationLimits::default();
        for definition in &self.own_macros {
            let Some(parser) = owners.get(&definition.key) else {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "an exported macro lost its registered parser",
                });
            };
            if self.file.module_name() != Some(&definition.module)
                || parser.module != definition.key_module
                || !names.insert(&definition.declaration)
            {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "an exported macro lost its registered parser or unique producer",
                });
            }
            if definition.key_module != definition.module
                && let Some(public) = public
            {
                journal::artifacts::bind_public_macro_key(parser, private, public)?;
            }
            let usage = validate_source_macro(definition, private, public, limits)?;
            limits.max_nodes = limits.max_nodes.checked_sub(usage.work).ok_or(
                EngineExecutionError::SourceScopeLimit {
                    resource: "source macro batch work",
                    limit: limits.max_nodes,
                },
            )?;
            limits.max_bytes = limits.max_bytes.checked_sub(usage.bytes).ok_or(
                EngineExecutionError::SourceScopeLimit {
                    resource: "source macro batch bytes",
                    limit: limits.max_bytes,
                },
            )?;
        }
        Ok(())
    }

    pub(crate) fn exports_parser(&self) -> bool {
        self.module_system
            && (self.declared_parser.is_some()
                || self.declared_category.is_some()
                || !self.pending_macros.is_empty())
    }

    pub(crate) fn extend_scopes(&self, scopes: &mut super::scopes::Scopes) {
        for name in self.file.native_namespace_anchors() {
            scopes.observe_syntax(&name);
        }
    }

    /// Imported quotations retain expired section identities. Reserve their
    /// supply before a new file allocates locals, including rules whose scoped
    /// namespace is not active yet. Re-entry must never revive an old capture.
    pub(crate) fn reserve_section_captures(
        &self,
        variables: &mut fln_elab::source::scope::variables::SectionVariables,
    ) -> Result<(), EngineExecutionError> {
        const MAX_WORK: usize = 64 * 1024 * 1024;
        const MAX_COMPONENTS: usize = 4096;
        let mut work = 0_usize;
        let mut charge = |amount: usize| {
            work = work
                .checked_add(amount)
                .filter(|work| *work <= MAX_WORK)
                .ok_or(EngineExecutionError::SourceScopeLimit {
                    resource: "imported quotation section-capture work",
                    limit: MAX_WORK,
                })?;
            Ok::<_, EngineExecutionError>(())
        };
        let mut reserved = variables.clone();
        // `rules()` includes the complete chains, independent of activation.
        // `active_template_rules()` would miss a scoped rule opened later.
        for (_, rule) in self.file.rules() {
            for case in rule.cases() {
                charge(1)?;
                let mut pending = vec![&case.rhs];
                if let Some(pattern) = &case.pattern {
                    pending.push(pattern);
                }
                while let Some(syntax) = pending.pop() {
                    charge(1)?;
                    match syntax {
                        Syntax::Node { args, .. } => {
                            charge(args.len())?;
                            pending.extend(args);
                        }
                        Syntax::Ident { preresolved, .. } => {
                            for entry in preresolved {
                                charge(1)?;
                                let fln_syntax::tree::Preresolved::Decl { name, .. } = entry else {
                                    continue;
                                };
                                let mut cursor = name.clone();
                                let mut depth = 0;
                                while !cursor.is_anonymous() {
                                    depth += 1;
                                    if depth > MAX_COMPONENTS {
                                        return Err(EngineExecutionError::SourceScopeLimit {
                                            resource: "imported quotation capture name components",
                                            limit: MAX_COMPONENTS,
                                        });
                                    }
                                    let weight = match cursor.leaf_view() {
                                        fln_core::name::LeafView::Str(component) => {
                                            component.len().saturating_add(1)
                                        }
                                        _ => 1,
                                    };
                                    charge(weight)?;
                                    cursor = cursor.parent();
                                }
                                reserved.reserve_capture_identity(name).map_err(|error| {
                                    EngineExecutionError::ScopeTransition {
                                        message: error.to_string(),
                                    }
                                })?;
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        *variables = reserved;
        Ok(())
    }

    /// Run `parse` with this file's grammar in effect.
    pub(crate) fn enter<R>(&self, parse: impl FnOnce() -> R) -> R {
        with_grammar(&self.file.grammar(), parse)
    }

    /// The grammar that [`Self::enter`] puts in effect.
    pub(crate) fn active(&self) -> Arc<fln_parse::extensions::ActiveGrammar> {
        self.file.grammar()
    }

    /// Where the file is in its scopes, and how its commands are read there.
    pub(crate) fn file(&self) -> &FileGrammar {
        &self.file
    }

    /// The kinds of deprecated syntax. [`Self::deprecated_uses`] finds nothing in syntax that has
    /// none of them where [`fln_parse::extensions::ActiveGrammar::visit_syntax_uses`] goes.
    pub(crate) fn deprecated_kinds(&self) -> &Arc<HashMap<Name, usize>> {
        &self.deprecated_kinds
    }

    /// [`FileGrammar::last_macro_scope`].
    pub(crate) fn last_macro_scope(&self) -> u64 {
        self.file.last_macro_scope()
    }

    /// Count the scopes of an expansion that was made elsewhere, up to the one numbered `last`.
    pub(crate) fn take_macro_scopes_through(
        &mut self,
        last: u64,
    ) -> Result<(), EngineExecutionError> {
        self.file
            .reserve_macro_scopes_through(last)
            .map_err(|feature| EngineExecutionError::NotImplemented { feature })
    }

    /// Whether this file declared any local syntax or notation rules beyond
    /// the ambient grammar.
    pub(crate) fn has_declared_syntax(&self) -> bool {
        self.declared_syntax || !self.rule_sources.is_empty()
    }

    pub(super) fn has_allocated_macro_scopes(&self) -> bool {
        self.file.has_allocated_macro_scopes()
    }

    /// The exact lexical template view for the imported MacroM dispatcher.
    /// The dispatcher performs root expansion inside its ordinary traversal;
    /// no independent native expansion pass runs before or after it.
    pub(crate) fn templates(&self) -> Result<TemplateSnapshot, EngineExecutionError> {
        self.file
            .active_template_snapshot()
            .map_err(|feature| EngineExecutionError::NotImplemented { feature })
    }

    pub(crate) fn bind_imported_macros(
        &mut self,
        registry: &crate::imported_macros::registrations::RegisteredMacros,
    ) {
        registry.bind_source_grammar(&mut self.file);
    }

    /// The notations active here, as a printer applies them
    /// ([`fln_parse::extensions::FileGrammar::notations`]).
    pub(crate) fn notations(&self) -> fln_parse::extensions::Notations {
        self.file.notations()
    }

    /// Advance past one scope command.
    pub(crate) fn observe(&mut self, scope: &ScopeCommand) {
        self.edition += 1;
        self.file.apply(scope);
    }

    /// A number that differs between two states of the grammar of one run. The macro scopes that
    /// a command takes are not part of it ([`Self::last_macro_scope`]).
    pub(crate) fn edition(&self) -> u64 {
        self.edition
    }

    /// Go on as if `last` were the last macro scope that the file has taken.
    pub(crate) fn return_to_macro_scope(&mut self, last: u64) {
        self.file.return_to_macro_scope(last);
    }

    /// Snapshot mutable grammar state before a command that may declare syntax,
    /// returning `None` for ordinary commands to avoid cloning `FileGrammar`.
    pub(crate) fn snapshot_if_declaring(&self, command: &[u8]) -> Option<SourceGrammarSnapshot> {
        may_declare(command).then(|| SourceGrammarSnapshot {
            syntax_deprecations_len: self.syntax_deprecations.len(),
            file: self.file.clone(),
            rule_sources: self.rule_sources.clone(),
            own_macros_len: self.own_macros.len(),
            category_quotations_len: self.category_quotations.len(),
            meta_parsers: self.meta_parsers.clone(),
            declared_syntax: self.declared_syntax,
            complete_parser_data: self.complete_parser_data,
        })
    }

    /// Restore grammar state after a syntax-declaring command fails with an
    /// exit-1 diagnostic during multi-command continuation.
    pub(crate) fn restore(&mut self, snapshot: SourceGrammarSnapshot) {
        self.edition += 1;
        if self.syntax_deprecations.len() != snapshot.syntax_deprecations_len {
            self.syntax_deprecations
                .truncate(snapshot.syntax_deprecations_len);
            self.deprecated_kinds = Arc::new(
                self.syntax_deprecations
                    .iter()
                    .enumerate()
                    .map(|(index, row)| (row.kind.clone(), index))
                    .collect(),
            );
        }
        self.file = snapshot.file;
        self.rule_sources = snapshot.rule_sources;
        self.macro_warnings.clear();
        self.quotation_deprecations.clear();
        self.declared_command = None;
        self.declared_parser = None;
        self.declared_category = None;
        self.pending_macros.clear();
        self.pending_unexpanders.clear();
        self.pending_coercions.clear();
        self.pending_kind_literals.clear();
        self.pending_raw_results.clear();
        self.pending_raw_input = false;
        self.own_macros.truncate(snapshot.own_macros_len);
        self.category_quotations
            .truncate(snapshot.category_quotations_len);
        self.meta_parsers = snapshot.meta_parsers;
        self.declared_syntax = snapshot.declared_syntax;
        self.complete_parser_data = snapshot.complete_parser_data;
    }

    /// Parse without admitting a parser or a MacroM producer. Each later
    /// command still validates the whole grammar, including earlier clauses.
    pub(crate) fn preflight_declaration(
        &mut self,
        command: &[u8],
    ) -> Result<bool, EngineExecutionError> {
        let declared = self.declare(command, |_| Resolution::Unchecked, |_| false)?;
        if let Some(category) = &self.declared_category
            && let Some(owner) = self.file.module_name()
        {
            let (position, name) = self.file.preflight_category_quotation(category);
            let parser = categories::quotation(owner, &name, category)?;
            self.category_quotations.push((position, Arc::new(parser)));
        }
        self.preflight_macros.append(&mut self.pending_macros);
        Ok(declared)
    }

    /// Recheck executable primitive evidence after preceding source attributes.
    /// The result stays deferred inside `declare`: an unrelated syntax command
    /// never fails merely because this optional primitive is unavailable.
    pub(crate) fn declare_checked(
        &mut self,
        engine: &Engine,
        command: &[u8],
        resolve: impl Fn(&Name) -> Resolution,
        is_declared: impl Fn(&Name) -> bool,
    ) -> Result<bool, EngineExecutionError> {
        if may_declare(command) {
            self.pending_macro_throw_check = None;
            self.has_macro_throw_unsupported =
                crate::imported_parsers::checked_macro_throw_unsupported(engine);
        }
        self.declare(command, resolve, is_declared)
    }

    /// Register `command` if it declares syntax: `Ok(true)` then, and the caller follows
    /// with [`Self::admit_parser`] for any generated declaration. `Ok(false)` for every other
    /// command (a parse refusal included: the caller's own parse reports it). `resolve` says what a name names in the current scope ([`resolver`]).
    pub(crate) fn declare(
        &mut self,
        command: &[u8],
        resolve: impl Fn(&Name) -> Resolution,
        is_declared: impl Fn(&Name) -> bool,
    ) -> Result<bool, EngineExecutionError> {
        self.edition += u64::from(may_declare(command));
        self.macro_warnings.clear();
        self.quotation_deprecations.clear();
        self.declared_command = None;
        self.declared_parser = None;
        self.declared_category = None;
        self.pending_macros.clear();
        self.pending_unexpanders.clear();
        self.pending_coercions.clear();
        self.pending_kind_literals.clear();
        self.pending_raw_results.clear();
        self.pending_raw_input = false;
        if !may_declare(command) {
            return Ok(false);
        }
        let Ok(parsed) = self.file.parse_source_command(command) else {
            return Ok(false);
        };
        let syntax = parsed.syntax();
        if self.module_system
            && let Some((name, body, _)) = FileGrammar::parser_choice_definition(syntax)
            && let Some(declaration) = self
                .file
                .declare_parser_choice(name, body, |written, expected| match resolve(written) {
                    Resolution::Unchecked => true,
                    Resolution::Global(actual) => expected == Some(&actual),
                    Resolution::Nothing => expected.is_none(),
                    _ => false,
                })
                .map_err(Self::parser_data_error)?
        {
            self.declared_parser = Some(self.parser_declaration(&declaration)?);
            self.meta_parsers.insert(declaration.decl.clone());
            self.declared_syntax = true;
            self.declared_command = Some(parsed);
            return Ok(true);
        }
        if syntax.kind()
            == Some(&Name::from_components([
                "Lean",
                "Parser",
                "Command",
                "deprecatedSyntax",
            ]))
        {
            let entry = self.parse_deprecation(syntax)?;
            self.deprecate(entry);
            self.declared_command = Some(parsed);
            return Ok(true);
        }
        let declaring = matches!(syntax,
        Syntax::Node { kind, .. }
            if DECLARING.iter().any(|leaf| {
                *kind == Name::from_components(["Lean", "Parser", "Command", leaf])
            }));
        if !declaring {
            return Ok(false);
        }
        let public_parser =
            Self::is_parser_declaration(syntax) && !Self::is_local_declaration(syntax);
        // Resolve before mutating the grammar. In particular a new parser
        // cannot supply its own documentation target. Preflight has no
        // environment and never authorizes publication.
        if let Some(target) = SourceScope::explicit_parser_doc_source(syntax) {
            match resolve(&target) {
                Resolution::Global(_) | Resolution::Constructor(_) | Resolution::Unchecked => {}
                Resolution::Nothing => {
                    return Err(EngineExecutionError::ScopeTransition {
                        message: format!("unknown constant '{}'", target.to_display_string()),
                    });
                }
                _ => {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "inherit_doc requires a unique global target",
                    });
                }
            }
        }
        let macro_rules = syntax.kind()
            == Some(&Name::from_components([
                "Lean",
                "Parser",
                "Command",
                "macro_rules",
            ]));
        let is_notation_or_mixfix = matches!(
            syntax.kind(),
            Some(kind)
                if *kind == Name::from_components(["Lean", "Parser", "Command", "notation"])
                    || *kind == Name::from_components(["Lean", "Parser", "Command", "mixfix"])
        );
        // FileGrammar lowers notation to its parser and hygienic term rule.
        // Keep the pair on the same checked path as a direct macro.
        let notation = fln_parse::extensions::notation_application_head(syntax);
        let public_macro = (macro_rules
            || notation.is_some()
            || (self.module_system
                && self.file.is_notation_composition(syntax, |kind| {
                    self.own_macros
                        .iter()
                        .chain(&self.preflight_macros)
                        .any(|entry| {
                            entry.key == *kind && entry.scope.is_none() && entry.rule.is_notation()
                        })
                }))
            || syntax.kind()
                == Some(&Name::from_components([
                    "Lean", "Parser", "Command", "macro",
                ])))
            && !Self::is_local_declaration(syntax);
        if self.module_system
            && public_macro
            && let Some(head) = notation
        {
            match resolve(head) {
                Resolution::Global(_) | Resolution::Constructor(_) | Resolution::Unchecked => {}
                Resolution::Nothing => {
                    return Err(EngineExecutionError::ScopeTransition {
                        message: format!("unknown identifier '{}'", head.to_display_string()),
                    });
                }
                _ => {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "an exported notation requires a unique global target",
                    });
                }
            }
        }
        let category = match syntax {
            Syntax::Node { kind, args, .. }
                if *kind == Name::from_components(["Lean", "Parser", "Command", "syntaxCat"]) =>
            {
                match args.get(2) {
                    Some(Syntax::Ident { val, .. }) => Some(val.clone()),
                    _ => None,
                }
            }
            _ => None,
        };
        if self.module_system
            && !public_parser
            && !public_macro
            && category.is_none()
            && (!self.implicit_init || !Self::is_local_declaration(syntax))
        {
            return Err(Self::module_phase_refusal());
        }
        if !public_parser
            && category.is_none()
            && let Some(prerequisites) = &self.local_prerequisites
        {
            prerequisites.clone()?;
        }
        if let Some(pending) = self.pending_macro_throw_check.take() {
            self.has_macro_throw_unsupported = match pending {
                PendingMacroThrowCheck::Environment(environment) => {
                    crate::imported_parsers::has_macro_throw_unsupported(&environment)
                }
                PendingMacroThrowCheck::Engine(engine) => {
                    crate::imported_parsers::checked_macro_throw_unsupported(&engine)
                }
            };
        }
        let has_macro_throw_unsupported = self.has_macro_throw_unsupported.clone();
        // Scoped quotations need checked raw coercions, the pinned MonadRef
        // dictionary and a generated producer. Only module macros require all
        // three unconditionally. Keep local template-only expansion closed.
        let scoped_quotations = self.module_system && public_macro;
        let primitive_error = std::cell::RefCell::new(None);
        // A deferred capability failure must not erase an older registration
        // when the parser compiler refuses the newly requested primitive.
        let previous_file = has_macro_throw_unsupported
            .is_err()
            .then(|| self.file.clone());
        let builtin = |name: &Name| match resolve(name) {
            Resolution::Global(resolved) => {
                if resolved == Name::from_components(["Pure", "pure"]) {
                    Some(MacroBuiltin::Pure)
                } else if scoped_quotations
                    && resolved == Name::from_components(["Lean", "withRef"])
                {
                    Some(MacroBuiltin::WithRef)
                } else if scoped_quotations
                    && resolved == Name::from_components(["Lean", "Syntax", "isMissing"])
                {
                    Some(MacroBuiltin::SyntaxIsMissing)
                } else if resolved == Name::from_components(["Lean", "Macro", "throwUnsupported"]) {
                    match &has_macro_throw_unsupported {
                        Ok(true) => Some(MacroBuiltin::ThrowUnsupported),
                        Ok(false) => None,
                        Err(error) => {
                            primitive_error.replace(Some(error.clone()));
                            None
                        }
                    }
                } else {
                    None
                }
            }
            Resolution::Unchecked => {
                // Preflight only constructs syntax; the admitted pass
                // must still resolve and validate the actual operation.
                if ["pure", "Pure.pure", "_root_.Pure.pure"]
                    .into_iter()
                    .any(|candidate| *name == Name::from_components(candidate.split('.')))
                {
                    Some(MacroBuiltin::Pure)
                } else if scoped_quotations
                    && ["withRef", "Lean.withRef", "_root_.Lean.withRef"]
                        .into_iter()
                        .any(|candidate| *name == Name::from_components(candidate.split('.')))
                {
                    Some(MacroBuiltin::WithRef)
                } else if scoped_quotations
                    && *name == Name::from_components(["Lean", "Syntax", "isMissing"])
                {
                    Some(MacroBuiltin::SyntaxIsMissing)
                } else {
                    [
                        "throwUnsupported",
                        "Macro.throwUnsupported",
                        "Lean.Macro.throwUnsupported",
                        "_root_.Lean.Macro.throwUnsupported",
                    ]
                    .into_iter()
                    .any(|candidate| *name == Name::from_components(candidate.split('.')))
                    .then_some(MacroBuiltin::ThrowUnsupported)
                }
            }
            _ => None,
        };
        let declaration = self
            .file
            .try_declare_with_macro_builtins(syntax, &builtin, &is_declared)
            .map_err(|error| match error {
                GrammarDeclarationError::DuplicateCategory(name) => {
                    EngineExecutionError::ScopeTransition {
                        message: format!(
                            "parser category `{}` has already been defined",
                            name.to_display_string()
                        ),
                    }
                }
                GrammarDeclarationError::NameSearchLimit { limit } => {
                    EngineExecutionError::SourceScopeLimit {
                        resource: "syntax declaration name search",
                        limit,
                    }
                }
                GrammarDeclarationError::Unsupported(feature) => {
                    EngineExecutionError::NotImplemented { feature }
                }
            });
        if let Some(error) = primitive_error.take() {
            self.file = previous_file.expect("only a failed primitive check records this error");
            return Err(error);
        }
        let declaration = declaration?;
        if self.module_system && !public_macro {
            // Only parser data can leave a module. Local expansions must not
            // turn a public parser into an unchecked exported macro function.
            self.export_native()?;
        }
        // Resolve only fresh clauses. Older fallbacks keep their definition-site
        // names and source buffers, even when this registration is in a new scope.
        let mut templates = Vec::new();
        let mut fresh_macro_cases = BTreeMap::<Name, usize>::new();
        for (kind, rule) in self.file.rules() {
            for (index, case) in rule.cases().enumerate() {
                if case.source.is_none() {
                    let count = fresh_macro_cases.entry(kind.clone()).or_default();
                    if self.module_system && public_macro && index != *count {
                        return Err(Self::module_phase_refusal());
                    }
                    *count += 1;
                    if macro_rules {
                        self.macro_warnings.extend(
                            crate::unused_variables::unused_macro_pattern_variables(case)
                                .into_iter()
                                .map(|mut binder| {
                                    binder.at = parsed
                                        .source_view()
                                        .to_original(fln_parse::BytePos(binder.at))
                                        .0;
                                    binder
                                }),
                        );
                    }
                    let resolve_quoted = |name: &Name| {
                        let mut resolution = resolve(name);
                        // `elabNotation` enables `quotPrecheck.allowSectionVars`
                        // for local notation (Lean/Elab/Notation.lean:153-158).
                        if is_notation_or_mixfix
                            && Self::is_local_declaration(syntax)
                            && let Resolution::SectionVariable {
                                precheck_allowed, ..
                            } = &mut resolution
                        {
                            *precheck_allowed = true;
                        }
                        resolution
                    };
                    let template = preresolve(case, &resolve_quoted, |node| {
                        if let Some(&index) = node.kind().and_then(|k| self.deprecated_kinds.get(k))
                            && let Some(at) = crate::linters::first_position(node)
                        {
                            self.quotation_deprecations.push((at, index));
                        }
                    })?;
                    templates.push((kind.clone(), index, template));
                }
            }
        }
        self.macro_warnings.sort_by_key(|binder| binder.at);
        let source: Arc<[u8]> = Arc::from(parsed.source_view().normalized().as_bytes());
        for (kind, index, template) in templates {
            self.file
                .set_rule_template(&kind, index, template, Arc::clone(&source));
            self.rule_sources.insert(kind, Arc::clone(&source));
        }
        self.declared_syntax = true;
        self.complete_parser_data &=
            public_parser || (self.module_system && (category.is_some() || public_macro));
        if self.module_system {
            self.declared_category = category;
        }
        // Notation, mixfix and macro commands also create an ordinary syntax
        // declaration before installing their expansion. Its fresh name was
        // chosen against this exact declaration world. Local syntax still
        // needs private source aliases before it can publish logical names.
        if !Self::is_local_declaration(syntax) {
            self.declared_parser = declaration
                .as_ref()
                .map(|declaration| self.parser_declaration(declaration))
                .transpose()?;
            if self.module_system
                && let Some(declaration) = &self.declared_parser
            {
                self.meta_parsers.insert(declaration.decl.clone());
            }
        }
        let collect_non_module_macro = !self.module_system
            && !Self::is_local_declaration(syntax)
            && (public_macro || is_notation_or_mixfix)
            && self
                .file
                .module_name()
                .is_some_and(|module| !module.is_anonymous());
        if (self.module_system && public_macro) || collect_non_module_macro {
            match self.collect_pending_macros(syntax, macro_rules, &fresh_macro_cases, &builtin) {
                Ok(()) => {}
                Err(EngineExecutionError::NotImplemented { .. }) if !self.module_system => {
                    self.pending_macros.clear();
                    self.pending_coercions.clear();
                    self.pending_kind_literals.clear();
                    self.pending_raw_results.clear();
                    self.pending_raw_input = false;
                }
                Err(error) => return Err(error),
            }
            if !self.module_system
                && is_notation_or_mixfix
                && let Some(module) = self.file.module_name()
                && !module.is_anonymous()
                && let Some(parser) = &self.declared_parser
                && let Some(unexpander) = self.file.unexpander_for(&parser.decl)
                && unexpander.items.is_some()
            {
                self.pending_unexpanders
                    .push((module.clone(), parser.decl.clone(), unexpander));
            }
        }
        self.declared_command = Some(parsed);
        if self.module_system {
            self.export_native()?;
        }
        Ok(true)
    }

    fn collect_pending_macros(
        &mut self,
        syntax: &Syntax,
        macro_rules: bool,
        fresh_macro_cases: &BTreeMap<Name, usize>,
        builtin: &impl Fn(&Name) -> Option<MacroBuiltin>,
    ) -> Result<(), EngineExecutionError> {
        let (coercions, mut registrations) = self
            .file
            .macro_command_requirements(syntax, builtin)
            .map_err(|feature| EngineExecutionError::NotImplemented { feature })?;
        self.pending_coercions = coercions.conversions;
        self.pending_kind_literals = coercions.kind_literals;
        self.pending_raw_results = coercions.raw_results;
        self.pending_raw_input = coercions.raw_input;
        if !macro_rules && let Some((key, 1)) = fresh_macro_cases.first_key_value() {
            registrations.push(fln_parse::extensions::MacroRuleRegistration {
                key: key.clone(),
                clauses: 1,
                uses_scalar_coercions: !self.pending_coercions.is_empty(),
                uses_raw_coercions: self.pending_raw_input || !self.pending_raw_results.is_empty(),
            });
        }
        if registrations.is_empty() || registrations.len() != fresh_macro_cases.len() {
            return Err(Self::module_phase_refusal());
        }
        let exported = self
            .file
            .export_native_for_replay()
            .map_err(Self::parser_data_error)?;
        let parsers: BTreeMap<_, _> = self
            .file
            .macro_key_declarations()
            .filter(|parser| macros::registration_key(parser))
            .map(|parser| (&parser.decl, parser))
            .collect();
        let module = self
            .file
            .module_name()
            .ok_or_else(Self::module_phase_refusal)?;
        for registration in registrations {
            let key = &registration.key;
            if fresh_macro_cases.get(key) != Some(&registration.clauses) {
                return Err(Self::module_phase_refusal());
            }
            let parser = parsers.get(key).ok_or(EngineExecutionError::NotImplemented {
                feature: "an exported macro_rules registration requires a registered native parser",
            })?;
            let rule = exported
                .rules
                .get(key)
                .ok_or(EngineExecutionError::NotImplemented {
                    feature: "an exported macro body outside the scalar quotation compiler",
                })?;
            let rule = macros::scalar_registration(key, rule.cases())?;
            if rule.cases().count() != registration.clauses {
                return Err(Self::module_phase_refusal());
            }
            let rule_scope = exported
                .rule_scopes
                .get(key)
                .and_then(|scopes| scopes.first())
                .cloned()
                .flatten();
            // The owner is chosen against the exact admitted predecessor in
            // admit_parser; this placeholder grants no publication authority.
            let proposed = SourceMacroDefinition {
                module: module.clone(),
                key_module: parser.module.clone(),
                declaration: parser.decl.clone(),
                key: key.clone(),
                scope: rule_scope,
                uses_scalar_coercions: registration.uses_scalar_coercions,
                uses_raw_coercions: registration.uses_raw_coercions,
                rule: Arc::clone(&rule),
            };
            macros::validate_shape(&proposed, MacroDeclarationLimits::default())?;
            self.pending_macros.push(proposed);
        }
        Ok(())
    }

    /// Apply a generated meta definition's explicit exposure attributes without
    /// changing the enclosing section. Both checked worlds must use this scope.
    pub(crate) fn parser_scope(
        &self,
        scope: &SourceScope,
    ) -> Result<SourceScope, EngineExecutionError> {
        if self.declared_category.is_some() {
            let mut effective = scope.clone();
            effective.expose_definitions = false;
            return Ok(effective);
        }
        if self.declared_parser.is_none() && (!self.module_system || self.pending_macros.is_empty())
        {
            return Ok(scope.clone());
        }
        let Some(parsed) = &self.declared_command else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "a generated parser must retain its declaring syntax",
            });
        };
        let Syntax::Node { kind, args, .. } = parsed.syntax() else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "a generated parser must come from a syntax command",
            });
        };
        // The pin's generated `meta def` does not inherit exposure from an
        // ordinary section. Meta sections are still refused by the source scope
        // parser, so only an explicit attribute can expose a parser body here.
        let mut effective = scope.clone();
        effective.expose_definitions = false;
        if FileGrammar::parser_choice_definition(parsed.syntax()).is_some() {
            return Ok(effective);
        }
        if *kind == Name::from_components(["Lean", "Parser", "Command", "syntaxAbbrev"])
            || SourceScope::explicit_parser_doc_source(parsed.syntax()).is_some()
        {
            return Ok(effective);
        }
        let attributes = args
            .get(1)
            .ok_or(EngineExecutionError::UnexpectedPublication {
                detail: "a generated parser must retain its declaring attributes",
            })?;
        if self.module_system
            && !self.pending_macros.is_empty()
            && fln_parse::extensions::notation_application_head(parsed.syntax()).is_some()
        {
            return scope.for_notation_attributes(attributes).map_err(|_| {
                EngineExecutionError::NotImplemented {
                    feature: "only global inherit_doc without arguments on generated notation parsers",
                }
            });
        }
        if *kind == Name::from_components(["Lean", "Parser", "Command", "syntax"]) {
            return scope.for_parser_attributes(attributes).map_err(|_| {
                EngineExecutionError::NotImplemented {
                    feature: "only global expose or no_expose attributes without arguments on generated source parser declarations",
                }
            });
        }
        if !matches!(attributes, Syntax::Node { kind, args, .. }
            if *kind == Name::from_components(["null"]) && args.is_empty())
        {
            return Err(EngineExecutionError::NotImplemented {
                feature: "attributes on generated source parser declarations",
            });
        }
        Ok(effective)
    }

    /// Produce the checked logical definition behind a source syntax declaration.
    /// Seed worlds without the parser algebra keep their native grammar path.
    /// Module parsers require the actual checked algebra and explicit meta
    /// provenance for parser references. Their caller publishes the public
    /// signature only after this private implementation has passed admission.
    pub(crate) fn admit_parser(
        &mut self,
        engine: &Engine,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &SourceScope,
    ) -> Result<Outcome<Option<DeclarationBatchAdmission>>, EngineExecutionError> {
        if let Some(category) = self.declared_category.clone() {
            return self.admit_category(&category, engine, options, limits, scope);
        }
        if self.declared_parser.is_none()
            && self.pending_macros.is_empty()
            && self.pending_unexpanders.is_empty()
        {
            return Ok(Outcome::Complete(None));
        }
        let mut candidates = Vec::new();
        if let Some(declaration) = &self.declared_parser {
            if !engine
                .environment()
                .contains(&Name::from_components(["Lean", "ParserDescr"]))
            {
                if self.module_system {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "module parser declarations require the checked ParserDescr algebra",
                    });
                }
                self.pending_macros.clear();
                self.pending_unexpanders.clear();
                return Ok(Outcome::Complete(None));
            }
            let Some(parsed) = &self.declared_command else {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "a generated parser must retain its declaring syntax",
                });
            };
            let Syntax::Node { kind, args, .. } = parsed.syntax() else {
                return Err(EngineExecutionError::UnexpectedPublication {
                    detail: "a generated parser must come from a syntax command",
                });
            };
            let abbreviation =
                *kind == Name::from_components(["Lean", "Parser", "Command", "syntaxAbbrev"]);
            if abbreviation
                && matches!(args.get(1), Some(Syntax::Node { args, .. })
                if args.iter().any(|value| value.kind()
                    == Some(&Name::from_components(["Lean", "Parser", "Command", "private"]))))
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "private source parser abbreviations require private declaration aliases",
                });
            }
            if self.module_system && abbreviation {
                let explicitly_public = matches!(args.get(1), Some(Syntax::Node { args, .. })
                if args.iter().any(|value| value.kind()
                    == Some(&Name::from_components(["Lean", "Parser", "Command", "public"]))));
                if !explicitly_public && !scope.public_declarations {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "private module parser abbreviations require private declaration aliases",
                    });
                }
            }
            let choice = FileGrammar::parser_choice_definition(parsed.syntax());
            if let Some((_, _, false)) = choice
                && !scope.public_declarations
            {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "private module parser choices require private declaration aliases",
                });
            }
            let written = if !abbreviation {
                match args.get(5) {
                    Some(Syntax::Node { args, .. }) => match args.as_slice() {
                        [Syntax::Node { args, .. }] => args.get(3),
                        _ => None,
                    },
                    _ => None,
                }
            } else {
                args.get(3)
            };
            let written = match (choice, written) {
                (Some((name, _, _)), _) => name.clone(),
                (_, Some(Syntax::Ident { val, .. })) => val.clone(),
                (_, None) if !abbreviation => {
                    // `elabSyntax` makes this generated identifier canonical.
                    // Preserve its already-qualified namespace while applying the
                    // same declaration and equation-name policy as a written name.
                    Name::from_components(["_root_"]).append_core(&declaration.decl)
                }
                _ => {
                    return Err(EngineExecutionError::UnexpectedPublication {
                        detail: "a generated parser must retain its source name",
                    });
                }
            };
            let mut public_scope = scope.clone();
            public_scope.public_declarations = true;
            let resolved = match crate::source_records::elaboration_outcome(
                fln_elab::source::scope::generated_definition_name(
                    &written,
                    engine.environment(),
                    limits.kernel,
                    &public_scope,
                ),
            )? {
                Outcome::Complete(name) => name,
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            };
            if resolved != declaration.decl {
                return Err(EngineExecutionError::NotImplemented {
                    feature: "source parser naming that differs from its checked declaration scope",
                });
            }
            let candidate = if self.module_system {
                let module = fln_parse::extensions::NativeSyntaxModule {
                    declarations: vec![Arc::clone(declaration)],
                    ..Default::default()
                };
                if !export::parser_dependencies(&module)?.is_subset(&self.meta_parsers) {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "module parser references require checked public meta parser provenance",
                    });
                }
                declarations::generate_with_meta(
                    declaration,
                    engine.environment(),
                    declarations::Limits::default(),
                    &self.meta_parsers,
                )?
            } else {
                declarations::generate(
                    declaration,
                    engine.environment(),
                    declarations::Limits::default(),
                )?
            };
            candidates.push(candidate);
        }
        let mut proposed_macros = Vec::new();
        if !self.pending_macros.is_empty() {
            // A prelude can define a local Lean.Macro alias without the
            // Lean.MacroM used for dictionary synthesis. In that case keep
            // ordinary source templates local. Modules still require validation.
            let has_macro_api = ["Macro", "MacroM"].iter().all(|name| {
                engine
                    .environment()
                    .contains(&Name::from_components(["Lean", *name]))
            });
            if self.module_system || has_macro_api {
                match self.prepare_pending_macros(engine, limits, scope) {
                    Ok(Outcome::Complete((macro_candidates, macro_defs))) => {
                        candidates.extend(macro_candidates);
                        proposed_macros = macro_defs;
                    }
                    Ok(Outcome::Inconclusive(reason)) => return Ok(Outcome::Inconclusive(reason)),
                    Ok(Outcome::InternalFault(fault)) => return Ok(Outcome::InternalFault(fault)),
                    Err(EngineExecutionError::NotImplemented { .. }) if !self.module_system => {}
                    Err(error) => return Err(error),
                }
            }
        }
        if !self.module_system
            && !self.pending_unexpanders.is_empty()
            && engine.environment().contains(&Name::from_components([
                "Lean",
                "PrettyPrinter",
                "Unexpander",
            ]))
        {
            let mut generated: BTreeSet<Name> = proposed_macros
                .iter()
                .map(|def| def.declaration.clone())
                .collect();
            for (module, syntax_kind, unexpander) in &self.pending_unexpanders {
                let unexpander_name = macros::unexpander_declaration_name(
                    module,
                    &unexpander.head,
                    &scope.namespace,
                    |name| {
                        let private =
                            Name::num(Name::from_components(["_private"]).append_core(module), 0)
                                .append_core(name);
                        engine.environment().contains(name)
                            || generated.contains(name)
                            || engine.environment().contains(&private)
                            || self
                                .declared_parser
                                .as_ref()
                                .is_some_and(|parser| *name == parser.decl)
                    },
                )?;
                match macros::generate_unexpander(
                    &unexpander_name,
                    syntax_kind,
                    unexpander,
                    engine.environment(),
                    MacroDeclarationLimits::default(),
                ) {
                    Ok(decl) => {
                        generated.insert(unexpander_name);
                        candidates.push(decl);
                    }
                    Err(EngineExecutionError::NotImplemented { .. }) => {}
                    Err(error) => return Err(error),
                }
            }
        }
        if candidates.is_empty() {
            self.pending_macros.clear();
            self.pending_unexpanders.clear();
            return Ok(Outcome::Complete(None));
        }
        match engine.admit_declarations(&candidates, options, limits)? {
            Outcome::Complete(admitted) => {
                if self.module_system {
                    self.own_macros.extend(proposed_macros.iter().cloned());
                    self.pending_macros = proposed_macros;
                } else {
                    self.pending_macros.clear();
                    self.pending_unexpanders.clear();
                }
                Ok(Outcome::Complete(Some(admitted)))
            }
            Outcome::Inconclusive(reason) => Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => Ok(Outcome::InternalFault(fault)),
        }
    }

    fn prepare_pending_macros(
        &self,
        engine: &Engine,
        limits: EngineAdmissionLimits,
        scope: &SourceScope,
    ) -> Result<Outcome<PreparedMacros>, EngineExecutionError> {
        match macros::validate_selection(engine.environment(), scope, limits.kernel)? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        match macros::validate_coercions(
            engine.environment(),
            scope,
            limits.kernel,
            &self.pending_coercions,
        )? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        match macros::validate_kinds(
            engine.environment(),
            scope,
            limits.kernel,
            &self.pending_kind_literals,
        )? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        match macros::validate_raw(
            engine.environment(),
            scope,
            limits.kernel,
            &self.pending_raw_results,
            self.pending_raw_input,
        )? {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        }
        let mut macro_candidates = Vec::with_capacity(self.pending_macros.len());
        let mut proposed_macros = Vec::with_capacity(self.pending_macros.len());
        let mut generated = BTreeSet::new();
        for pending in &self.pending_macros {
            let module = &pending.module;
            let macro_name =
                macros::declaration_name(module, &pending.key, &scope.namespace, |name| {
                    let private =
                        Name::num(Name::from_components(["_private"]).append_core(module), 0)
                            .append_core(name);
                    engine.environment().contains(name)
                        || generated.contains(name)
                        || engine.environment().contains(&private)
                        || self
                            .declared_parser
                            .as_ref()
                            .is_some_and(|parser| *name == parser.decl)
                })?;
            generated.insert(macro_name.clone());
            let definition = SourceMacroDefinition {
                declaration: macro_name,
                ..pending.clone()
            };
            macro_candidates.push(generate_source_macro(
                &definition,
                engine.environment(),
                MacroDeclarationLimits::default(),
            )?);
            proposed_macros.push(definition);
        }
        Ok(Outcome::Complete((macro_candidates, proposed_macros)))
    }

    fn admit_category(
        &mut self,
        category: &Name,
        engine: &Engine,
        options: &KVMap,
        limits: EngineAdmissionLimits,
        scope: &SourceScope,
    ) -> Result<Outcome<Option<DeclarationBatchAdmission>>, EngineExecutionError> {
        let Some(module) = &scope.private_module else {
            return Err(EngineExecutionError::UnexpectedPublication {
                detail: "a module category must retain its source module identity",
            });
        };
        // Bound the raw category name before source name resolution traverses
        // it, and require the checked marker algebra before either companion.
        let marker = categories::definition(
            category,
            engine.environment(),
            declarations::Limits::default(),
        )?;
        let mut public_scope = scope.clone();
        public_scope.public_declarations = true;
        let quotation_name = match crate::source_records::elaboration_outcome(
            fln_elab::source::scope::generated_definition_name(
                &Name::str(category.clone(), "quot"),
                engine.environment(),
                limits.kernel,
                &public_scope,
            ),
        )? {
            Outcome::Complete(name) => name,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let quotation = categories::quotation(module, &quotation_name, category)?;
        for name in [&quotation.decl, &marker.base.name] {
            let written = Name::from_components(["_root_"]).append_core(name);
            match crate::source_records::elaboration_outcome(
                fln_elab::source::scope::generated_definition_name(
                    &written,
                    engine.environment(),
                    limits.kernel,
                    &public_scope,
                ),
            )? {
                Outcome::Complete(actual) if actual == *name => {}
                Outcome::Complete(_) => {
                    return Err(EngineExecutionError::NotImplemented {
                        feature: "source category naming differs from its checked declaration scope",
                    });
                }
                Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
                Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
            }
        }
        let parser = declarations::generate_with_meta(
            &quotation,
            engine.environment(),
            declarations::Limits::default(),
            &self.meta_parsers,
        )?;
        let position = self
            .file
            .export_native_for_replay()
            .map_err(Self::parser_data_error)?
            .declarations
            .len();
        let candidates = [parser, fln_kernel::Declaration::Defn(marker)];
        let admitted = match engine.admit_declarations(&candidates, options, limits)? {
            Outcome::Complete(admitted) => admitted,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        self.meta_parsers.insert(categories::owner(category));
        self.meta_parsers.insert(quotation.decl.clone());
        self.category_quotations
            .push((position, Arc::new(quotation)));
        Ok(Outcome::Complete(Some(admitted)))
    }

    /// The syntax just registered, parsed before it could change its own grammar. Linters
    /// must read this tree, not parse the command again under its newly installed syntax.
    pub(crate) fn declared_command(&self) -> Option<&fln_parse::ParsedSourceCommand> {
        self.declared_command.as_ref()
    }

    /// Warnings for the last successful macro registration. Imported and older
    /// fallback clauses have their own source buffers and are never linted again.
    pub(crate) fn macro_warnings(
        &self,
        options: &fln_core::options::KVMap,
    ) -> &[crate::unused_variables::UnusedBinder] {
        if crate::unused_variables::lint_macro_pattern_variables(options) {
            &self.macro_warnings
        } else {
            &[]
        }
    }

    /// `#check id` first asks for the signature of an existing global, before
    /// entering term elaboration or its macros (`elabCheckCore`). An unknown
    /// identifier still takes the normal atom-macro expansion path.
    pub(crate) fn expand_syntax(
        &mut self,
        syntax: &Syntax,
    ) -> Result<Syntax, fln_parse::NatDefinitionParseError> {
        self.file.expand(syntax).map_err(|_| {
            fln_parse::NatDefinitionParseError::OutsideSeedGrammar {
                at: fln_parse::BytePos(0),
                expected: fln_parse::NatDefinitionExpectation::ScalarValue,
            }
        })
    }

    pub(crate) fn expand_command(
        parsed: fln_parse::ParsedSourceCommand,
        resolve: impl Fn(&Name) -> Resolution,
    ) -> Result<fln_parse::ParsedSourceCommand, fln_parse::NatDefinitionParseError> {
        if parsed.kind() == fln_parse::SourceCommandKind::Check
            && parsed.query_is_identifier()
            && let Syntax::Node { kind, args, .. } = parsed.syntax()
            && *kind == Name::from_components(["Lean", "Parser", "Command", "check"])
            && let Some(Syntax::Ident { val, .. }) = args.get(1)
            && matches!(
                resolve(val),
                Resolution::Global(_) | Resolution::Constructor(_)
            )
        {
            return Ok(parsed);
        }
        parsed.expanded()
    }
}

/// A resumed grammar must not reuse the hygiene of an admitted declaration.
/// Read only real constant names; imported templates do not fabricate a scope
/// journal. Bound scanning and scope decoding before allocating parsed names.
fn reserve_admitted_macro_scopes(
    environment: &Environment,
    file: &mut FileGrammar,
) -> Result<(), EngineExecutionError> {
    const MAX_WORK: usize = 64 * 1024 * 1024;
    const MAX_COMPONENTS: usize = 4096;
    let mut work = 0_usize;
    let mut highest = 0_u64;
    let limit = || EngineExecutionError::SourceScopeLimit {
        resource: "admitted declaration macro-scope initialization",
        limit: MAX_WORK,
    };
    let malformed = || EngineExecutionError::NotImplemented {
        feature: "an admitted declaration with malformed macro scopes",
    };
    let depth_limit = || EngineExecutionError::SourceScopeLimit {
        resource: "admitted declaration macro-scope name components",
        limit: MAX_COMPONENTS,
    };
    let inspect_hygienic =
        |name: &Name, work: &mut usize, highest: &mut u64| -> Result<(), EngineExecutionError> {
            let mut cursor = name.clone();
            let mut depth = 0;
            while !cursor.is_anonymous() {
                depth += 1;
                if depth > MAX_COMPONENTS {
                    return Err(depth_limit());
                }
                if cursor.component_overflowed() {
                    return Err(malformed());
                }
                let weight = match cursor.leaf_view() {
                    fln_core::name::LeafView::Str(part) => part.len().saturating_add(1),
                    _ => 1,
                };
                *work = work
                    .checked_add(weight)
                    .filter(|used| *used <= MAX_WORK)
                    .ok_or_else(limit)?;
                cursor = cursor.parent();
            }
            let scopes =
                fln_syntax::hygiene::extract_macro_scopes(name).map_err(|_| malformed())?;
            if scopes.review() != *name {
                return Err(malformed());
            }
            *highest = scopes.scopes.into_iter().fold(*highest, u64::max);
            Ok(())
        };
    let inspect_name =
        |name: &Name, work: &mut usize, highest: &mut u64| -> Result<(), EngineExecutionError> {
            *work = work
                .checked_add(1)
                .filter(|used| *used <= MAX_WORK)
                .ok_or_else(limit)?;
            let mut suffix = name.clone();
            let mut suffix_depth = 0;
            while matches!(suffix.leaf_view(), fln_core::name::LeafView::Num(_)) {
                suffix_depth += 1;
                if suffix_depth > MAX_COMPONENTS {
                    return Err(depth_limit());
                }
                *work = work
                    .checked_add(1)
                    .filter(|used| *used <= MAX_WORK)
                    .ok_or_else(limit)?;
                suffix = suffix.parent();
            }
            if suffix.leaf_view() != fln_core::name::LeafView::Str("_hyg") {
                return Ok(());
            }
            inspect_hygienic(name, work, highest)
        };
    if environment.has_base_layer() {
        for name in environment.delta_constant_names() {
            inspect_name(name, &mut work, &mut highest)?;
        }
        let remaining_work = MAX_WORK.saturating_sub(work);
        if let Some(scan) = environment.scan_base_hygienic_names(remaining_work, MAX_COMPONENTS) {
            let scan = scan.map_err(|err| match err {
                fln_env::base_layer::BaseHygienicScanError::WorkLimit => limit(),
                fln_env::base_layer::BaseHygienicScanError::DepthLimit => depth_limit(),
            })?;
            work = work
                .checked_add(scan.suffix_work)
                .filter(|used| *used <= MAX_WORK)
                .ok_or_else(limit)?;
            for name in &scan.hygienic_names {
                inspect_hygienic(name, &mut work, &mut highest)?;
            }
        } else {
            work = 0;
            highest = 0;
            for name in environment.constant_names() {
                inspect_name(name, &mut work, &mut highest)?;
            }
        }
    } else {
        for name in environment.constant_names() {
            inspect_name(name, &mut work, &mut highest)?;
        }
    }
    file.reserve_macro_scopes_through(highest)
        .map_err(|feature| EngineExecutionError::NotImplemented { feature })
}

/// What a template's identifier names where the notation is declared.
pub(crate) enum Resolution {
    /// Exactly this declaration.
    Global(Name),
    /// A constructor, whose bare use in a match pattern is not a variable.
    Constructor(Name),
    /// Known declarations in the order the term elaborator tries them.
    Overloaded(Vec<Name>),
    /// A lexical section parameter, with the global interpretations the pin
    /// retains alongside its unique identity (`Lean/Elab/Quotation.lean:132-139`).
    SectionVariable {
        identity: Name,
        fields: Vec<String>,
        /// Global candidates in the elaborator's order, as for `Overloaded`.
        globals: Vec<(Name, Vec<String>)>,
        /// Ordinary notation needs a global interpretation at quotation
        /// precheck; local notation explicitly permits a section-only name.
        precheck_allowed: bool,
    },
    /// Nothing: the quotation precheck refuses the notation.
    Nothing,
    /// The scope tables could not be read.
    Undetermined,
    /// Not resolved here: the preflight, which parses and elaborates nothing.
    Unchecked,
}

/// Structural name components, including an exact match. A quoted identifier
/// containing a dot is one component and cannot capture a similarly spelled root.
fn name_has_prefix(name: &Name, prefix: &Name) -> bool {
    if prefix.is_anonymous() {
        return false;
    }
    let mut candidate = name.clone();
    while !candidate.is_anonymous() {
        if &candidate == prefix {
            return true;
        }
        candidate = candidate.parent();
    }
    false
}

/// Name resolution as the elaborator resolves a global (`resolveGlobalName`, with the
/// environment's aliases and protected names) in `scope`.
pub(crate) fn resolver<'e>(
    environment: &'e Environment,
    scope: &'e SourceScope,
) -> impl Fn(&Name) -> Resolution + 'e {
    let tables = fln_elab::aliases::AliasTable::read(environment)
        .ok()
        .zip(fln_elab::protected_names::ProtectedNames::read(environment).ok());
    move |name| {
        let Some((aliases, protected)) = &tables else {
            return Resolution::Undetermined;
        };
        if let Some((identity, fields)) = scope.variables.quotation_capture(name) {
            // `resolveGlobalName` retains the first successful prefix and its
            // field suffix (Lean/ResolveName.lean:194-217). Those globals remain
            // in the quotation even while the captured section variable wins.
            let mut prefix = name.clone();
            let mut suffix = Vec::new();
            let globals = loop {
                match scope.resolve_with_aliases(
                    &prefix,
                    |candidate| environment.contains(candidate),
                    aliases,
                    protected,
                ) {
                    Ok(Some(global)) => {
                        suffix.reverse();
                        break vec![(global, suffix)];
                    }
                    Err(fln_elab::source::scope::ScopeError::Ambiguous(_, candidates)) => {
                        suffix.reverse();
                        break candidates
                            .into_iter()
                            .map(|candidate| (candidate, suffix.clone()))
                            .collect();
                    }
                    Ok(None) => {}
                    Err(_) => return Resolution::Undetermined,
                }
                let fln_core::name::LeafView::Str(field) = prefix.leaf_view() else {
                    break Vec::new();
                };
                suffix.push(field.to_owned());
                prefix = prefix.parent();
                if prefix.is_anonymous() {
                    break Vec::new();
                }
            };
            return Resolution::SectionVariable {
                identity,
                fields,
                precheck_allowed: !globals.is_empty(),
                globals,
            };
        }
        match scope.resolve_with_aliases(
            name,
            |candidate| environment.contains(candidate),
            aliases,
            protected,
        ) {
            Ok(Some(global)) => {
                if matches!(
                    environment.find(&global),
                    Some(fln_env::constants::ConstantInfo::Ctor(_))
                ) {
                    Resolution::Constructor(global)
                } else {
                    Resolution::Global(global)
                }
            }
            Ok(None) => Resolution::Nothing,
            Err(fln_elab::source::scope::ScopeError::Ambiguous(_, candidates)) => {
                Resolution::Overloaded(candidates)
            }
            Err(_) => Resolution::Undetermined,
        }
    }
}

/// Whether `command` holds a declaring keyword as a word: a cheap filter, so every other command
/// is parsed once, by the path that admits it.
pub(super) fn may_declare(command: &[u8]) -> bool {
    const KEYWORDS: [&[u8]; 12] = [
        b"meta",
        b"deprecated_syntax",
        b"syntax",
        b"notation",
        b"infix",
        b"infixl",
        b"infixr",
        b"prefix",
        b"postfix",
        b"declare_syntax_cat",
        b"macro",
        b"macro_rules",
    ];
    let word =
        |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'.' || byte >= 0x80;
    let mut at = 0;
    while at < command.len() {
        if word(command[at]) {
            let start = at;
            while at < command.len() && word(command[at]) {
                at += 1;
            }
            if KEYWORDS.contains(&&command[start..at]) {
                return true;
            }
        } else {
            at += 1;
        }
    }
    false
}
