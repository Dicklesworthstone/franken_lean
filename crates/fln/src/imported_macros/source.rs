//! Imported node macros on source declarations, custom commands, anonymous examples,
//! `#check` and raw `#eval`.
//!
//! Standalone calls use the native parser. Module sessions also consume the
//! receipt-bound parser product installed by the source driver. That product
//! is closed parser-description data, and a standalone embedding registry
//! supplies no imported grammar. Custom commands must expand to a named
//! declaration, anonymous example or supported atomic mutual group. The prepared registry owns the
//! expansion pass. Active quoted source templates join that same registry;
//! no separate template pass runs before it or replays its results.
//! The resulting native Syntax enters the same elaborator
//! and dual-check admission as `Engine::check_source_command`; raw evaluations
//! then use the ordinary compiler, codec and Golem execution path.
//!
//! Compound-node expansion follows `Lean.expandMacros`, including its tactic
//! boundary. Owned file and module sessions defer atomic nodes to a runtime
//! provider at actual term and literal-pattern visits, preserving declaration
//! and binder names, universe levels and projection indices. Generated terms
//! and tactic expansions use that same provider. Literal-pattern replacements
//! enter the ordinary constructor/record pattern compiler, with one retained
//! expansion shared by decision lowering and pattern-typing checks.
//! Standalone APIs and borrowed lookup/cancellation overrides retain an
//! explicit refusal at these boundaries rather than extending borrowed
//! authority lifetimes.

use super::lookup::EnvironmentMacroLookup;
mod hygiene;
use super::registrations::{
    MacroAttempt, MacroDispatchInvocation, MacroRegistrationError, MacroTreeLimits,
    MacroTreeResult, MacroTreeUsage, RegisteredMacros,
};
use super::tactics::ImportedTactics;
use super::{MacroContext, MacroExecutionError, MacroState};
use crate::source_check::{SourceCheckError, SourceCheckLimits, SourceFileCheck};
use crate::{
    DefinitionExecution, Engine, EngineAdmissionLimits, EngineExecutionError,
    EngineExecutionLimits, SourceCheck, SourceDeclarationAdmission,
};
use fln_core::diag::ResourceReason;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::{Inconclusive, Outcome, ResourceUsage};
use fln_parse::{ParsedSourceCommand, SourceCommandKind};
use fln_syntax::source::SourceText;
use fln_syntax::tree::Syntax;
use fln_syntax::view::SourceView;
use fln_vm::interpreter::{CancellationProbe, ExecutionUsage};
use fln_vm::macro_native::MacroLookup;
use std::sync::Arc;

/// Explicit invocation state and ceilings for one source query. Reuse an
/// immutable registry or one of its scoped successors; no activation escapes
/// into another query.
pub struct SourceMacroInvocation<'a> {
    pub registry: &'a RegisteredMacros,
    pub context: &'a MacroContext,
    pub state: MacroState,
    /// Optional native read-only lookup override for this invocation. When it
    /// is absent, the Engine binds its own immutable environment, source module,
    /// and current namespace. An override is passed unchanged to every fallback,
    /// nested expansion and sibling and is never retained by the registry.
    pub lookup: Option<&'a dyn MacroLookup>,
    pub limits: MacroTreeLimits,
    pub cancellation: Option<&'a dyn CancellationProbe>,
}

#[derive(Debug)]
pub enum SourceMacroError {
    Binding(Box<MacroRegistrationError>),
    ParserBinding(Box<crate::imported_parsers::ParserRegistrationError>),
    Execution(Box<MacroExecutionError>),
    Frontend(Box<EngineExecutionError>),
    Diagnostic {
        module: Name,
        declaration: Name,
        reference: Box<Syntax>,
        message: String,
    },
    AtomicExpansion {
        kind: Name,
    },
    ChoiceExpansion {
        kind: Name,
    },
    TacticExpansion {
        kind: Name,
    },
    SyntaxDeclaration {
        kind: Name,
    },
    EvaluationRequired,
    DeclarationRequired,
    CommandDeclarationRequired,
    ExampleRequired,
    ScopeControl {
        kind: Name,
    },
}

impl std::fmt::Display for SourceMacroError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Binding(error) => write!(f, "source macro binding: {error}"),
            Self::ParserBinding(error) => write!(f, "source parser binding: {error}"),
            Self::Execution(error) => write!(f, "source macro execution: {error}"),
            Self::Frontend(error) => write!(f, "{error}"),
            Self::Diagnostic {
                module,
                declaration,
                message,
                ..
            } => write!(
                f,
                "macro {} from {}: {message}",
                declaration.to_display_string(),
                module.to_display_string()
            ),
            Self::AtomicExpansion { kind } => write!(
                f,
                "source macro adapter requires term elaborator dispatch for atomic kind {}",
                kind.to_display_string()
            ),
            Self::ChoiceExpansion { kind } => write!(
                f,
                "source macro adapter requires transactional term dispatch inside a parser choice for kind {}",
                kind.to_display_string()
            ),
            Self::TacticExpansion { kind } => write!(
                f,
                "source macro adapter requires tactic evaluator dispatch for kind {}",
                kind.to_display_string()
            ),
            Self::SyntaxDeclaration { kind } => write!(
                f,
                "native source syntax declaration requires generated-reference macro dispatch for atomic kind {}",
                kind.to_display_string()
            ),
            Self::EvaluationRequired => {
                write!(f, "source macro evaluation requires one #eval or #eval!")
            }
            Self::DeclarationRequired => {
                write!(f, "source macro admission requires one named declaration")
            }
            Self::CommandDeclarationRequired => {
                write!(
                    f,
                    "source command macro requires a declaration, anonymous example or mutual group"
                )
            }
            Self::ExampleRequired => {
                write!(f, "source macro checking requires an anonymous example")
            }
            Self::ScopeControl { kind } => write!(
                f,
                "source macro adapter cannot apply an expanded scope control of kind {}",
                kind.to_display_string()
            ),
        }
    }
}

impl std::error::Error for SourceMacroError {}

impl SourceMacroError {
    pub(crate) fn into_execution_error(self) -> EngineExecutionError {
        EngineExecutionError::ImportedMacro {
            disposition: self.disposition(),
            message: self.to_string(),
        }
    }

    pub(crate) fn disposition(&self) -> (&'static str, bool, u8) {
        match self {
            Self::Frontend(error) => crate::source_check::classify(error),
            Self::Binding(error) if error.is_resource() => ("resource", false, 3),
            Self::ParserBinding(error) if error.is_resource() => ("resource", false, 3),
            Self::Execution(error)
                if matches!(error.as_ref(),
                MacroExecutionError::Compile(error) if error.is_resource()) =>
            {
                ("resource", false, 3)
            }
            Self::Diagnostic { .. } => ("macro", false, 1),
            _ => ("capability", false, 5),
        }
    }
}

/// A complete source check or a typed stop, together with the macro work that
/// actually ran. No successor environment is published. State is returned only
/// when both expansion and the ordinary source check completed successfully.
#[derive(Debug)]
pub struct SourceMacroCheck {
    pub outcome: Outcome<Result<SourceCheck, SourceMacroError>>,
    pub state: Option<MacroState>,
    pub attempts: Vec<MacroAttempt>,
    pub completed_vm_usage: ExecutionUsage,
}

/// Expanded source and the ordinary Engine execution, including its admission
/// observations, canonical FLBC and Golem's typed exit. As with ordinary #eval,
/// the generated unsafe declaration is quarantined: this is not a body-checked
/// proof or a safe logical declaration. The input Engine is
/// immutable; only this result retains the generated declaration's successor.
#[derive(Debug)]
pub struct SourceMacroEvaluationResult {
    pub parsed: ParsedSourceCommand,
    pub execution: DefinitionExecution,
}

/// Raw evaluation with an explicit imported macro table. A completed execution
/// may carry a non-returning VM exit; only a normal return publishes macro state.
#[derive(Debug)]
pub struct SourceMacroEvaluation {
    pub outcome: Outcome<Result<SourceMacroEvaluationResult, SourceMacroError>>,
    pub state: Option<MacroState>,
    pub attempts: Vec<MacroAttempt>,
    pub completed_vm_usage: ExecutionUsage,
}

/// Original source metadata and the ordinary declaration-admission receipts.
/// The successor includes attributes and separately checked local helpers, as
/// on `Engine::admit_source_declaration`. Inspect its actual checker ground:
/// safe definitions are body-checked, while unsafe declarations are quarantined.
#[derive(Debug)]
pub struct SourceMacroAdmissionResult {
    pub parsed: ParsedSourceCommand,
    pub admission: SourceDeclarationAdmission,
}

/// A named declaration produced by imported macros, or a typed stop. A failed
/// expansion/admission exposes neither an Engine successor nor macro state.
#[derive(Debug)]
pub struct SourceMacroAdmission {
    pub outcome: Outcome<Result<SourceMacroAdmissionResult, SourceMacroError>>,
    pub state: Option<MacroState>,
    pub attempts: Vec<MacroAttempt>,
    pub completed_vm_usage: ExecutionUsage,
}

/// An admission-only file batch and its actual macro work. A failed command
/// exposes neither the successful prefix's Engine nor a successor MacroState.
#[derive(Debug)]
pub struct SourceMacroFileCheck {
    pub outcome: Outcome<Result<SourceFileCheck, SourceCheckError>>,
    pub state: Option<MacroState>,
    pub attempts: Vec<MacroAttempt>,
    pub completed_vm_usage: ExecutionUsage,
    pub tree_usage: MacroTreeUsage,
}

struct Progress {
    state: Option<MacroState>,
    attempts: Vec<MacroAttempt>,
    usage: ExecutionUsage,
    tree_usage: MacroTreeUsage,
}

/// One private transaction across all files. Lexical registry activation lives
/// in the ordinary scope stack; state and work allowances survive scope exits
/// and file boundaries and are returned only with a complete checked batch.
pub(crate) struct FileSession<'a> {
    registry: &'a RegisteredMacros,
    parsers: crate::imported_parsers::SourceParserProjection,
    context: &'a MacroContext,
    hygiene: Option<hygiene::CommandHygiene>,
    state: MacroState,
    lookup: Option<&'a dyn MacroLookup>,
    limits: MacroTreeLimits,
    cancellation: Option<&'a dyn CancellationProbe>,
    progress: Progress,
    tactics: Option<Arc<ImportedTactics>>,
    templates: fln_parse::extensions::TemplateSnapshot,
}

/// Internal observations consumed by a containing file/module transaction.
/// The caller must withhold state until its complete admission transaction
/// succeeds; attempts and usage remain observable on any typed stop.
pub(crate) struct FileSessionReport {
    pub(crate) state: MacroState,
    pub(crate) attempts: Vec<MacroAttempt>,
    pub(crate) completed_vm_usage: ExecutionUsage,
    pub(crate) tree_usage: MacroTreeUsage,
}

/// One expanded command for the ordinary source executor. The parser's
/// original source view remains attached; execution never prints/reparses an
/// expansion or invokes a macro a second time for admission.
pub(crate) enum ProgramCommandSyntax {
    Single(Box<ParsedSourceCommand>),
    Mutual(Vec<Syntax>),
    Deriving(Syntax),
}

impl ProgramCommandSyntax {
    pub(crate) fn from_expanded_command(
        parsed: ParsedSourceCommand,
    ) -> Result<Self, SourceMacroError> {
        if fln_parse::command_scope::mutual::syntax_members(parsed.syntax()).is_some() {
            parsed
                .into_mutual()
                .map(Self::Mutual)
                .ok_or(SourceMacroError::CommandDeclarationRequired)
        } else {
            Ok(Self::Single(Box::new(parsed)))
        }
    }

    pub(crate) fn syntaxes(&self) -> Vec<&Syntax> {
        match self {
            Self::Single(parsed) => vec![parsed.syntax()],
            Self::Mutual(members) => members.iter().collect(),
            Self::Deriving(syntax) => vec![syntax],
        }
    }

    pub(crate) fn into_scoped(
        self,
    ) -> Result<crate::source_records::ScopedCommandSyntax, EngineExecutionError> {
        match self {
            Self::Mutual(members) => {
                Ok(crate::source_records::ScopedCommandSyntax::Mutual(members))
            }
            Self::Single(parsed) => scoped_command(*parsed),
            Self::Deriving(syntax) => {
                Ok(crate::source_records::ScopedCommandSyntax::Deriving(syntax))
            }
        }
    }
}

pub(crate) fn scoped_command(
    parsed: ParsedSourceCommand,
) -> Result<crate::source_records::ScopedCommandSyntax, EngineExecutionError> {
    use crate::source_records::ScopedCommandSyntax;
    if fln_elab::source::deriving::is_command(parsed.syntax()) {
        return Ok(ScopedCommandSyntax::Deriving(parsed.syntax().clone()));
    }
    ScopedCommandSyntax::from_declaration(parsed)
        .ok_or_else(|| SourceMacroError::DeclarationRequired.into_execution_error())
}

impl<'a> FileSession<'a> {
    pub(crate) fn new(invocation: SourceMacroInvocation<'a>) -> Self {
        Self {
            registry: invocation.registry,
            parsers: crate::imported_parsers::SourceParserProjection::default(),
            context: invocation.context,
            hygiene: None,
            state: invocation.state,
            lookup: invocation.lookup,
            limits: invocation.limits,
            cancellation: invocation.cancellation,
            tactics: None,
            templates: fln_parse::extensions::TemplateSnapshot::default(),
            progress: Progress {
                state: None,
                attempts: Vec::new(),
                usage: ExecutionUsage {
                    steps: 0,
                    system_polls: 0,
                    peak_stack_depth: 0,
                },
                tree_usage: MacroTreeUsage::default(),
            },
        }
    }

    pub(crate) fn enable_command_hygiene(&mut self, module: Name) {
        self.hygiene = Some(hygiene::CommandHygiene::new(
            module,
            self.context,
            &mut self.state,
        ));
    }

    fn active_context(&self) -> &MacroContext {
        self.hygiene
            .as_ref()
            .map_or(self.context, hygiene::CommandHygiene::active_context)
    }

    /// Stage 1 of the pin frontend's two-stage `withInitQuotContext`
    /// (`Command.lean:605-642`). Call inside `grammar.enter(...)` on each
    /// top-level source command (never on nested steps synthesized by `in`).
    pub(crate) fn observe_top_level_command(&mut self, source: &[u8]) -> Outcome<()> {
        match self.collect_tactics() {
            Outcome::Complete(()) => {}
            other => return other,
        }
        if let Some(hygiene) = &mut self.hygiene {
            hygiene.finish_command(&mut self.state);
            hygiene.enter_quot_context(hygiene::command_quot_hint(source), &mut self.state);
        }
        Outcome::Complete(())
    }

    fn enter_declaration_hygiene(&mut self, syntax: &Syntax) -> Outcome<()> {
        match self.collect_tactics() {
            Outcome::Complete(()) => {}
            other => return other,
        }
        if let Some(hygiene) = &mut self.hygiene {
            hygiene.enter_quot_context(hygiene::declaration_quot_hint(syntax), &mut self.state);
        }
        Outcome::Complete(())
    }

    fn enter_mutual_hygiene(&mut self, members: &[Syntax]) -> Outcome<()> {
        match self.collect_tactics() {
            Outcome::Complete(()) => {}
            other => return other,
        }
        if let Some(hygiene) = &mut self.hygiene {
            hygiene.enter_quot_context(hygiene::mutual_quot_hint(members), &mut self.state);
        }
        Outcome::Complete(())
    }

    fn has_root_macro(&self, registry: &RegisteredMacros, syntax: &Syntax) -> bool {
        let Some(kind) = syntax.kind() else {
            return false;
        };
        self.templates.rules.contains_key(kind) || registry.declarations(kind).next().is_some()
    }

    pub(crate) fn finish(mut self) -> (Outcome<()>, FileSessionReport) {
        let outcome = self.collect_tactics();
        if matches!(outcome, Outcome::Complete(()))
            && let Some(hygiene) = &mut self.hygiene
        {
            hygiene.finish_command(&mut self.state);
        }
        (
            outcome,
            FileSessionReport {
                state: self.state,
                attempts: self.progress.attempts,
                completed_vm_usage: self.progress.usage,
                tree_usage: self.progress.tree_usage,
            },
        )
    }

    fn collect_tactics(&mut self) -> Outcome<()> {
        let Some(tactics) = self.tactics.take() else {
            return Outcome::Complete(());
        };
        let report = match tactics.take_report() {
            Ok(report) => report,
            Err(fln_elab::tactic_macros::TacticMacroError::Inconclusive(reason)) => {
                return Outcome::Inconclusive(*reason);
            }
            Err(fln_elab::tactic_macros::TacticMacroError::InternalFault(fault)) => {
                return Outcome::InternalFault(fault);
            }
            Err(error) => {
                return Outcome::InternalFault(fln_core::outcome::InternalFault::new(
                    "FL-INV-07",
                    format!("unexpected tactic macro reporting error: {error}"),
                ));
            }
        };
        self.state = report.state;
        match self.record(Progress {
            state: None,
            attempts: report.attempts,
            usage: report.vm_usage,
            tree_usage: report.tree_usage,
        }) {
            Ok(()) => Outcome::Complete(()),
            Err(reason) => Outcome::Inconclusive(reason),
        }
    }

    /// Only owned, default engine lookup authority may cross into SourceScope.
    /// A borrowed override continues using the explicit runtime refusal from
    /// expansion preflight; it is never dropped or given a longer lifetime.
    pub(crate) fn bind_tactics(
        &mut self,
        registry: &RegisteredMacros,
        source: &[u8],
        scope: &mut fln_elab::source::scope::SourceScope,
    ) -> Outcome<Result<(), SourceMacroError>> {
        // Never retain another command's owned provider when this invocation
        // has a borrowed capability or stops while reporting previous work.
        scope.tactic_macros = None;
        match self.collect_tactics() {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        }
        if self.lookup.is_some() || self.cancellation.is_some() {
            return Outcome::Complete(Ok(()));
        }
        let view = match source_view(source) {
            Ok(view) => view,
            Err(error) => return Outcome::Complete(Err(error)),
        };
        let registry = match self.template_registry(registry, scope) {
            Ok(registry) => registry,
            Err(error) => return Outcome::Complete(Err(error)),
        };
        let runtime = Arc::new(ImportedTactics::new(
            registry,
            view.normalized().clone(),
            self.active_context().clone(),
            self.state.clone(),
            self.remaining_limits(),
        ));
        scope.tactic_macros = Some(fln_elab::tactic_macros::TacticMacroProvider(
            runtime.clone(),
        ));
        self.tactics = Some(runtime);
        Outcome::Complete(Ok(()))
    }

    pub(crate) fn registry(&self) -> RegisteredMacros {
        self.registry.clone()
    }

    pub(crate) fn set_parsers(&mut self, parsers: crate::imported_parsers::SourceParserProjection) {
        self.parsers = parsers;
    }

    pub(crate) fn parsers(&self) -> &crate::imported_parsers::SourceParserProjection {
        &self.parsers
    }

    pub(crate) fn set_templates(&mut self, templates: fln_parse::extensions::TemplateSnapshot) {
        self.templates = templates;
    }

    fn template_registry(
        &self,
        registry: &RegisteredMacros,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Result<RegisteredMacros, SourceMacroError> {
        let anonymous = Name::anonymous();
        let module = scope
            .source_module
            .as_ref()
            .or(scope.private_module.as_ref())
            .unwrap_or(&anonymous);
        registry
            .with_source_templates(&self.templates, module)
            .map_err(|error| SourceMacroError::Binding(Box::new(error)))
    }

    pub(crate) fn cancelled(&self) -> Option<Inconclusive> {
        self.cancellation
            .is_some_and(CancellationProbe::is_cancelled)
            .then(|| Inconclusive::cancelled("imported macro source batch"))
    }

    /// Source grammar declarations currently construct parser descriptions and
    /// quotation data directly. The pin elaborates generated references and
    /// indices under active atomic macros, so an arbitrary artifact candidate
    /// cannot be silently bypassed here. Inactive scoped candidates do not run.
    pub(crate) fn check_native_syntax_declaration(
        &self,
        registry: &RegisteredMacros,
    ) -> Result<(), SourceMacroError> {
        for kind in ["num", "str", "ident", "char", "scientific", "name"] {
            let kind = Name::from_components([kind]);
            if registry.declarations(&kind).next().is_some() {
                return Err(SourceMacroError::SyntaxDeclaration { kind });
            }
        }
        Ok(())
    }

    /// Native scope transitions do not interpret arbitrary expanded command
    /// trees. Refuse an active registration instead of silently bypassing it,
    /// including transitions introduced by an `in` wrapper.
    pub(crate) fn check_native_control(
        &self,
        registry: &RegisteredMacros,
        control: &fln_parse::command_scope::ScopeCommand,
    ) -> Result<(), SourceMacroError> {
        use fln_parse::command_scope::ScopeCommand;
        let command = match control {
            ScopeCommand::Variable(_)
            | ScopeCommand::Executable(_)
            | ScopeCommand::Symm(_)
            | ScopeCommand::Ext(_)
            | ScopeCommand::Grind(_)
            | ScopeCommand::CustomEliminator(_)
            | ScopeCommand::GrindPattern(_)
            | ScopeCommand::ConstructorElims(_)
            | ScopeCommand::Trivia => {
                return Ok(());
            }
            ScopeCommand::Namespace(_) => "namespace",
            ScopeCommand::InitQuot => "init_quot",
            ScopeCommand::AddDeclDoc(_) => "addDocString",
            ScopeCommand::RecommendedSpelling(_) => "recommended_spelling",
            ScopeCommand::Section(_) | ScopeCommand::SectionWithModifiers { .. } => "section",
            ScopeCommand::End(_) => "end",
            ScopeCommand::Open(_)
            | ScopeCommand::OpenScoped(_)
            | ScopeCommand::OpenExplicit { .. }
            | ScopeCommand::OpenHiding { .. }
            | ScopeCommand::OpenRenaming { .. } => "open",
            ScopeCommand::Universe(_) => "universe",
            ScopeCommand::Include(_) => "include",
            ScopeCommand::Omit(_) | ScopeCommand::OmitBinders(_) => "omit",
            ScopeCommand::Simp(_) | ScopeCommand::Instance(_) | ScopeCommand::Reducibility(_) => {
                "attribute"
            }
            ScopeCommand::OpenIn { .. }
            | ScopeCommand::SetOptionIn { .. }
            | ScopeCommand::In { .. } => "in",
            ScopeCommand::SetOption { .. } => "set_option",
            ScopeCommand::Export { .. } => "export",
            ScopeCommand::Exit => "exit",
            ScopeCommand::GuardMsgs { .. } => return Ok(()), // Already refused by this front door.
        };
        let kind = Name::from_components(["Lean", "Parser", "Command", command]);
        if registry.declarations(&kind).next().is_some() {
            return Err(SourceMacroError::ScopeControl { kind });
        }
        // `open` is a wrapper around its actual open declaration. Native
        // lowering must not silently discard a macro on that child either.
        // Inspect only the head of an `in` wrapper, never its pending body.
        let nested: &[&str] = match control {
            ScopeCommand::Open(_) => &["openSimple"],
            ScopeCommand::OpenScoped(_) => &["openScoped"],
            ScopeCommand::OpenExplicit { .. } => &["openOnly"],
            ScopeCommand::OpenHiding { .. } => &["openHiding"],
            ScopeCommand::OpenRenaming { .. } => &["openRenaming", "openRenamingItem"],
            ScopeCommand::OpenIn { scoped: true, .. } => &["open", "openScoped"],
            ScopeCommand::OpenIn { scoped: false, .. } => &["open", "openSimple"],
            ScopeCommand::SetOptionIn { .. } => &["set_option"],
            _ => &[],
        };
        for command in nested {
            let kind = Name::from_components(["Lean", "Parser", "Command", command]);
            if registry.declarations(&kind).next().is_some() {
                return Err(SourceMacroError::ScopeControl { kind });
            }
        }
        // The parser's optionValue alternative emits a bare literal node or
        // boolean atom, without an optionValue wrapper.
        let value_kind = match control {
            ScopeCommand::SetOption { value, .. } | ScopeCommand::SetOptionIn { value, .. } => {
                match value {
                    fln_core::options::DataValue::OfNat(_) => Some("num"),
                    fln_core::options::DataValue::OfString(_) => Some("str"),
                    fln_core::options::DataValue::OfBool(true) => Some("true"),
                    fln_core::options::DataValue::OfBool(false) => Some("false"),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(value_kind) = value_kind {
            let kind = Name::from_components([value_kind]);
            if registry.declarations(&kind).next().is_some() {
                return Err(SourceMacroError::ScopeControl { kind });
            }
        }
        Ok(())
    }

    /// Expand the command stream's actual syntax once, before its ordinary
    /// checker/compiler branches inspect it. Query wrappers stay native; only
    /// their term enters the same macro expansion used by the embedding API.
    pub(crate) fn expand_program_command(
        &mut self,
        engine: &Engine,
        registry: &RegisteredMacros,
        source: &[u8],
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Outcome<Result<ProgramCommandSyntax, SourceMacroError>> {
        match source_preflight(engine, registry, source, self.limits, self.cancellation) {
            Outcome::Complete(Ok(())) => {}
            Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
            Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        }
        match fln_parse::command_scope::mutual::parse(source) {
            Ok(Some(_)) => {
                return self
                    .expand_command(engine, registry, source, scope)
                    .map_complete(|result| {
                        result.and_then(|parsed| match parsed {
                            crate::source_records::ScopedCommandSyntax::Mutual(members) => {
                                Ok(ProgramCommandSyntax::Mutual(members))
                            }
                            _ => Err(SourceMacroError::DeclarationRequired),
                        })
                    });
            }
            Ok(None) => {}
            Err(error) => {
                return frontend(EngineExecutionError::Frontend(
                    crate::DefinitionFrontendError::Parse(error),
                ));
            }
        }
        let parsed = match fln_parse::parse_source_command(source) {
            Ok(parsed) => parsed,
            Err(error) => {
                return frontend(EngineExecutionError::Frontend(
                    crate::DefinitionFrontendError::Parse(error),
                ));
            }
        };
        if fln_elab::source::deriving::is_command(parsed.syntax()) {
            return self
                .expand_syntax(
                    engine,
                    registry,
                    parsed.source_view().normalized(),
                    parsed.syntax(),
                    scope,
                )
                .map_complete(|result| {
                    result.and_then(|syntax| {
                        if fln_elab::source::deriving::is_command(&syntax) {
                            Ok(ProgramCommandSyntax::Deriving(syntax))
                        } else {
                            Err(SourceMacroError::DeclarationRequired)
                        }
                    })
                });
        }
        if self.is_imported_command(registry, &parsed) {
            return self
                .expand_imported_command(
                    engine,
                    registry,
                    parsed,
                    scope,
                    ParsedSourceCommand::with_expanded_program_command,
                )
                .map_complete(|result| {
                    result.and_then(ProgramCommandSyntax::from_expanded_command)
                });
        }
        let expected = parsed.kind();
        let declaration = matches!(
            expected,
            SourceCommandKind::Definition | SourceCommandKind::Example
        );
        let Syntax::Node { kind, args, .. } = parsed.syntax() else {
            return wrong_command(expected);
        };
        let input = if declaration {
            if *kind != Name::from_components(["Lean", "Parser", "Command", "declaration"])
                || args.len() != 2
            {
                return wrong_command(expected);
            }
            parsed.syntax()
        } else {
            let Some(term) = parsed.query_term_syntax() else {
                return wrong_command(expected);
            };
            if registry.declarations(kind).next().is_some() {
                return Outcome::Complete(Err(SourceMacroError::ScopeControl {
                    kind: kind.clone(),
                }));
            }
            term
        };
        let resolve = crate::source_check::grammar::resolver(engine.environment(), scope);
        let existing_global = *kind
            == Name::from_components(["Lean", "Parser", "Command", "check"])
            && parsed.query_is_identifier()
            && matches!(input, Syntax::Ident { val, .. }
                if matches!(resolve(val),
                    crate::source_check::grammar::Resolution::Global(_)
                    | crate::source_check::grammar::Resolution::Constructor(_)));
        if existing_global {
            return Outcome::Complete(Ok(ProgramCommandSyntax::Single(Box::new(parsed))));
        }
        let mut parsed = parsed;
        if declaration {
            if self.hygiene.is_some() && self.has_root_macro(registry, parsed.syntax()) {
                let root = match self.expand_syntax_mode(
                    engine,
                    registry,
                    parsed.source_view().normalized(),
                    parsed.syntax(),
                    scope,
                    true,
                    true,
                ) {
                    Outcome::Complete(Ok(syntax)) => syntax,
                    Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
                    Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                    Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                };
                let rewritten = match expected {
                    SourceCommandKind::Definition => parsed.with_expanded_declaration(root),
                    SourceCommandKind::Example => parsed.with_expanded_example(root),
                    _ => unreachable!("checked declaration kind"),
                };
                let Some(rewritten) = rewritten else {
                    return wrong_command(expected);
                };
                parsed = rewritten;
            }
            match self.enter_declaration_hygiene(parsed.syntax()) {
                Outcome::Complete(()) => {}
                Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
            }
        }
        let expanded = if declaration {
            self.expand_syntax(
                engine,
                registry,
                parsed.source_view().normalized(),
                parsed.syntax(),
                scope,
            )
        } else {
            let Some(term) = parsed.query_term_syntax() else {
                return wrong_command(expected);
            };
            self.expand_syntax(
                engine,
                registry,
                parsed.source_view().normalized(),
                term,
                scope,
            )
        };
        expanded.map_complete(|result| {
            result.and_then(|syntax| {
                let rewritten = match expected {
                    SourceCommandKind::Definition => parsed.with_expanded_declaration(syntax),
                    SourceCommandKind::Example => parsed.with_expanded_example(syntax),
                    SourceCommandKind::Check | SourceCommandKind::Evaluation => {
                        parsed.with_expanded_query_term(syntax)
                    }
                };
                rewritten
                    .map(Box::new)
                    .map(ProgramCommandSyntax::Single)
                    .ok_or(match expected {
                        SourceCommandKind::Definition => SourceMacroError::DeclarationRequired,
                        SourceCommandKind::Example => SourceMacroError::ExampleRequired,
                        _ => SourceMacroError::EvaluationRequired,
                    })
            })
        })
    }

    pub(crate) fn expand_command(
        &mut self,
        engine: &Engine,
        registry: &RegisteredMacros,
        source: &[u8],
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Outcome<Result<crate::source_records::ScopedCommandSyntax, SourceMacroError>> {
        use crate::source_records::ScopedCommandSyntax;
        match source_preflight(engine, registry, source, self.limits, self.cancellation) {
            Outcome::Complete(Ok(())) => {}
            Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
            Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        }
        let parsed = match crate::source_records::parse_scoped_command_without_expansion(source) {
            Ok(parsed) => parsed,
            Err(error) => {
                // Custom command roots are not declarations until their
                // imported macro has produced one. Read the entered grammar's
                // original syntax, without templates or reparsed expansion.
                let Ok(parsed) = fln_parse::parse_source_command(source) else {
                    return frontend(error);
                };
                if !self.is_imported_command(registry, &parsed) {
                    return frontend(error);
                }
                return self
                    .expand_imported_command(
                        engine,
                        registry,
                        parsed,
                        scope,
                        ParsedSourceCommand::with_expanded_command_declaration,
                    )
                    .map_complete(|result| {
                        result.and_then(|parsed| {
                            ScopedCommandSyntax::from_declaration(parsed)
                                .ok_or(SourceMacroError::CommandDeclarationRequired)
                        })
                    });
            }
        };
        match parsed {
            ScopedCommandSyntax::Deriving(syntax) => {
                let view = match source_view(source) {
                    Ok(view) => view,
                    Err(error) => return Outcome::Complete(Err(error)),
                };
                self.expand_syntax(engine, registry, view.normalized(), &syntax, scope)
                    .map_complete(|result| {
                        result.and_then(|syntax| {
                            if fln_elab::source::deriving::is_command(&syntax) {
                                Ok(ScopedCommandSyntax::Deriving(syntax))
                            } else {
                                Err(SourceMacroError::DeclarationRequired)
                            }
                        })
                    })
            }
            ScopedCommandSyntax::Mutual(mut members) => {
                let view = match source_view(source) {
                    Ok(view) => view,
                    Err(error) => return Outcome::Complete(Err(error)),
                };
                match self.enter_mutual_hygiene(&members) {
                    Outcome::Complete(()) => {}
                    Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                    Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                }
                // Mutual members see the group's original predecessor, while
                // macro state and budgets advance in their source order. The
                // whole group is admitted only after all expansions succeed.
                for member in &mut members {
                    match self.expand_syntax(engine, registry, view.normalized(), member, scope) {
                        Outcome::Complete(Ok(syntax)) => {
                            if !matches!(&syntax, Syntax::Node { kind, args, .. }
                                if *kind == Name::from_components(["Lean", "Parser", "Command", "declaration"])
                                    && args.len() == 2)
                                || fln_elab::source::scope::is_example(&syntax)
                            {
                                return wrong_command(SourceCommandKind::Definition);
                            }
                            *member = syntax;
                        }
                        Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
                        Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                        Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                    }
                }
                Outcome::Complete(Ok(ScopedCommandSyntax::Mutual(members)))
            }
            ScopedCommandSyntax::Example(mut parsed) => {
                if self.hygiene.is_some() && self.has_root_macro(registry, parsed.syntax()) {
                    let root = match self.expand_syntax_mode(
                        engine,
                        registry,
                        parsed.source_view().normalized(),
                        parsed.syntax(),
                        scope,
                        true,
                        true,
                    ) {
                        Outcome::Complete(Ok(syntax)) => syntax,
                        Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
                        Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                        Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                    };
                    let Some(rewritten) = parsed.with_expanded_example(root) else {
                        return Outcome::Complete(Err(SourceMacroError::ExampleRequired));
                    };
                    parsed = rewritten;
                }
                match self.enter_declaration_hygiene(parsed.syntax()) {
                    Outcome::Complete(()) => {}
                    Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                    Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                }
                self.expand_syntax(
                    engine,
                    registry,
                    parsed.source_view().normalized(),
                    parsed.syntax(),
                    scope,
                )
                .map_complete(|result| {
                    result.and_then(|syntax| {
                        parsed
                            .with_expanded_example(syntax)
                            .map(ScopedCommandSyntax::Example)
                            .ok_or(SourceMacroError::ExampleRequired)
                    })
                })
            }
            ScopedCommandSyntax::Definition(mut parsed) => {
                if self.hygiene.is_some() && self.has_root_macro(registry, parsed.syntax()) {
                    let root = match self.expand_syntax_mode(
                        engine,
                        registry,
                        parsed.source_view().normalized(),
                        parsed.syntax(),
                        scope,
                        true,
                        true,
                    ) {
                        Outcome::Complete(Ok(syntax)) => syntax,
                        Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
                        Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                        Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                    };
                    let Some(rewritten) = parsed.with_expanded_syntax(root) else {
                        return Outcome::Complete(Err(SourceMacroError::DeclarationRequired));
                    };
                    parsed = rewritten;
                }
                match self.enter_declaration_hygiene(parsed.syntax()) {
                    Outcome::Complete(()) => {}
                    Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
                    Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
                }
                self.expand_syntax(
                    engine,
                    registry,
                    parsed.source_view().normalized(),
                    parsed.syntax(),
                    scope,
                )
                .map_complete(|result| {
                    result.and_then(|syntax| {
                        parsed
                            .with_expanded_syntax(syntax)
                            .map(ScopedCommandSyntax::Definition)
                            .ok_or(SourceMacroError::DeclarationRequired)
                    })
                })
            }
        }
    }

    /// A parsed custom command needs both its receipt-bound command parser
    /// and a currently active macro candidate. Token/kind rows alone and
    /// registrations in other categories do not authorize this path. The
    /// entered grammar has already applied lexical parser-scope activation.
    fn is_imported_command(
        &self,
        registry: &RegisteredMacros,
        parsed: &ParsedSourceCommand,
    ) -> bool {
        use fln_parse::extensions::{Descr, ImportedSyntaxEntry};
        if parsed.kind() != SourceCommandKind::Definition {
            return false;
        }
        let Some(kind) = parsed.syntax().kind() else {
            return false;
        };
        if *kind == Name::from_components(["Lean", "Parser", "Command", "declaration"]) {
            return false;
        }
        // parse_source_command has read this through the entered source
        // grammar's command category. Its own quoted rule is a valid producer
        // too; no artifact parser or checked macro owner is fabricated.
        if self.templates.rules.contains_key(kind) {
            return true;
        }
        if registry.declarations(kind).next().is_none() {
            return false;
        }
        let command = Name::from_components(["command"]);
        self.parsers.syntax().entries.iter().any(|entry| {
            matches!(entry, ImportedSyntaxEntry::Parser(parser)
                if parser.category.as_ref() == Some(&command)
                    && parser.leading
                    && matches!(&parser.descr, Descr::Node { kind: root, .. } if root == kind))
        })
    }

    /// The caller has checked both registrations and the source preflight.
    /// Validate the expanded root for the caller before expanding its contents.
    /// Only program execution can consume a generated check. Queries do not
    /// introduce declaration names into the quotation context.
    fn expand_imported_command(
        &mut self,
        engine: &Engine,
        registry: &RegisteredMacros,
        parsed: ParsedSourceCommand,
        scope: &fln_elab::source::scope::SourceScope,
        convert: fn(ParsedSourceCommand, Syntax) -> Option<ParsedSourceCommand>,
    ) -> Outcome<Result<ParsedSourceCommand, SourceMacroError>> {
        if self.hygiene.is_none() {
            return self
                .expand_syntax(
                    engine,
                    registry,
                    parsed.source_view().normalized(),
                    parsed.syntax(),
                    scope,
                )
                .map_complete(|result| {
                    result.and_then(|syntax| {
                        convert(parsed, syntax).ok_or(SourceMacroError::CommandDeclarationRequired)
                    })
                });
        }
        let root = match self.expand_syntax_mode(
            engine,
            registry,
            parsed.source_view().normalized(),
            parsed.syntax(),
            scope,
            true,
            true,
        ) {
            Outcome::Complete(Ok(syntax)) => syntax,
            Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
            Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        };
        let Some(parsed) = convert(parsed, root) else {
            return Outcome::Complete(Err(SourceMacroError::CommandDeclarationRequired));
        };
        if parsed.kind() == SourceCommandKind::Check {
            let Some(term) = parsed.query_term_syntax() else {
                return wrong_command(parsed.kind());
            };
            return self
                .expand_syntax(
                    engine,
                    registry,
                    parsed.source_view().normalized(),
                    term,
                    scope,
                )
                .map_complete(|result| {
                    result.and_then(|term| {
                        parsed
                            .with_expanded_query_term(term)
                            .ok_or(SourceMacroError::EvaluationRequired)
                    })
                });
        }
        let mutual = fln_parse::command_scope::mutual::syntax_members(parsed.syntax());
        let group = mutual.is_some();
        let hygiene = if let Some(members) = mutual {
            self.enter_mutual_hygiene(members)
        } else {
            self.enter_declaration_hygiene(parsed.syntax())
        };
        match hygiene {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        }
        self.expand_syntax(
            engine,
            registry,
            parsed.source_view().normalized(),
            parsed.syntax(),
            scope,
        )
        .map_complete(|result| {
            result.and_then(|syntax| {
                match parsed.kind() {
                    SourceCommandKind::Example => parsed.with_expanded_example(syntax),
                    SourceCommandKind::Definition if group => parsed.with_expanded_mutual(syntax),
                    SourceCommandKind::Definition => parsed.with_expanded_declaration(syntax),
                    _ => None,
                }
                .ok_or(SourceMacroError::CommandDeclarationRequired)
            })
        })
    }

    /// Expand the parser's existing binder/attribute tree, using its original
    /// normalized backing source. Native namespace and option controls retain
    /// their ordinary scope semantics; they do not enter command-macro dispatch.
    pub(crate) fn expand_control(
        &mut self,
        engine: &Engine,
        registry: &RegisteredMacros,
        source: &[u8],
        control: fln_parse::command_scope::ScopeCommand,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Outcome<Result<fln_parse::command_scope::ScopeCommand, SourceMacroError>> {
        use fln_parse::command_scope::ScopeCommand;
        enum ExpandedControl {
            Variable,
            Executable,
            Symm,
            Ext,
            Grind,
            CustomEliminator,
            ConstructorElims,
            GrindPattern,
        }
        let (syntax, control_kind) = match control {
            ScopeCommand::Variable(syntax) => (syntax, ExpandedControl::Variable),
            ScopeCommand::Executable(syntax) => (syntax, ExpandedControl::Executable),
            ScopeCommand::Symm(syntax) => (syntax, ExpandedControl::Symm),
            ScopeCommand::Ext(syntax) => (syntax, ExpandedControl::Ext),
            ScopeCommand::Grind(syntax) => (syntax, ExpandedControl::Grind),
            ScopeCommand::CustomEliminator(syntax) => (syntax, ExpandedControl::CustomEliminator),
            ScopeCommand::ConstructorElims(syntax) => (syntax, ExpandedControl::ConstructorElims),
            ScopeCommand::GrindPattern(syntax) => (syntax, ExpandedControl::GrindPattern),
            other => return Outcome::Complete(Ok(other)),
        };
        let variable = matches!(control_kind, ExpandedControl::Variable);
        match source_preflight(engine, registry, source, self.limits, self.cancellation) {
            Outcome::Complete(Ok(())) => {}
            Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
            Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        }
        let view = match source_view(source) {
            Ok(view) => view,
            Err(error) => return Outcome::Complete(Err(error)),
        };
        // Variables were parsed into a binder-only control payload. Recover
        // the original canonical command tree before expansion so a registered
        // Command.variable macro participates, just as an attribute root does.
        let variable_kind = Name::from_components(["Lean", "Parser", "Command", "variable"]);
        let syntax = if variable {
            match fln_parse::command_scope::trees::tree(source) {
                Ok(Some(syntax)) => syntax,
                Ok(None) => {
                    return Outcome::Complete(Err(SourceMacroError::ScopeControl {
                        kind: variable_kind,
                    }));
                }
                Err(error) => {
                    return frontend(EngineExecutionError::Frontend(
                        crate::DefinitionFrontendError::Parse(error),
                    ));
                }
            }
        } else {
            syntax
        };
        // Controls apply directly to the lexical scope; unlike a declaration,
        // they do not bind an owned runtime provider before elaborating their
        // terms. Preserve explicit deferred-dispatch refusals at this boundary.
        self.expand_syntax_mode(
            engine,
            registry,
            view.normalized(),
            &syntax,
            scope,
            false,
            false,
        )
        .map_complete(|result| {
            result.and_then(|mut syntax| match control_kind {
                ExpandedControl::Variable => {
                    if let Syntax::Node { kind, args, .. } = &mut syntax
                        && *kind == variable_kind
                        && args.len() == 3
                        && matches!(
                            &args[0],
                            Syntax::Node { kind, args, .. }
                                if kind == &Name::from_components(["null"]) && args.is_empty()
                        )
                        && let Some(binders) = args.pop()
                    {
                        return Ok(ScopeCommand::Variable(binders));
                    }
                    Err(SourceMacroError::ScopeControl {
                        kind: variable_kind,
                    })
                }
                ExpandedControl::Symm => Ok(ScopeCommand::Symm(syntax)),
                ExpandedControl::Ext => Ok(ScopeCommand::Ext(syntax)),
                ExpandedControl::Grind => Ok(ScopeCommand::Grind(syntax)),
                ExpandedControl::CustomEliminator => Ok(ScopeCommand::CustomEliminator(syntax)),
                ExpandedControl::ConstructorElims => Ok(ScopeCommand::ConstructorElims(syntax)),
                ExpandedControl::GrindPattern => Ok(ScopeCommand::GrindPattern(syntax)),
                ExpandedControl::Executable => Ok(ScopeCommand::Executable(syntax)),
            })
        })
    }

    fn expand_syntax(
        &mut self,
        engine: &Engine,
        registry: &RegisteredMacros,
        source: &SourceText,
        syntax: &Syntax,
        scope: &fln_elab::source::scope::SourceScope,
    ) -> Outcome<Result<Syntax, SourceMacroError>> {
        self.expand_syntax_mode(engine, registry, source, syntax, scope, true, false)
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_syntax_mode(
        &mut self,
        engine: &Engine,
        registry: &RegisteredMacros,
        source: &SourceText,
        syntax: &Syntax,
        scope: &fln_elab::source::scope::SourceScope,
        runtime_macros: bool,
        root_only: bool,
    ) -> Outcome<Result<Syntax, SourceMacroError>> {
        match self.collect_tactics() {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        }
        let registry = match self.template_registry(registry, scope) {
            Ok(registry) => registry,
            Err(error) => return Outcome::Complete(Err(error)),
        };
        let remaining = self.remaining_limits();
        let mut progress = Progress {
            state: None,
            attempts: Vec::new(),
            usage: ExecutionUsage {
                steps: 0,
                system_polls: 0,
                peak_stack_depth: 0,
            },
            tree_usage: MacroTreeUsage::default(),
        };
        let context = self.active_context().clone();
        let expanded = expand_syntax_in_scope(
            engine,
            source,
            syntax,
            scope,
            SourceMacroInvocation {
                registry: &registry,
                context: &context,
                state: std::mem::take(&mut self.state),
                lookup: self.lookup,
                limits: remaining,
                cancellation: self.cancellation,
            },
            &mut progress,
            runtime_macros && self.lookup.is_none() && self.cancellation.is_none(),
            root_only,
        );
        if let Err(reason) = self.record(progress) {
            return Outcome::Inconclusive(reason);
        }
        expanded.map_complete(|result| {
            result.map(|(syntax, state)| {
                self.state = state;
                syntax
            })
        })
    }

    fn remaining_limits(&self) -> MacroTreeLimits {
        let mut remaining = self.limits;
        remaining.dispatch.max_attempts = remaining
            .dispatch
            .max_attempts
            .saturating_sub(self.progress.attempts.len() as u64);
        remaining.dispatch.execution.vm.max_steps = remaining
            .dispatch
            .execution
            .vm
            .max_steps
            .saturating_sub(self.progress.usage.steps);
        remaining.max_visits = remaining
            .max_visits
            .saturating_sub(self.progress.tree_usage.visits);
        remaining.generation.max_nodes = remaining
            .generation
            .max_nodes
            .saturating_sub(self.progress.tree_usage.generated_nodes);
        remaining.generation.max_bytes = remaining
            .generation
            .max_bytes
            .saturating_sub(self.progress.tree_usage.generated_bytes);
        remaining
    }

    fn record(&mut self, mut progress: Progress) -> Result<(), Inconclusive> {
        let overflow =
            || Inconclusive::dependency_unavailable("imported macro batch usage overflow");
        self.progress.usage.steps = self
            .progress
            .usage
            .steps
            .checked_add(progress.usage.steps)
            .ok_or_else(overflow)?;
        self.progress.usage.system_polls = self
            .progress
            .usage
            .system_polls
            .checked_add(progress.usage.system_polls)
            .ok_or_else(overflow)?;
        self.progress.usage.peak_stack_depth = self
            .progress
            .usage
            .peak_stack_depth
            .max(progress.usage.peak_stack_depth);
        self.progress.tree_usage.visits = self
            .progress
            .tree_usage
            .visits
            .checked_add(progress.tree_usage.visits)
            .ok_or_else(overflow)?;
        self.progress.tree_usage.generated_nodes = self
            .progress
            .tree_usage
            .generated_nodes
            .checked_add(progress.tree_usage.generated_nodes)
            .ok_or_else(overflow)?;
        self.progress.tree_usage.generated_bytes = self
            .progress
            .tree_usage
            .generated_bytes
            .checked_add(progress.tree_usage.generated_bytes)
            .ok_or_else(overflow)?;
        self.progress
            .attempts
            .try_reserve(progress.attempts.len())
            .map_err(|_| {
                Inconclusive::dependency_unavailable("imported macro batch attempt allocation")
            })?;
        self.progress.attempts.append(&mut progress.attempts);
        Ok(())
    }
}

impl Engine {
    /// Check declaration files with an explicitly prepared imported-macro
    /// registry. The ordinary file driver owns namespaces, sections, opens,
    /// attributes, declaration admission and anonymous-example checking.
    /// Scoped registrations follow those exact lexical lifetimes; later macros
    /// observe earlier admitted declarations through the native lookup provider.
    ///
    /// Attempts, VM steps, syntax visits and generated syntax share one budget
    /// across the complete batch. Each file restores the initial registry's
    /// activation, while MacroState continues in command order. No failed prefix
    /// is published. Variable binders, executable attributes and mutual members
    /// use the same expansion pass. Native scope controls retain their ordinary
    /// semantics without command-root macro dispatch. Active source quotations
    /// join the same candidate registry, including its callback and tactic
    /// boundaries. Current-file registrations on an imported kind merge by
    /// registration and scoped-activation chronology. Atomic templates dispatch
    /// at native term and literal-pattern visits; generated constructor, record
    /// and collection patterns use the ordinary checked pattern compiler.
    /// Generated pattern identifiers with pre-resolved names require matching
    /// anchored spellings; mixed quotation templates can use explicit `_root_`
    /// names to retain their definition-site constructors.
    /// Dependent application guards observe actual argument expansions and
    /// check the resulting syntax in the original typing context without
    /// executing macros again. Borrowed lookup/cancellation sessions without an
    /// owned provider and independently imported native/artifact chains without
    /// a shared order retain explicit capability refusals. Persistent mixed
    /// override exports also require that shared import order; local overrides
    /// can publish their checked declarations. Artifact parser installation and
    /// module-system visibility remain separate capabilities.
    pub fn check_source_files_with_imported_macros(
        &self,
        sources: &[&[u8]],
        options: &KVMap,
        limits: SourceCheckLimits,
        invocation: SourceMacroInvocation<'_>,
    ) -> SourceMacroFileCheck {
        let mut session = FileSession::new(invocation);
        let mut outcome = if let Err(error) = session.registry.validate_source_engine(self) {
            Outcome::Complete(Err(SourceCheckError::ImportedMacro {
                file: 0,
                command: 0,
                offset: 0,
                error: Box::new(SourceMacroError::Binding(Box::new(error))),
            }))
        } else {
            match self.check_source_files_recording(
                sources,
                options,
                limits,
                None,
                None,
                None,
                &[],
                None,
                None,
                Some(&mut session),
                false,
                None,
                None,
            ) {
                Ok(outcome) => outcome.map_complete(Ok),
                Err(error) => Outcome::Complete(Err(error)),
            }
        };
        let (finished, report) = session.finish();
        match finished {
            Outcome::Complete(()) => {}
            Outcome::Inconclusive(reason) => outcome = Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => outcome = Outcome::InternalFault(fault),
        }
        let state = matches!(&outcome, Outcome::Complete(Ok(_))).then_some(report.state);
        SourceMacroFileCheck {
            outcome,
            state,
            attempts: report.attempts,
            completed_vm_usage: report.completed_vm_usage,
            tree_usage: report.tree_usage,
        }
    }

    /// Expand an explicitly supplied imported node-macro table over one named
    /// declaration, then use the ordinary Engine's complete source-admission
    /// path. This publishes a usable immutable successor only after all
    /// declaration attributes and local helpers complete. No source text is
    /// rendered or reparsed, no parser descriptions are installed, and no VM
    /// evaluation of the admitted definition is requested.
    ///
    /// As on the query adapter, active atomic or tactic registrations that
    /// require elaborator dispatch remain explicit refusals. The entire
    /// declaration tree is visited, including its signature and body. Command
    /// wrapper changes into queries or scope commands are refused.
    pub fn admit_source_declaration_with_imported_macros(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineAdmissionLimits,
        invocation: SourceMacroInvocation<'_>,
    ) -> SourceMacroAdmission {
        let mut progress = Progress {
            state: None,
            attempts: Vec::new(),
            usage: ExecutionUsage {
                steps: 0,
                system_polls: 0,
                peak_stack_depth: 0,
            },
            tree_usage: MacroTreeUsage::default(),
        };
        let outcome = match expand(
            self,
            source,
            SourceCommandKind::Definition,
            invocation,
            &mut progress,
        ) {
            Outcome::Complete(Ok((parsed, state))) => {
                match self.admit_source_syntax(source, parsed.syntax(), options, limits) {
                    Ok(Outcome::Complete(admission)) => {
                        progress.state = Some(state);
                        Outcome::Complete(Ok(SourceMacroAdmissionResult { parsed, admission }))
                    }
                    Ok(Outcome::Inconclusive(reason)) => Outcome::Inconclusive(reason),
                    Ok(Outcome::InternalFault(fault)) => Outcome::InternalFault(fault),
                    Err(error) => frontend(error),
                }
            }
            Outcome::Complete(Err(error)) => Outcome::Complete(Err(error)),
            Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
        };
        SourceMacroAdmission {
            outcome,
            state: progress.state,
            attempts: progress.attempts,
            completed_vm_usage: progress.usage,
        }
    }

    /// Parse one ordinary `#check` or anonymous `example`, execute an explicitly
    /// supplied checked imported node-macro table, and dual-check the expansion.
    /// Examples expand their binders, signature and body, then discard the
    /// scratch checker successor just as ordinary source examples do.
    ///
    /// The source grammar is the same as `check_source_command`; this method
    /// does not enable additional parser registrations or compile source macros.
    /// It preserves source coordinates, pre-resolved identifiers and hygiene
    /// without printing and reparsing the expansion. Existing-global queries
    /// (`#check Nat`) retain the pin's signature shortcut and run no macro.
    ///
    /// Every registry owner, including inactive scoped entries, must still be
    /// the exact declaration of an admitted import in this engine. Additional
    /// source declarations do not invalidate that binding. Unless the caller
    /// supplies an explicit lookup override, native MacroM environment queries
    /// are answered from this Engine's immutable environment and base source
    /// scope for the duration of the call. Macro diagnostics, execution
    /// refusals, cancellation and resource stops never return a successful
    /// `SourceCheck` or a partially advanced macro state.
    pub fn check_source_command_with_imported_macros(
        &self,
        source: &[u8],
        options: &KVMap,
        admission: EngineAdmissionLimits,
        invocation: SourceMacroInvocation<'_>,
    ) -> SourceMacroCheck {
        let mut progress = Progress {
            state: None,
            attempts: Vec::new(),
            usage: ExecutionUsage {
                steps: 0,
                system_polls: 0,
                peak_stack_depth: 0,
            },
            tree_usage: MacroTreeUsage::default(),
        };
        let outcome = match expand(
            self,
            source,
            SourceCommandKind::Check,
            invocation,
            &mut progress,
        ) {
            Outcome::Complete(Ok((parsed, state))) => {
                match self.check_parsed_source_command(parsed, options, admission, 0) {
                    Ok(Outcome::Complete(checked)) => {
                        progress.state = Some(state);
                        Outcome::Complete(Ok(checked))
                    }
                    Ok(Outcome::Inconclusive(reason)) => Outcome::Inconclusive(reason),
                    Ok(Outcome::InternalFault(fault)) => Outcome::InternalFault(fault),
                    Err(error) => frontend(error),
                }
            }
            Outcome::Complete(Err(error)) => Outcome::Complete(Err(error)),
            Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
        };
        SourceMacroCheck {
            outcome,
            state: progress.state,
            attempts: progress.attempts,
            completed_vm_usage: progress.usage,
        }
    }

    /// Expand a standalone `#eval` or `#eval!` with the same checked imported
    /// table as the source-check door, then use the Engine's raw evaluation
    /// elaborator, dual-check admission, compiler, canonical codec and Golem.
    /// No printed expansion is reparsed. This is the raw embedding surface:
    /// it does not select a Repr printer or capture IO streams. Normal Engine
    /// execution limits apply to evaluation; the invocation's cancellation
    /// probe applies to expansion and is checked again before evaluation.
    /// Like the pin and the ordinary Engine evaluator, the generated definition
    /// is unsafe; its checker ground is `UnsafeQuarantine`, not body checking.
    pub fn evaluate_source_command_with_imported_macros(
        &self,
        source: &[u8],
        options: &KVMap,
        limits: EngineExecutionLimits,
        invocation: SourceMacroInvocation<'_>,
    ) -> SourceMacroEvaluation {
        let mut progress = Progress {
            state: None,
            attempts: Vec::new(),
            usage: ExecutionUsage {
                steps: 0,
                system_polls: 0,
                peak_stack_depth: 0,
            },
            tree_usage: MacroTreeUsage::default(),
        };
        let outcome = match expand(
            self,
            source,
            SourceCommandKind::Evaluation,
            invocation,
            &mut progress,
        ) {
            Outcome::Complete(Ok((parsed, state))) => evaluate(self, parsed, options, limits)
                .map_complete(|result| {
                    if result.as_ref().is_ok_and(|result| {
                        matches!(
                            result.execution.exit,
                            fln_vm::interpreter::VmExit::Returned(_)
                        )
                    }) {
                        progress.state = Some(state);
                    }
                    result
                }),
            Outcome::Complete(Err(error)) => Outcome::Complete(Err(error)),
            Outcome::Inconclusive(reason) => Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => Outcome::InternalFault(fault),
        };
        SourceMacroEvaluation {
            outcome,
            state: progress.state,
            attempts: progress.attempts,
            completed_vm_usage: progress.usage,
        }
    }
}

fn expand(
    engine: &Engine,
    source: &[u8],
    expected: SourceCommandKind,
    invocation: SourceMacroInvocation<'_>,
    progress: &mut Progress,
) -> Outcome<Result<(ParsedSourceCommand, MacroState), SourceMacroError>> {
    expand_in_scope(
        engine,
        source,
        Some(expected),
        &engine.base_source_scope(),
        invocation,
        progress,
    )
}

fn expand_in_scope(
    engine: &Engine,
    source: &[u8],
    expected: Option<SourceCommandKind>,
    scope: &fln_elab::source::scope::SourceScope,
    invocation: SourceMacroInvocation<'_>,
    progress: &mut Progress,
) -> Outcome<Result<(ParsedSourceCommand, MacroState), SourceMacroError>> {
    match source_preflight(
        engine,
        invocation.registry,
        source,
        invocation.limits,
        invocation.cancellation,
    ) {
        Outcome::Complete(Ok(())) => {}
        Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
        Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
        Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
    }
    let parsed = match fln_parse::parse_source_command(source) {
        Ok(parsed) => parsed,
        Err(error) => {
            return frontend(EngineExecutionError::Frontend(
                crate::DefinitionFrontendError::Parse(error),
            ));
        }
    };
    let expected = match expected {
        Some(SourceCommandKind::Check) if parsed.kind() == SourceCommandKind::Example => {
            SourceCommandKind::Example
        }
        Some(expected) => expected,
        None if matches!(
            parsed.kind(),
            SourceCommandKind::Definition | SourceCommandKind::Example
        ) =>
        {
            parsed.kind()
        }
        None => return wrong_command(SourceCommandKind::Definition),
    };
    let declaration = matches!(
        expected,
        SourceCommandKind::Definition | SourceCommandKind::Example
    );
    let command = match expected {
        SourceCommandKind::Check => "check",
        SourceCommandKind::Definition | SourceCommandKind::Example => "declaration",
        SourceCommandKind::Evaluation
            if parsed.syntax().kind()
                == Some(&Name::from_components([
                    "Lean", "Parser", "Command", "evalBang",
                ])) =>
        {
            "evalBang"
        }
        SourceCommandKind::Evaluation => "eval",
    };
    let Syntax::Node { kind, args, .. } = parsed.syntax() else {
        return wrong_command(expected);
    };
    if *kind != Name::from_components(["Lean", "Parser", "Command", command])
        || args.len() != 2
        || parsed.kind() != expected
    {
        return wrong_command(expected);
    }
    let input = if declaration {
        parsed.syntax()
    } else {
        &args[1]
    };
    let resolve = crate::source_check::grammar::resolver(engine.environment(), scope);
    let existing_global = expected == SourceCommandKind::Check
        && parsed.query_is_identifier()
        && matches!(input, Syntax::Ident { val, .. }
            if matches!(resolve(val),
                crate::source_check::grammar::Resolution::Global(_)
                | crate::source_check::grammar::Resolution::Constructor(_)));
    let (parsed, state) = if existing_global {
        if invocation
            .cancellation
            .is_some_and(CancellationProbe::is_cancelled)
        {
            return Outcome::Inconclusive(Inconclusive::cancelled(
                "after imported source macros, before source elaboration",
            ));
        }
        (parsed, invocation.state)
    } else {
        // Parse once, then expand the term before any parser template could
        // erase the node the imported table is meant to see.
        let expanded = expand_syntax_in_scope(
            engine,
            parsed.source_view().normalized(),
            input,
            scope,
            invocation,
            progress,
            false,
            false,
        );
        let (syntax, state) = match expanded {
            Outcome::Complete(Ok(result)) => result,
            Outcome::Complete(Err(error)) => return Outcome::Complete(Err(error)),
            Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
            Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
        };
        let rewritten = match expected {
            SourceCommandKind::Definition => parsed.with_expanded_declaration(syntax),
            SourceCommandKind::Example => parsed.with_expanded_example(syntax),
            _ => parsed.with_expanded_query_term(syntax),
        };
        let Some(parsed) = rewritten else {
            return wrong_command(expected);
        };
        (parsed, state)
    };
    Outcome::Complete(Ok((parsed, state)))
}

fn source_view(source: &[u8]) -> Result<SourceView, SourceMacroError> {
    SourceText::from_utf8(source)
        .map(|text| SourceView::of(&text))
        .map_err(|error| {
            SourceMacroError::Frontend(Box::new(EngineExecutionError::Frontend(
                crate::DefinitionFrontendError::Parse(fln_parse::DefinitionParseError::Source(
                    error,
                )),
            )))
        })
}

fn source_preflight(
    engine: &Engine,
    registry: &RegisteredMacros,
    source: &[u8],
    limits: MacroTreeLimits,
    cancellation: Option<&dyn CancellationProbe>,
) -> Outcome<Result<(), SourceMacroError>> {
    if cancellation.is_some_and(CancellationProbe::is_cancelled) {
        return Outcome::Inconclusive(Inconclusive::cancelled("before imported source macros"));
    }
    if let Err(error) = registry.validate_source_engine(engine) {
        return Outcome::Complete(Err(SourceMacroError::Binding(Box::new(error))));
    }
    let allowed = limits.dispatch.execution.syntax.max_bytes;
    if source.len() > allowed {
        return Outcome::Inconclusive(
            Inconclusive::resource(ResourceUsage {
                reason: ResourceReason::Memory {
                    limit_bytes: allowed as u64,
                },
                allowed: allowed as u64,
                observed: source.len() as u64,
            })
            .with_progress("imported source macro bytes"),
        );
    }
    Outcome::Complete(Ok(()))
}

/// The one executable expansion pass for queries, declarations, mutual members
/// and syntax-bearing controls. The caller has validated the source binding and
/// byte ceiling before parsing; this pass neither prints nor reparses Syntax.
#[allow(clippy::too_many_arguments)]
fn expand_syntax_in_scope(
    engine: &Engine,
    source: &SourceText,
    input: &Syntax,
    scope: &fln_elab::source::scope::SourceScope,
    invocation: SourceMacroInvocation<'_>,
    progress: &mut Progress,
    runtime_macros: bool,
    root_only: bool,
) -> Outcome<Result<(Syntax, MacroState), SourceMacroError>> {
    let SourceMacroInvocation {
        registry,
        context,
        state,
        lookup,
        limits,
        cancellation,
    } = invocation;
    // Bind native Macro.Methods to this exact immutable predecessor and scope.
    // An anonymous module cannot select a foreign private declaration.
    let anonymous_module = Name::anonymous();
    let main_module = scope
        .source_module
        .as_ref()
        .or(scope.private_module.as_ref())
        .unwrap_or(&anonymous_module);
    let engine_lookup = EnvironmentMacroLookup::new(
        engine.environment(),
        main_module,
        &scope.namespace,
        &scope.opened,
        &scope.explicit_opens,
    )
    .with_open_exclusions(&scope.open_exclusions);
    let lookup = lookup.or(Some(&engine_lookup as &dyn MacroLookup));
    let dispatch = MacroDispatchInvocation {
        source,
        context,
        state,
        lookup,
    };
    let expanded = if root_only {
        registry.expand_command_root_with_context(input, dispatch, limits, cancellation)
    } else {
        registry.expand_source_tree_with_context(input, dispatch, limits, cancellation)
    };
    progress.attempts = expanded.attempts;
    progress.usage = expanded.completed_vm_usage;
    progress.tree_usage = expanded.usage;
    let (syntax, state) = match expanded.outcome {
        Outcome::Complete(Ok(MacroTreeResult::Expanded { syntax, state })) => (syntax, state),
        Outcome::Complete(Ok(MacroTreeResult::Error {
            module,
            declaration,
            reference,
            message,
            ..
        })) => {
            return Outcome::Complete(Err(SourceMacroError::Diagnostic {
                module,
                declaration,
                reference: Box::new(reference),
                message,
            }));
        }
        Outcome::Complete(Err(error)) => {
            return Outcome::Complete(Err(SourceMacroError::Execution(Box::new(error))));
        }
        Outcome::Inconclusive(reason) => return Outcome::Inconclusive(reason),
        Outcome::InternalFault(fault) => return Outcome::InternalFault(fault),
    };
    // Atomic and tactic dispatch belongs to their elaborators. Do not silently
    // ignore a registration that this recursive expansion pass leaves behind.
    if !root_only {
        match deferred_candidate(registry, &syntax, runtime_macros) {
            Ok(Some(error)) => return Outcome::Complete(Err(error)),
            Ok(None) => {}
            Err(reason) => return Outcome::Inconclusive(reason),
        }
    }
    if cancellation.is_some_and(CancellationProbe::is_cancelled) {
        return Outcome::Inconclusive(Inconclusive::cancelled(
            "after imported source macros, before source elaboration",
        ));
    }
    Outcome::Complete(Ok((syntax, state)))
}

fn evaluate(
    engine: &Engine,
    parsed: ParsedSourceCommand,
    options: &KVMap,
    limits: EngineExecutionLimits,
) -> Outcome<Result<SourceMacroEvaluationResult, SourceMacroError>> {
    let run = || -> Result<Outcome<DefinitionExecution>, EngineExecutionError> {
        let mut scope = engine.base_source_scope();
        scope.source_site = Some(crate::source_check::source_site(
            &parsed.reconstruct_original(),
        )?);
        let name = crate::fresh_generated_command_name(engine.environment(), 0)?;
        let evaluation = match crate::source_evaluation::elaborate(
            engine,
            parsed.syntax(),
            name,
            &scope,
            options,
            limits,
            crate::EvaluationPresentation::Raw,
        )? {
            Outcome::Complete(result) => result,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };
        let declaration = evaluation.declaration;
        if parsed.syntax().kind()
            != Some(&Name::from_components([
                "Lean", "Parser", "Command", "evalBang",
            ]))
            && crate::source_execution::evaluation_depends_on_sorry(
                engine,
                std::iter::once(&declaration),
            )?
        {
            return Err(EngineExecutionError::EvaluationDependsOnSorry);
        }
        engine.execute_definition_entry(
            declaration,
            options,
            limits,
            crate::source_evaluation::Entry::Evaluation,
        )
    };
    match run() {
        Ok(outcome) => {
            outcome.map_complete(|execution| Ok(SourceMacroEvaluationResult { parsed, execution }))
        }
        Err(error) => frontend(error),
    }
}

fn wrong_command<T>(expected: SourceCommandKind) -> Outcome<Result<T, SourceMacroError>> {
    if expected == SourceCommandKind::Check {
        frontend(EngineExecutionError::StandaloneCheckRequired)
    } else if expected == SourceCommandKind::Definition {
        Outcome::Complete(Err(SourceMacroError::DeclarationRequired))
    } else if expected == SourceCommandKind::Example {
        Outcome::Complete(Err(SourceMacroError::ExampleRequired))
    } else {
        Outcome::Complete(Err(SourceMacroError::EvaluationRequired))
    }
}

fn frontend<T>(error: EngineExecutionError) -> Outcome<Result<T, SourceMacroError>> {
    Outcome::Complete(Err(SourceMacroError::Frontend(Box::new(error))))
}

/// The complete result was already checked against the Syntax conversion
/// ceilings. This additional walk detects registrations that still require
/// term or tactic elaborator dispatch; it does not expand again.
fn deferred_candidate(
    registry: &RegisteredMacros,
    syntax: &Syntax,
    runtime_macros: bool,
) -> Result<Option<SourceMacroError>, Inconclusive> {
    let tactic = Name::from_components(["Lean", "Parser", "Term", "byTactic"]);
    let choice = Name::from_components(["choice"]);
    let mut pending = vec![(syntax, false, false)];
    while let Some((syntax, in_tactic, in_choice)) = pending.pop() {
        let kind = match syntax {
            Syntax::Node { kind, args, .. } => {
                let in_tactic = in_tactic || *kind == tactic;
                let in_choice = in_choice || *kind == choice;
                if !runtime_macros && in_choice && registry.declarations(kind).next().is_some() {
                    return Ok(Some(SourceMacroError::ChoiceExpansion {
                        kind: kind.clone(),
                    }));
                }
                if !runtime_macros
                    && fln_parse::extensions::is_atomic_macro_kind(kind)
                    && registry.declarations(kind).next().is_some()
                {
                    return Ok(Some(SourceMacroError::AtomicExpansion {
                        kind: kind.clone(),
                    }));
                }
                if in_tactic
                    && (!runtime_macros || *kind == tactic)
                    && registry.declarations(kind).next().is_some()
                {
                    return Ok(Some(SourceMacroError::TacticExpansion {
                        kind: kind.clone(),
                    }));
                }
                pending.try_reserve(args.len()).map_err(|_| {
                    Inconclusive::dependency_unavailable(
                        "source macro deferred boundary allocation",
                    )
                })?;
                pending.extend(args.iter().map(|argument| (argument, in_tactic, in_choice)));
                continue;
            }
            Syntax::Ident { .. } => Name::from_components(["ident"]),
            Syntax::Missing => Name::from_components(["missing"]),
            Syntax::Atom { val, .. } => Name::str(Name::anonymous(), val),
        };
        if !runtime_macros && registry.declarations(&kind).next().is_some() {
            return Ok(Some(if in_choice {
                SourceMacroError::ChoiceExpansion { kind }
            } else {
                SourceMacroError::AtomicExpansion { kind }
            }));
        }
    }
    Ok(None)
}
